r"""Build an offline-readable edition from the checked LaTeX sources.

Usage (from the repository root):
    python3 -B .github/scripts/build_site.py --output ../math-site \
        --base-url https://najam-tariq.github.io/math/
Requires Python 3.10+, lxml, and Pandoc 3.6 or newer. No publication step.
"""
import argparse
from base64 import b64encode
import json
import re
import shutil
import subprocess
import xml.etree.ElementTree as ET
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from html import escape as esc
from pathlib import Path
from urllib.parse import urlsplit
from zipfile import ZipFile, ZIP_DEFLATED

from article_html import convert, overview

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parents[1]
AUTHOR = "Najam Tariq"
COLLECTION = "Mathematics"
LINK_SEP = " · "
COMPANIONS = (
    ("001", "007"), ("003", "004", "006"), ("004", "006"),
    ("008", "009", "010", "012"), ("010", "011", "012"),
    ("016", "017", "018", "021", "023", "024"), ("019", "020"),
    ("023", "024"), ("026", "028", "034"), ("030", "033", "046"),
    ("037", "041", "032"), ("043", "044", "045"), ("047", "052"),
    ("049", "050", "051"), ("054", "055", "056", "068"), ("057", "067"),
    ("061", "062"), ("065", "066"),
)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def copy_asset(out, rel):
    src = ROOT / rel
    if not src.resolve().is_relative_to(ROOT) or src.is_symlink() or not src.is_file():
        raise ValueError(f"Unexpected input: {src}")
    dest = out / rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dest)


def link(url, label):
    return f'<a href="{esc(str(url))}">{esc(label)}</a>'


def subject_id(s):
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")


def document(title, description, url, content, schema, root="", meta=None):
    fields = {**(meta or {}), "description": description, "author": AUTHOR}
    tags = "\n".join(f'<meta name="{esc(k)}" content="{esc(v)}">' for k, v in fields.items())
    structured = json.dumps(schema, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    kind = "article" if meta else "website"
    home = root + "index.html"
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(title)}</title>
{tags}
<link rel="canonical" href="{esc(url)}">
<link rel="stylesheet" href="{root}article.css">
<meta property="og:type" content="{kind}">
<meta property="og:title" content="{esc(title)}">
<meta property="og:description" content="{esc(description)}">
<meta property="og:url" content="{esc(url)}">
<meta property="og:site_name" content="Mathematics">
<meta name="twitter:card" content="summary">
<script type="application/ld+json">{structured}</script>
</head>
<body>
<main>{content}</main>
<footer>{link(home, 'Catalogue')} · {link(home+'#subjects', 'Subjects')} · {link(root+'overview.pdf', 'Overview PDF')} · {link('#top','Back to top')}</footer>
</body>
</html>
"""


def catalogue():
    entries = read_json(ROOT / "lean/docs/index.json")
    papers = {}
    for number, entry in entries.items():
        directory = Path("preprints") / Path(entry["article"]).parent.name
        manifest = read_json(ROOT / directory / "build/manifest.json")
        if (manifest["number"] != number or manifest["title"] != entry["title"]
                or manifest["authors"] != [AUTHOR] or manifest["subject"] != entry["subject"]):
            raise ValueError(f"Inconsistent paper metadata for {number}")
        papers[number] = {
            **manifest, "scope": entry["scope"], "theorem": entry["main"],
            "file": entry["proof"], "line": entry["line"], "toolchain": entry["toolchain"],
            "context_lines": entry.get("context_lines", []),
            "related_declarations": entry.get("related_declarations", []),
            "directory": directory, "route": directory.as_posix() + "/index.html",
            "summary": Path(manifest["proof_summary"]["pdf"]).name,
        }
    return papers


def related(papers, number):
    paper = papers[number]
    closest = [n for group in COMPANIONS if number in group for n in group]
    same_subject = [n for n, p in papers.items() if p["subject"] == paper["subject"]]
    return [n for n in dict.fromkeys(closest + same_subject) if n != number][:4]


def evidence_label(record):
    if "description" in record:
        return record["description"]
    name = record["file"]
    key = re.sub(r"^\d{8}-(?:phase-[cd]-|new-)?(?:harder-ten-|frontier-ten-|ten-distinct-papers-|1001-)?", "", Path(name).stem)
    return key.replace("-", " ").replace("_", " ").capitalize()
def article_metadata(paper, base):
    url = base + paper["route"]
    pdf = url.removesuffix("index.html") + "paper.pdf"
    date_text = paper["proof_date"]
    schema = {
        "@context": "https://schema.org", "@type": "ScholarlyArticle",
        "@id": url + "#article", "url": url, "mainEntityOfPage": url,
        "name": paper["title"], "headline": paper["title"],
        "abstract": paper["abstract"], "description": paper["outcome"],
        "author": {"@type": "Person", "name": AUTHOR},
        "dateCreated": date_text, "inLanguage": "en",
        "identifier": "Manuscript " + paper["number"],
        "about": {"@type": "Thing", "name": paper["subject"]},
        "isPartOf": {"@type": "CollectionPage", "name": COLLECTION, "url": base},
        "citation": {"@type": "CreativeWork", "name": paper["source_name"],
                     "url": paper["source_reference"]},
        "encoding": {"@type": "MediaObject", "encodingFormat": "application/pdf",
                     "contentUrl": pdf},
    }
    citation = {
        "citation_title": paper["title"], "citation_author": AUTHOR,
        "DCTERMS.created": date_text,
        "citation_pdf_url": pdf, "citation_abstract_html_url": url,
        "citation_language": "en", "citation_keywords": paper["subject"] + "; mathematics; Lean",
    }
    return schema, citation


def declaration(item):
    """Read the statement, including local let bindings, up to its proof."""
    source = (ROOT / "lean" / item["file"]).read_text(encoding="utf-8").splitlines()
    prefix = [source[n - 1] for n in item.get("context_lines", [])]
    if prefix:
        if not all(line.startswith(("variable ", "universe ")) for line in prefix):
            raise ValueError(f"Unexpected surrounding context for {item['theorem']}")
        prefix.append("")
    lines = []
    for line in source[item["line"] - 1:]:
        if lines and line and not line[0].isspace():
            break
        end = re.search(r"\s+(?::=\s*(?:by\b.*)?|where)\s*$", line)
        lines.append(line[:end.start()] if end else line)
        if end:
            return "\n".join(prefix + lines).rstrip()
    raise ValueError(f"Missing proof boundary for {item['theorem']}")


def proof_link(item):
    title = esc(item.get("label", "Lean statement"))
    target = link("../../lean/" + item["file"], item["theorem"])
    return (f'<p>{target}, line {item["line"]}</p>'
            f'<details><summary>{title}</summary><pre><code>{esc(declaration(item))}</code></pre></details>')


def format_date(value):
    parsed = date.fromisoformat(value)
    return f"{parsed:%B} {parsed.day}, {parsed.year}"


def article(papers, number, base, out, pandoc):
    p = papers[number]
    folder = p["directory"]
    for name in ("paper.pdf", "build/source/main.tex", "build/manifest.json",
                 "build/proof-sources.json", "citation.bib", "citation.ris"):
        copy_asset(out, folder / name)
    for record in p["evidence"]:
        copy_asset(out, folder / "evidence" / record["file"])
    for ext in (".tex", ".pdf"):
        copy_asset(out, Path("reasoning_traces") / Path(p["summary"]).with_suffix(ext))
    html_body = convert(ROOT / folder / "build/source/main.tex", pandoc)
    schema, tags = article_metadata(p, base)
    day, category = p["proof_date"], p["subject"]
    nav = LINK_SEP.join(link(*pair) for pair in [
        ("paper.pdf", "Paper PDF"), ("build/source/main.tex", "LaTeX"),
        ("../../reasoning_traces/" + p["summary"], "Proof summary"),
        ("#formal-proof", "Lean proof"), ("#sources", "Sources"), ("#cite", "Cite"),
    ])
    evidence = "".join(
        '<li>' + link("evidence/" + r["file"], evidence_label(r)) + " "
        + '<small>(' + esc(Path(r["file"]).suffix[1:].upper()) + ")</small></li>"
        for r in p["evidence"]
    )
    others = "".join('<li>' + link("../../" + papers[k]["route"], papers[k]["title"]) + '</li>'
                     for k in related(papers, number))
    companion = f"<h2>Related manuscripts</h2><ul>{others}</ul>" if others else ""
    # Local targets mirror the archive, so a downloaded edition works offline.
    header = f"""<article id="article">
<h1 id="top" class="paper-title citation_title">{esc(p['title'])}</h1>
<p class="byline"><span class="citation_author">{AUTHOR}</span>
<time datetime="{day}">{format_date(day)}</time></p>
<section class="abstract" aria-labelledby="abstract">
<h2 id="abstract">Abstract</h2><p>{esc(p['abstract'])}</p></section>
<nav class="paper-links" aria-label="Read or download">{link('../../index.html#entry-'+number,'Catalogue')} · {nav}</nav>
<p class="paragraph"><strong>Question.</strong> {esc(p['question'])}</p>"""
    conditions = ""
    if p["coverage"] == "conditional":
        conditions = ('<p class="formal-conditions"><strong>Conditional Lean result.</strong> '
                      'External hypotheses: ' + esc(p["external_hypotheses"]) + '</p>')
    generators = ""
    if number == "061":
        generators = '<p>' + link('../../lean/Classified/README.md', 'How to reproduce the residual tables') + ': '
        generators += LINK_SEP.join(
            link(f'../../lean/Classified/generate_{family}_residual.py', family)
            for family in ('unitary', 'quadratic', 'projective')) + '.</p>'
    resources = f"""
<section aria-labelledby="formal-proof">
<h2 id="formal-proof">Formal statement and proof</h2>
{conditions}
<p>{esc(p['scope'])}</p>
{proof_link(p)}
{''.join(proof_link(item) for item in p['related_declarations'])}
<p>Toolchain: <code>{esc(p['toolchain'])}</code></p>
<p>{link('build/proof-sources.json', 'Source map')} ·
{link('../../lean-sources.zip', 'Complete Lean project (ZIP)')} ·
{link('../../lean/'+('Classified/checks/replay.json' if number=='061' else 'build-receipt.json'),
      'Kernel replay' if number=='061' else 'Build record')}</p>
</section>
<section aria-labelledby="sources">
<h2 id="sources">Sources and evidence</h2>
<p>{link(p['source_reference'],p['source_name'])}. {esc(p['locator'])}.</p>
{generators}
<details><summary>Research records and checks ({len(p['evidence'])})</summary>
<p>Earlier notes document how the argument developed. The formal statement above gives the scope of the present result.</p>
<ul>{evidence}</ul></details>
</section>
<section aria-labelledby="cite"><h2 id="cite">Cite this manuscript</h2>
<p>{AUTHOR}. <cite>{esc(p['title'])}</cite>. Mathematics, manuscript {number}, {day[:4]}.
{link('../../index.html#'+subject_id(category),category)}.</p>
<p>{link("citation.bib","BibTeX")} · {link("citation.ris","RIS")} ·
{link("build/manifest.json","Manuscript record")}</p>
</section></article>
{companion}"""
    description = f"{p['outcome']} {p['source_name']}."
    write(out / p["route"], document(p["title"], description, schema["url"],
          header + html_body + resources, schema, "../../", tags))


def index(papers, base, out, pandoc):
    title, description, catalogue_text = overview(ROOT / "overview.tex", papers, pandoc)
    topics = defaultdict(list)
    urls = []
    for number, paper in papers.items():
        topics[paper["subject"]].append(link(paper["route"], number))
        urls.append(base + paper["route"])
    subjects = "\n".join(
        f'<p id="{subject_id(tag)}"><strong>{esc(tag)}.</strong> {", ".join(topics[tag])}</p>'
        for tag in sorted(topics)
    )
    contents = f"""<h1 id="top" class="paper-title">{esc(title)}</h1>
<section class="abstract" aria-labelledby="abstract"><h2 id="abstract">Abstract</h2>
<p>{esc(description)}</p></section>
{catalogue_text}
<section id="subjects" aria-labelledby="subject-title">
<h2 id="subject-title">Subject index</h2>{subjects}</section>
<p class="downloads">Download the {link('lean-sources.zip', 'complete source archive')}
or the bibliography as {link('mathematics.bib', 'BibTeX')} or {link('mathematics.ris', 'RIS')}.</p>"""
    schema = {
        "@context": "https://schema.org", "@type": "CollectionPage", "url": base,
        "name": title, "description": description, "author": {"@type": "Person", "name": AUTHOR},
        "mainEntity": {"@type": "ItemList", "numberOfItems": len(urls),
                       "itemListElement": [{"@type": "ListItem", "position": i, "url": u}
                                           for i, u in enumerate(urls, 1)]}
    }
    write(out / "index.html", document(title, description, base, contents, schema))
    return [base, *urls]


def build_assets(out, papers):
    # Embedding unmodified font data in one shared stylesheet also supports
    # offline readers that disallow font requests between file URLs.
    css = (SCRIPTS / "article.css").read_text(encoding="utf-8")
    for font in (SCRIPTS / "fonts").glob("*.otf"):
        content = b64encode(font.read_bytes()).decode("ascii")
        css = css.replace(f'"fonts/{font.name}"', f'"data:font/otf;base64,{content}"')
    write(out / "article.css", css)
    shutil.copytree(SCRIPTS / "fonts", out / "fonts", ignore=shutil.ignore_patterns("*.otf"))
    for item in ("overview.pdf", "overview.tex", "LICENSE", "lean/build-receipt.json",
                 "lean/Classified/build-receipt.json", "lean/Classified/checks/replay.json"):
        copy_asset(out, item)
    for ext in ("bib", "ris"):
        entries = [(ROOT / p["directory"] / ("citation." + ext)).read_text(encoding="utf-8")
                   for p in papers.values()]
        write(out / ("mathematics." + ext), "\n".join(entries))
    # Use only checked-in paths. Never ship a Lake cache or the machine's
    # environment. The ZIP also includes the catalogue for the offline verifier.
    paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    with ZipFile(out / "lean-sources.zip", "w", compression=ZIP_DEFLATED, compresslevel=6) as z:
        for path in filter(None, paths):
            if path.startswith(".github/workflows/") or path == ".gitignore":
                continue
            src = ROOT / path
            if src.is_symlink() or ".lake" in src.parts:
                raise ValueError(f"Unexpected source entry: {path}")
            z.write(src, "math/" + path)
            if path.startswith(("lean/", ".github/scripts/")) or path.endswith("README.md") or path in ("CONTENTS.md", "history.md"):
                copy_asset(out, path)


def build(output, base, pandoc):
    url = urlsplit(base)
    if url.scheme != "https" or not url.hostname or url.query or url.fragment or url.username:
        raise ValueError("Supply the intended absolute HTTPS collection URL.")
    base = base.rstrip("/") + "/"
    out = output.resolve()
    if out.is_relative_to(ROOT) or (out.exists() and any(out.iterdir())):
        raise ValueError("Choose an empty output directory outside the source tree.")
    out.mkdir(parents=True, exist_ok=True)
    papers = catalogue()
    build_assets(out, papers)
    with ThreadPoolExecutor(max_workers=3) as workers:
        list(workers.map(lambda n: article(papers, n, base, out, pandoc), papers))
    routes = index(papers, base, out, pandoc)
    urls = ET.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
    for route in routes:
        ET.SubElement(ET.SubElement(urls, "url"), "loc").text = route
    ET.indent(urls)
    ET.ElementTree(urls).write(out / "sitemap.xml", encoding="UTF-8", xml_declaration=True)
    print(f"{len(papers)} full articles; {len(routes)} canonical pages in {out}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-url", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--pandoc", default="pandoc")
    options = parser.parse_args()
    build(options.output, options.base_url, options.pandoc)
