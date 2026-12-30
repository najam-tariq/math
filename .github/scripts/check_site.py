"""Verify a generated edition without network access or a JavaScript runtime."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import urljoin, urlsplit, unquote
from xml.etree import ElementTree
from zipfile import ZipFile

from lxml import html


def check_display(doc, path, entry, site, totals):
    """Compare reader-visible numbers and theorem headers with their sources."""
    tex = (path.parent / "build/source/main.tex").read_text()
    tags = re.findall(r"\\tag\{([^{}]+)\}", tex)
    labels = doc.xpath('//span[@class="equation-number"]')
    assert [label.text for label in labels] == [f"({tag})" for tag in tags], (path, tags)
    for label, tag in zip(labels, tags):
        box = label.getparent()
        assert box.get("id") == "equation-" + tag, path
        assert box.xpath("string(.//math//annotation)").count(r"\tag{" + tag + "}") == 1, path
    totals["tags"] += len(tags)
    totals["tagged"] += bool(tags)
    keys = re.findall(r"\\label\{(eq:[^}]+)\}", tex)
    for i, key in enumerate(keys, 1):
        row = doc.xpath('//mtr[@id=$key]', key=key)
        assert len(row) == 1 and row[0].xpath('string(./mtd[@class="equation-number"])') == f"({i})", key
        assert all(a.text == f"({i})" for a in doc.xpath('//a[@data-reference=$key]', key=key)), key

    formal = doc.xpath('//section[@aria-labelledby="formal-proof"]')[0]
    conditions = formal.xpath('./p[@class="formal-conditions"]')
    if entry["coverage"] == "conditional":
        assert len(conditions) == 1 and entry["external_hypotheses"] in conditions[0].text_content(), path
        totals["conditional"] += 1
    else:
        assert not conditions, path
    declarations = [entry, *entry.get("related_declarations", [])]
    blocks = formal.xpath(".//pre/code")
    assert len(blocks) == len(declarations), path
    for block, declaration in zip(blocks, declarations):
        src = site / "lean" / declaration.get("file", entry["proof"])
        lines = src.read_text().splitlines()
        prefix = [lines[i - 1] for i in declaration.get("context_lines", [])]
        shown = block.text_content().splitlines()
        if prefix:
            assert shown[:len(prefix) + 1] == [*prefix, ""], (path, prefix)
            shown = shown[len(prefix) + 1:]
        # The last line may end just before the proof delimiter.
        start = declaration["line"] - 1
        original = lines[start:start + len(shown)]
        assert shown and shown[:-1] == original[:-1] and original[-1].startswith(shown[-1]), path
        assert declaration.get("theorem", entry["main"]).split(".")[-1] in shown[0], path
        totals["declarations"] += 1


def check(site, base_url):
    base_url = base_url.rstrip("/") + "/"
    index = site / "index.html"
    files = {index, *site.glob("preprints/*/index.html")}
    entries = json.loads((site / "lean/docs/index.json").read_text())
    assert len(files) == len(entries) + 1
    sitemap = ElementTree.parse(site / "sitemap.xml")
    locations = [n.text for n in sitemap.findall(".//{*}loc")]
    urls = set()
    titles, descriptions, unique = set(), set(), set()
    fragments, links = {}, []
    totals = Counter()
    for path in sorted(files):
        doc = html.fromstring(path.read_text())
        url = base_url if path == index else urljoin(base_url, path.relative_to(site).as_posix())
        assert doc.xpath('//link[@rel="canonical"]/@href') == [url], path
        assert len(doc.xpath("//h1")) == 1
        assert not doc.xpath("//script[not(@type='application/ld+json')]")
        assert not doc.xpath('//meta[@name="robots" and contains(@content,"noindex")]')
        ids = doc.xpath('//*[@id]/@id')
        assert len(ids) == len(set(ids)), f"Duplicate HTML ID in {path}"
        fragments[path] = set(ids)
        meta = {t.get("name"): t.get("content") for t in doc.xpath("//meta[@name]")}
        description = meta["description"]
        title = doc.xpath("string(//title)")
        assert title and description and title not in titles and description not in descriptions, path
        titles.add(title)
        descriptions.add(description)
        urls.add(url)
        for link in doc.xpath("//a/@href | //img/@src | //link[@rel='stylesheet']/@href"):
            ref = urlsplit(link)
            if ref.scheme or ref.netloc:
                assert ref.scheme in ("https", "http"), link
                continue
            dest = (path.parent / unquote(ref.path)).resolve() if ref.path else path
            assert dest.is_relative_to(site) and dest.is_file(), (path, link)
            links.append((path, dest, unquote(ref.fragment)))
        schema = json.loads(doc.xpath('string(//script[@type="application/ld+json"])'))
        if path == index:
            assert schema["@type"] == "CollectionPage"
            continue
        m = json.loads((path.parent / "build/manifest.json").read_text())
        n = m["number"]
        check_display(doc, path, entries[n], site, totals)
        unique.add(n)
        article_title = doc.xpath("string(//h1)")
        assert article_title == m["title"] == entries[n]["title"] == meta["citation_title"] == schema["headline"]
        assert schema["@type"] == "ScholarlyArticle" and schema["url"] == url
        assert meta["citation_author"] == schema["author"]["name"] == m["authors"][0]
        assert meta["DCTERMS.created"] == schema["dateCreated"]
        assert schema["dateCreated"] == m["proof_date"] == doc.xpath("string(//time/@datetime)")
        assert schema["abstract"] == m["abstract"] == doc.xpath('string(//section[@class="abstract"]/p)')
        assert len(doc.xpath('//strong[normalize-space()="Question."]')) == 1, path
        assert doc.xpath("string(//article)").count(m["question"]) == 1, path
        assert meta["citation_pdf_url"] == schema["encoding"]["contentUrl"] == urljoin(url, "paper.pdf")
        assert schema["citation"]["url"] == m["source_reference"]
        assert entries[n]["main"] in doc.xpath('string(//section[@aria-labelledby="formal-proof"])')
        assert len(doc.xpath('string(//div[@class="manuscript"])').strip()) > 300
        assert not doc.xpath('//span[@class="citation"][not(text())] | //math[not(.//annotation)]')
        assert not doc.xpath('//a[not(normalize-space())]')
        for f, digest in {**m["citations"], "paper.pdf": m["pdf_sha256"],
                          "build/source/main.tex": m["source_sha256"]}.items():
            assert sha256((path.parent / f).read_bytes()).hexdigest() == digest
        totals["expressions"] += len(doc.xpath("//math"))
        totals["articles"] += 1
    assert unique == set(entries)
    assert set(locations) == urls and len(locations) == len(files)
    assert {dest for src, dest, _ in links if src == index and dest in files} == files
    for src, dest, fragment in links:
        if dest in fragments and fragment:
            assert fragment in fragments[dest], (src, dest, fragment)
    def check_project(root):
        trusted = Path(__file__).resolve().parents[2] / "lean/verify.py"
        if (root / "lean/verify.py").read_bytes() != trusted.read_bytes():
            raise ValueError("Use the checker from the same distribution as the site.")
        subprocess.run([sys.executable, "-B", str(root / "lean/verify.py")], cwd=root, check=True)

    check_project(site)
    with ZipFile(site / "lean-sources.zip") as z, tempfile.TemporaryDirectory() as temp:
        assert z.testzip() is None
        names = set(z.namelist())
        assert all("math/lean/" + row["proof"] in names for row in entries.values())
        assert all(n.startswith("math/") and ".." not in Path(n).parts for n in names)
        z.extractall(temp)
        check_project(Path(temp) / "math")
    print(f"{totals['articles']} articles, {totals['expressions']} MathML expressions, "
          f"{len(links)} local links and {len(urls)} sitemap URLs verified.")
    print(f"{totals['tags']} explicit equation tags across {totals['tagged']} articles, "
          f"{totals['declarations']} Lean statements, {totals['conditional']} conditional results.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=Path)
    parser.add_argument("--base-url", required=True)
    args = parser.parse_args()
    check(args.site.resolve(), args.base_url)
