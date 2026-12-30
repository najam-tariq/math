"""Convert an article body to semantic HTML while keeping the mathematics offline."""
from pathlib import Path
import re
import subprocess
from lxml import etree, html


def bibliography(s):
    """Retain numbered references, including the optional citation locator."""
    if r"\begin{thebibliography}" not in s:
        return s
    a, b = s.split(r"\begin{thebibliography}", 1)
    entries, after = b.split(r"\end{thebibliography}", 1)
    rows = re.split(r"\\bibitem\{([^}]+)\}", entries)[1:]
    refs = dict(zip(rows[::2], rows[1::2]))
    numbers = {ref: i for i, ref in enumerate(refs, 1)}

    def cite(match):
        locator, key = match.groups()
        text = str(numbers[key]) + (", " + locator if locator else "")
        return r"\href{#ref-" + key + "}{[" + text + "]}"

    a = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]+)\}", cite, a)
    items = "\n".join(r"\item \hypertarget{ref-" + key + "}{" + ref.strip() + "}"
                      for key, ref in refs.items())
    return a + "\n" + r"\section*{References}\begin{enumerate}" + "\n" + items + "\n" + r"\end{enumerate}" + after


def normalize_math(s):
    # ArchiveFit measures a box for the printed page; keep only its contents.
    s = re.sub(r"\\newsavebox\{\\ArchiveBox\}.*?(?=\\providecommand\{\\passthrough\})",
               lambda m: r"\newcommand{\ArchiveFit}[1]{#1}" + "\n", s, flags=re.S)
    s = re.sub(r"\{\\rm\s+([^{}]*)\}", r"\\mathrm{\1}", s)
    s = s.replace(r"{\bf1}", r"\mathbf{1}").replace(r"\varinjlim", r"\underset{\longrightarrow}{\lim}")
    s = s.replace(r"\hbox{and}", r"\text{and}").replace(r"\setlength{\arraycolsep}{3.8pt}", "")
    return re.sub(r"\\(?:toprule|bottomrule|midrule)\b", r"\\hline", s)


def equation_links(doc):
    # Labels in an align environment survive in the TeX annotation, not the
    # HTML document. Attach a target to the corresponding displayed row.
    labels = {}
    for table in doc.xpath('.//math[.//annotation[contains(text(), "\\label{eq:")]]'):
        tex = table.xpath("string(.//annotation)")
        keys = re.findall(r"\\label\{(eq:[^}]+)\}", tex)
        rows = table.xpath(".//mtable/mtr")
        if len(rows) != len(keys):
            raise ValueError(f"Cannot identify the equation rows: {keys}")
        for key, row in zip(keys, rows):
            labels[key] = len(labels) + 1
            row.set("id", key)
            cell = etree.SubElement(row, "mtd", {"class": "equation-number"})
            etree.SubElement(cell, "mtext").text = f"({labels[key]})"
    for link in doc.xpath('.//a[@data-reference-type="eqref"]'):
        link.text = f"({labels[link.get('data-reference')]})"


def add_contents(doc, tex):
    """Use article-style numbering, with a section guide for longer papers."""
    headings = doc.xpath(".//*[self::h2 or self::h3][@id and not(@class='unnumbered')]")
    appendix = tex.partition(r"\appendix")
    limit = len(re.findall(r"\\section\{", appendix[0])) if appendix[1] else len(headings)
    panel = html.Element("details")
    etree.SubElement(panel, "summary").text = "Contents"
    contents = etree.SubElement(panel, "ul")
    section = subsection = 0
    for heading in headings:
        label = "".join(heading.xpath(".//text()[not(ancestor::annotation)]")).strip()
        if heading.tag == "h2":
            section += 1
            subsection = 0
            group = str(section) if section <= limit else chr(64 + section - limit)
            parent = etree.SubElement(contents, "li")
            children = None
            item, number = parent, group
        else:
            if children is None:
                children = etree.SubElement(parent, "ul")
            subsection += 1
            item, number = etree.SubElement(children, "li"), f"{group}.{subsection}"
        add_number(heading, number)
        anchor = etree.SubElement(item, "a", href="#" + heading.get("id"))
        anchor.text = number + "  " + label
    if len(headings) >= 10:
        doc.insert(0, panel)


def add_number(heading, number):
    label = html.Element("span", {"class": "section-number"})
    label.text, label.tail = number, heading.text
    heading.text = None
    heading.insert(0, label)


def typeset(source, body, pandoc):
    body = normalize_math(bibliography(body))
    res = subprocess.run([pandoc, "--sandbox", "--from=latex", "--to=html5",
                          "--mathml", "--wrap=none", "--shift-heading-level-by=1",
                          "--fail-if-warnings"], input=body, text=True, capture_output=True)
    if res.returncode:
        raise RuntimeError(f"{source}: {res.stderr[:700]}")
    doc = html.fragment_fromstring(res.stdout, create_parent="div")
    doc.set("class", "manuscript")
    equation_links(doc)
    # LaTeX's article class sets paragraph headings on the first line.
    for heading in doc.xpath(".//h5"):
        paragraph = heading.getnext()
        if paragraph is not None and paragraph.tag == "p":
            paragraph.set("class", "paragraph")
            heading.tag = "strong"
            heading.tail = " " + (paragraph.text or "")
            paragraph.text = None
            paragraph.insert(0, heading)
    # Keep the entire display visible on narrow screens by scrolling the
    # expression itself rather than widening the page.
    for formula in doc.xpath('.//math[@display="block"]'):
        box = html.Element("span", {"class": "display-math"})
        box.tail, formula.tail = formula.tail, None
        formula.addprevious(box)
        # Pandoc preserves explicit tags only in the invisible TeX annotation.
        # Keep the number outside the scrollable formula on narrow screens.
        tex = formula.xpath("string(.//annotation)")
        tags = re.findall(r"\\tag\{([^{}]+)\}", tex)
        if not tags:
            box.append(formula)
            continue
        if len(tags) != 1:
            raise ValueError(f"Ambiguous equation tags in {source}: {tags}")
        box.set("class", "display-math numbered")
        box.set("id", "equation-" + tags[0])
        etree.SubElement(box, "span", {"class": "equation-body"}).append(formula)
        etree.SubElement(box, "span", {"class": "equation-number"}).text = f"({tags[0]})"
    return doc


def convert(source: Path, pandoc: str) -> str:
    tex = source.read_text(encoding="utf-8")
    # The article template prints the title, author, abstract and question.
    preamble, body = tex.split(r"\end{abstract}", 1)
    preamble = preamble.split(r"\begin{document}", 1)[0]
    body = re.sub(r"^\s*\\(?:paragraph|noindent\\emph)\{Question\.\}\s*[^\n]*\n", "", body)
    if source.parents[2].name == "herzog-schonheim-almost-simple":
        body = re.sub(r"\bpage (\d+)\b", r"\\href{paper.pdf#page=\1}{page \1}", body)
    doc = typeset(source, preamble + "\n" + r"\begin{document}" + "\n" + body, pandoc)
    add_contents(doc, tex)
    # Reject ambiguous subsection names and broken citations.
    ids = set()
    for node in doc.xpath(".//*[@id]"):
        key = node.get("id")
        if key in ids:
            raise ValueError(f"Duplicate destination in {source}: {key}")
        ids.add(key)
    bad = {a[1:] for a in doc.xpath('.//a/@href') if a.startswith("#")} - ids
    if bad or doc.xpath('.//span[@class="citation"][not(text())]'):
        raise ValueError(f"Unresolved references in {source}: {bad}")
    return html.tostring(doc, encoding="unicode", method="html")
def overview(source: Path, papers, pandoc: str):
    """Typeset overview.tex and replace PDF-only instructions with web links."""
    tex = source.read_text(encoding="utf-8")
    title = re.search(r"\\title\{([^}]+)\}", tex)[1]
    abstract = tex.split(r"\begin{abstract}", 1)[1].split(r"\end{abstract}", 1)[0]
    doc = typeset(source, tex, pandoc)
    doc.set("class", "manuscript overview")
    intro = doc.xpath("./h2[@id='reading-the-catalogue']")[0]
    intro.getnext().drop_tree()
    intro.addnext(html.fragment_fromstring(
        '<p>Select a title for the full paper or its number for a one-page proof summary. '
        'Browse the <a href="#subjects">subject index</a> or '
        'download the <a href="overview.pdf">PDF catalogue</a>. '
        'This edition omits 035 and 038.</p>'))
    catalog = html.Element("nav", {"aria-label": "Contents", "class": "contents"})
    etree.SubElement(catalog, "h2").text = "Contents"
    headings = doc.xpath("./h2[not(@class='unnumbered')]")
    for i, heading in enumerate(headings, 1):
        row = etree.SubElement(catalog, "p")
        a = etree.SubElement(row, "a", href="#" + heading.get("id"))
        a.text = heading.text
        add_number(a, str(i))
        page = etree.SubElement(row, "a", href="overview.pdf#page=" + str(i + 1))
        page.set("aria-label", f"PDF page {i + 1}")
        page.text = str(i + 1)
        add_number(heading, str(i))
    headings[0].addprevious(catalog)
    rows = doc.xpath("./dl/dd")
    if len(rows) != len(papers):
        raise ValueError("Overview and manuscript inventory differ")
    for row, (number, paper) in zip(rows, papers.items()):
        target = row.xpath("./p/a")[0]
        label = row.getprevious().xpath("./a")[0]
        if (label.text != number + "." or target.get("href") != str(paper["directory"] / "paper.pdf")
                or label.get("href") != "reasoning_traces/" + paper["summary"]):
            raise ValueError(f"Check overview links at {number}")
        target.set("href", paper["route"])
        label.set("aria-label", f"{number}. Proof summary")
        row.getprevious().set("id", "entry-" + number)
    return title, " ".join(abstract.split()), html.tostring(doc, encoding="unicode", method="html")
