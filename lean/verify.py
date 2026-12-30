#!/usr/bin/env python3
"""Check the packaged sources, links and receipts without a compiler or network."""
from pathlib import Path
from urllib.parse import urlsplit, unquote
from collections import Counter
from datetime import date, datetime
from zoneinfo import ZoneInfo
import hashlib
import json
import re
import sys

lean = Path(__file__).resolve().parent
root = lean.parent
if not __debug__:
    sys.exit("Use a Python interpreter with assertions enabled.")

# This inventory is a review of the hypotheses of the statements, not
# something inferable from the axioms of their proof terms.
CONDITIONAL = frozenset("002 003 004 005 006 016 017 018 021 023 024 029".split())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text())

def inside(base, name):
    path = (base / name).resolve()
    assert path.is_relative_to(base.resolve()) and path.is_file(), (base, name)
    return path

def check_links():
    checked = 0
    for top in (root, *[root / s for s in ("preprints","reasoning_traces","lean")]):
        paths = top.glob("*.md") if top==root else top.rglob("*.md")
        for file in paths:
            if ".lake" in file.parts or ".git" in file.parts: continue
            for raw in re.findall(r"\]\(([^\s()<>]+)\)", file.read_text()):
                ref = urlsplit(raw)
                if ref.scheme or ref.netloc: continue
                if "evidence" in file.parts and not Path(ref.path).suffix: continue
                path = (file.parent / unquote(ref.path)).resolve() if ref.path else file
                assert path.is_relative_to(root) and path.exists(), (file,raw)
                if ref.fragment.startswith("family-"):
                    assert f'id="{ref.fragment}"' in path.read_text(), (file,raw)
                if re.fullmatch(r"L[1-9]\d*", ref.fragment) and path.suffix == ".lean":
                    assert len(path.read_text().splitlines()) >= int(ref.fragment[1:]),(path,raw)
                checked += 1
    return checked

def group_project():
    p = lean / "Classified"
    cert = read(p / "build-receipt.json")
    assert cert["exit_code"] == 0 and not any(cert["markers"].values())
    for name,h in {**cert['sources'],**cert['build_inputs']}.items():
        assert digest(inside(p,name))==h, name
    rep = read(p/"checks/replay.json")
    assert not rep["failed"] and rep["build"]==digest(p/"build-receipt.json")
    assert rep["driver"]==digest(p/"checks/ReplayLocal.lean.in")
    assert rep["script"]==digest(p/"replay.py")
    mods = read(p/"checks/modules.json")
    assert mods.keys()==rep["modules"].keys() and len(mods)==len(cert["sources"])
    for file,h in cert["sources"].items():
        mod=".".join(Path(file).with_suffix("").parts)
        row=rep["modules"][mod]
        assert row["source"]==h==mods[mod]["source"]
        assert row["exit"]==mods[mod]["exit"]==0
    print("Classification project:",len(mods),"replayed modules,",sum(m["proofs"] for m in rep["modules"].values()),"theorems")

def graph():
    imports = re.compile(r"(?m)^\s*import\s+(NT(?:\.[\w']+)+)")
    files = {f.relative_to(lean).as_posix() for f in (lean/"NT").rglob("*.lean")}
    certificate = lean/"Certificates/ParameterUniversality"
    for f in certificate.rglob("*.lean"):
        if ".lake" not in f.parts: files.add(f.relative_to(lean).as_posix())
    witness = re.compile(r"(?m)^\s*import\s+(Witness(?:\.[\w']+)*)\b")
    seen = set()
    queue = ["NT.lean"]
    while queue:
        f=queue.pop()
        if f in seen: continue
        seen.add(f)
        text=inside(lean,f).read_text()
        assert not re.search(r"\b(?:sorry|sorryAx|admit|Admitted|native_decide|ofReduceBool)\b|(?m:^\s*(?:private\s+|public\s+)?axiom\b)",text),f
        assert not re.search(r"(?m)^\s*import\s+ComparatorChallenges[.\s]",text),f
        queue.extend("Certificates/ParameterUniversality/"+n.replace(".","/")+".lean" for n in witness.findall(text))
        queue.extend(n.replace(".","/")+".lean" for n in imports.findall(text))
    assert seen == files|{"NT.lean"}, sorted(files-seen)[:8]
    receipt = read(lean/"build-receipt.json")
    assert receipt["exit_code"] == 0 and receipt["source_count"] == len(seen)
    assert set(receipt["sources"]) == seen
    for path,expected in {**receipt["sources"],**receipt["config"]}.items():
        assert digest(inside(lean,path)) == expected, path
    print("Shared modules including root:",len(seen))

def check_sources(article, data, entry):
    meta = data["proof_sources"]
    path = inside(article.parent / "build", meta["file"])
    assert digest(path) == meta["sha256"], path
    mapping = read(path)
    assert mapping["number"] == data["number"] and mapping["declaration"] == entry["main"], path
    assert mapping["toolchain"] == entry["toolchain"], path
    assert mapping["archive_exit_code"] == 0 and not any(mapping["archive_markers"].values()), path
    assert (path.parent / mapping["source_root"]).resolve() == lean, path
    expected = "Classified/build-receipt.json" if entry["family"] == "061" else "build-receipt.json"
    assert mapping["current_receipt"] == expected, path
    locations = {s["file"] for s in mapping["sources"].values()}
    assert len(locations) == len(mapping["sources"]) == meta["count"], path
    assert entry["proof"] in locations, path
    return locations

def catalogue():
    entries=read(lean/"docs/index.json")
    assert len(entries) == 66
    assert CONDITIONAL <= entries.keys()
    assert all(entries[n].get("context_lines") for n in
               ("003","017","021","023","024","049","061","068")), "missing Lean context"
    numbers={p.stem for p in (lean/"docs").glob("[0-9][0-9][0-9].md")}
    assert set(entries)==numbers
    papers={p.relative_to(root).as_posix() for p in (root/"preprints").glob("*/paper.pdf")}
    assert {str(Path(v['article']).relative_to("..")) for v in entries.values()}==papers
    assert len(list((lean/"ComparatorChallenges").glob("*.lean")))==66
    expected={f'family-{k}' for k in entries}
    assert expected==set(re.findall(r'id="(family-\d+)"',(root/"CONTENTS.md").read_text()))
    compiled = read(lean/"build-receipt.json")["proofs"]
    assert set(compiled)==set(entries)-{"061"}
    assert len(entries)==len(list((root/"preprints").glob("*/build/source/main.tex")))
    summaries = root / "reasoning_traces"
    summary_files = set()
    mapped_sources = set()
    summary_index = (summaries / "README.md").read_text()
    included=Counter()
    total=0
    for num,entry in entries.items():
        article=inside(root,Path(entry["article"]).relative_to(".."))
        data=read(article.parent/"build/manifest.json")
        assert num==data["number"] and data["title"]==entry["title"]
        expected_coverage = "conditional" if num in CONDITIONAL else "full-result"
        assert entry["coverage"] == data["coverage"] == expected_coverage, (num, "coverage")
        hypotheses = entry.get("external_hypotheses")
        assert hypotheses == data.get("external_hypotheses"), (num, "hypotheses")
        if num in CONDITIONAL:
            assert isinstance(hypotheses, str) and hypotheses.strip(), num
            for record in (lean/"docs"/(num+".md"), article.parent/"README.md"):
                text = record.read_text()
                assert "Conditional Lean result." in text and hypotheses.casefold() in text.casefold(), record
        else:
            assert hypotheses is None, num
        if num == "061":
            generators = data["table_generators"]
            assert set(generators) == {f"generate_{k}_residual.py"
                                       for k in ("unitary","quadratic","projective")}
            for name, checksum in generators.items():
                assert digest(inside(lean/"Classified",name)) == checksum, name
        assert all(data.get(k) for k in ("authors", "proof_date", "abstract", "question", "source_name"))
        when = data["date_record"]
        assert when["date"] == data["proof_date"] == entry["proof_date"], num
        inside(root, article.parent / "build" / when["source"])
        instant = datetime.fromisoformat(when["record_timestamp"].replace("Z", "+00:00"))
        assert instant.astimezone(ZoneInfo("America/Los_Angeles")).date() == date.fromisoformat(when["date"]), num
        assert all(data[k] == entry[k] for k in ("subject", "outcome", "result_type"))
        assert set(data["citations"]) == {"citation.bib", "citation.ris"}
        for name, expected_hash in data["citations"].items():
            citation = inside(article.parent, name)
            assert digest(citation) == expected_hash and data["title"] in citation.read_text(), citation
            stamp = when["date"].replace("-", "/") if name.endswith(".ris") else when["date"]
            assert stamp in citation.read_text(), citation
        assert digest(article)==data["pdf_sha256"]
        assert digest(inside(article.parent/"build",data["source"]))==data["source_sha256"]
        mapped_sources.update(check_sources(article, data, entry))
        evidence = article.parent / "evidence"
        actual = {p.name for p in evidence.iterdir() if p.is_file() and not p.name.startswith(".")}
        assert actual == {a["file"] for a in data["evidence"]}, num
        assert len(actual) == len(data["evidence"]), num
        for a in data["evidence"]:
            assert digest(inside(article.parent/"evidence",a["file"]))==a["sha256"]
            total+=1
        summary = data["proof_summary"]
        assert summary["declaration"] == entry["main"], num
        record = inside(evidence, article.parent / "build" / summary["research_record"])
        assert record.name in actual, num
        assert Path(summary["source"]).with_suffix(".pdf") == Path(summary["pdf"]), num
        for key, ext in (("source", ".tex"), ("pdf", ".pdf")):
            path = inside(summaries, article.parent / "build" / summary[key])
            assert path.suffix == ext and path not in summary_files, num
            assert digest(path) == summary[key + "_sha256"], path
            assert f"]({path.name})" in summary_index, path
            summary_files.add(path)
        paper_link = "../" + article.relative_to(root).as_posix()
        tex = article.parent / "build" / summary["source"]
        assert "{" + paper_link + "}" in tex.read_text(), num
        t=inside(lean,entry["proof"])
        assert entry["main"].split(".")[-1] in t.read_text().splitlines()[entry["line"]-1],entry["main"]
        for declaration in [entry, *entry.get("related_declarations", [])]:
            lines = inside(lean, declaration.get("file", entry["proof"])).read_text().splitlines()
            start = declaration["line"]
            assert declaration.get("theorem", entry["main"]).split(".")[-1] in lines[start-1], num
            context = declaration.get("context_lines", [])
            assert context == sorted(set(context)), num
            for index in context:
                assert 0 < index < start and lines[index-1].startswith(("variable ", "universe ")), num
        challenge=inside(lean,entry["reference"])
        assert digest(challenge)==entry['reference_hash']
        config=read(challenge.with_suffix(".json"))
        assert config["theorem_names"]==[entry["main"]]
        assert config["permitted_axioms"]==entry["permitted_axioms"]
        assert set(entry["axioms"])<=set(config["permitted_axioms"])=={"Classical.choice","propext","Quot.sound"}
        assert (lean/"docs"/(num+".md")).is_file()
        assert config["challenge_module"]=="ComparatorChallenges."+challenge.stem
        prefix="Certificates/ParameterUniversality/" if num=="047" else ("Classified/" if num=="061" else "")
        module = Path(entry["proof"].removeprefix(prefix)).with_suffix("")
        assert config["solution_module"]==".".join(module.parts),(num,config)
        if num=="061":
            assert entry["axioms"]==read(lean/"Classified/checks/axioms.json")[entry["main"]]
        else:
            assert compiled[num]==dict(file=entry["proof"],declaration=entry["main"],axioms=entry["axioms"])
        included[entry['coverage']]+=1
    assert summary_files == set(summaries.glob("*.tex")) | set(summaries.glob("*.pdf"))
    built_sources = set(read(lean/"build-receipt.json")["sources"])
    built_sources.update("Classified/" + p for p in read(lean/"Classified/build-receipt.json")["sources"])
    # These three files were introduced when combining the separate projects.
    additions = {"NT.lean", "NT/Shared/Qi.lean", "NT/DynamicalSystems/ParameterUniversality.lean"}
    assert mapped_sources == built_sources - additions
    print("Coverage:",dict(included),"Evidence files:",total,"Proof summaries:",len(summary_files)//2)
    return entries

if __name__=="__main__":
    catalogue()
    group_project()
    print("Local links:",check_links())
    graph()
