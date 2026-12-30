#!/usr/bin/env python3
"""Rebuild every local proof against the manifest's prebuilt dependencies.
Run from this directory: lake env python3 -B build.py [-j 2].
This never skips a local module. The isolated output tree is new on each run.
"""
import argparse
import collections
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shlex
import subprocess as sp
import sys
import tempfile
import time

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", type=int, default=2, help="parallel local source modules")
args = parser.parse_args()
if args.j < 1 or "LEAN_PATH" not in os.environ:
    parser.error("run through lake env with a positive worker count")
chain = Path("lean-toolchain").read_text().strip()
version = sp.check_output(["lean", "--version"], text=True).strip()
lake = sp.check_output(["lake", "--version"], text=True).strip()
if not version.startswith("Lean (version " + chain.split(":v")[-1] + ","):
    raise RuntimeError(version)
cfg = json.loads(Path("lake-manifest.json").read_text())
refs = {p["name"]: p["rev"] for p in cfg["packages"]}
for name, rev in refs.items():
    repo = Path(cfg["packagesDir"]) / name
    actual = sp.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if actual != rev:
        raise RuntimeError(f"{name}: {actual} != {rev}")
limit, hard = resource.getrlimit(resource.RLIMIT_STACK)
if 0 < limit < 2**30:
    resource.setrlimit(resource.RLIMIT_STACK, (2**30 if hard < 0 else min(hard, 2**30), hard))
os.environ["RUST_MIN_STACK"] = str(2**30)
out = Path(tempfile.mkdtemp(prefix="proof-", dir=root / ".lake"))
os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
files = {".".join(p.with_suffix("").parts): p for p in sorted(Path(".").rglob("*.lean"))
         if ".lake" not in p.parts}
imports = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)
graph = {k: set(imports.findall(f.read_text())) & files.keys() for k, f in files.items()}
closure = {"Witness"}
while not all(graph[k] <= closure for k in closure):
    closure |= set.union(*(graph[k] for k in closure))
if closure != files.keys() or "Bridge.Main" not in closure:
    raise RuntimeError("unreachable sources or no proof import")

def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

hashes = {str(f): digest(f) for f in files.values()}
text = "\n".join(f.read_text() for f in files.values())
markers = {k: len(re.findall(r"\b" + k + r"\b", text))
           for k in ("sorry", "admit", "Admitted", "native_decide", "sorryAx", "ofReduceBool", "unsafe")}
markers["axiom_declarations"] = len(re.findall(r"(?m)^\s*(?:(?:private|public)\s+)?axiom\b", text))
if any(markers.values()):
    raise RuntimeError(markers)

def check(name):
    file = files[name]
    dest = out / file.with_suffix(".olean")
    dest.parent.mkdir(exist_ok=True, parents=True)
    cmd = ["lean", "-j2", "-o", str(dest), str(file)]
    start = time.time()
    p = sp.run(cmd, capture_output=True, text=True)
    log = p.stdout + p.stderr
    (out / (name + ".log")).write_text(log)
    if p.returncode or "sorryAx" in log or ": error" in log or not dest.is_file():
        raise RuntimeError((name, p.returncode, log[-2000:]))
    if digest(file) != hashes[str(file)]:
        raise RuntimeError("source changed: " + name)
    return dict(module=name, command=cmd, exit=p.returncode, source=hashes[str(file)],
                imports=sorted(graph[name]), seconds=round(time.time()-start, 3)), p.stdout, p.stderr

todo = set(files)
done = {}
jobs = {}
print("fresh", out, len(files), "sources", flush=True)
with cf.ThreadPoolExecutor(max_workers=args.j) as pool:
    while todo or jobs:
        ready = sorted(k for k in todo if graph[k] <= done.keys())
        for k in ready[:args.j - len(jobs)]:
            todo.remove(k)
            jobs[pool.submit(check, k)] = k
        if not jobs:
            raise RuntimeError("cycle: " + str(todo))
        finished, _ = cf.wait(jobs, return_when=cf.FIRST_COMPLETED)
        for job in finished:
            done[jobs.pop(job)] = job.result()
        (out / "progress.json").write_text(json.dumps(dict(done=len(done), active=list(jobs.values()))))
        if len(done) % 25 == 0:
            print(len(done), "/", len(files), flush=True)

stdout = "\n".join(done[k][1] for k in sorted(done))
stderr = "\n".join(done[k][2] for k in sorted(done) if done[k][2])
audit = {}
for name, row in re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", stdout):
    found = sorted(x.strip() for x in row.split(",") if x.strip())
    if set(found) - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError((name, found))
    audit[name] = found
for name in re.findall(r"'([^'\n]+)' does not depend on any axioms", stdout):
    audit[name] = []
for name in ["HS.AlmostSimple.restricted", "HS.AlmostSimple.finite_almost_simple_partition"]:
    if name not in audit:
        raise RuntimeError("no axiom report for " + name)
if {str(f): digest(f) for f in files.values()} != hashes:
    raise RuntimeError("sources changed during build")
checks = Path("checks")
checks.mkdir(exist_ok=True)
for file, obj in [("modules", {k: done[k][0] for k in sorted(done)}), ("axioms", audit)]:
    (checks / (file + ".json")).write_text(json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=1)+"\n")
receipt = dict(project="preprints/herzog-schonheim-almost-simple/classified", cwd=str(root),
               command=shlex.join(["lake","env","python3","-B","build.py",*sys.argv[1:]]),
               exit_code=0, source_sha256=hashes["Witness.lean"], toolchain=chain, lean_version=version,
               lake_version=lake, mathlib_revision=refs["mathlib"], packages=refs, markers=markers,
               sources=hashes, build_inputs={str(f):digest(f) for f in map(Path,
              ["build.py","lake-manifest.json","lakefile.toml","lean-toolchain","checks/modules.json","checks/axioms.json"])},
               stdout=stdout, stderr=stderr)
(out / "receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+"\n")
(out / "receipt.json").replace("build-receipt.json")
print("PASS", len(done), "project modules,",len(audit),"axiom reports",markers,flush=True)
