#!/usr/bin/env python3
"""Compare the shared library's 65 exported theorem types with the original compiled projects."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parent.parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--built", action="store_true", help="only check currently built files, while compiling")
parser.add_argument("--lean", default="lean", help="path to lean (must respect the pinned toolchain)")
args = parser.parse_args()
reference = json.loads(Path("ComparatorChallenges/archive-types.json").read_text())
entries = json.loads(Path("docs/index.json").read_text())
items = {}
missing = []
for family,x in entries.items():
    if family=="061": continue
    compiled = Path(".lake/build/lib/lean")/Path(x["proof"]).with_suffix(".olean")
    if family=="047":
        compiled=Path("Certificates/ParameterUniversality/.lake/build/lib/lean/Witness/PrintedRatio.olean")
    if not compiled.is_file():
        missing.append(family)
        continue
    items[x['main']] = str(compiled)
if len(reference)!=65 or set(reference)!={v["main"] for k,v in entries.items() if k!="061"}:
    raise SystemExit("The statement index has changed")
if missing and not args.built:
    raise SystemExit("Not built: "+", ".join(missing))
if not items:raise SystemExit("No compiled main theorems")
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/"names.tsv"
    p.write_text("".join(f"{f}\t{k}\n" for k,f in items.items()))
    s = subprocess.run([args.lean,"--run","patches/ReadStatements.lean",str(p)],capture_output=True,text=True)
    if s.returncode:
        raise SystemExit(s.stderr+"\n"+"\n".join(s.stdout.splitlines()[-2:])[-520:])
    actual = {json.loads(line)[0]:hashlib.sha256(line.encode()).hexdigest()
              for line in s.stdout.splitlines() if "null" not in line}
    diff=[k for k in items if actual.get(k)!=reference[k]]
    if diff or set(actual)!=set(items):
        raise SystemExit("Type mismatch or missing declaration: "+", ".join(diff))
    print(f"{len(actual)} principal types match the original Lean declarations. {len(missing)} not built.")
