#!/usr/bin/env python3
"""After restoring the CFSG cache, fill the small missing TauCeti import closure.
Run: lake env python3 -B prepare.py . Uses the installed Lean and locked checkouts.
"""
from pathlib import Path
import json
import os
import re
import subprocess as sp

base=Path(__file__).resolve().parent
os.chdir(base)
config=json.loads(Path("lake-manifest.json").read_text())
pkgs=Path(config["packagesDir"]).resolve()
targets="TypeA TypeC TypeB.Two TwistedA.Basic LieTypeFinite TwistedA.UnitaryRootGroup".split()
if "LEAN_PATH" not in os.environ:
    raise SystemExit("Use lake env python3 -B prepare.py")
env=os.environ.copy()
env["LEAN_PATH"]=os.pathsep.join(str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p)
if not sp.check_output(["lean","--version"],text=True).startswith("Lean (version 4.36.0,"):
    raise RuntimeError("toolchain mismatch")
for item in config["packages"]:
    actual=sp.check_output(["git","rev-parse","HEAD"],cwd=pkgs/item["name"],text=True).strip()
    if actual!=item["rev"]:raise RuntimeError("wrong revision: "+item["name"])
tc=pkgs/"TauCeti"
lib=tc/".lake/build/lib/lean"
cf=pkgs/"cfsg/.lake/build/lib/lean"
if not (cf/"CFSG/Certified/Classification.olean").is_file():
    raise SystemExit("Restore the pinned CFSG dependency cache first")
imports=re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w.]+)",re.M)
built=[]
def fill(name):
    if not name.startswith("TauCeti."):return
    stem=Path(*name.split("."))
    src=stem.with_suffix(".lean")
    obj=lib/stem.with_suffix(".olean")
    if obj.exists():return
    for mod in sorted(set(imports.findall((tc/src).read_text()))):
        fill(mod)
    obj.parent.mkdir(exist_ok=True,parents=True)
    result=sp.run(["lean","-j2","-o",str(obj),str(src)],cwd=tc,env=env,text=True,
                  stdout=sp.PIPE,stderr=sp.STDOUT)
    if result.returncode or not obj.is_file() or "sorryAx" in result.stdout or "declaration uses " + chr(96)+"sorry" in result.stdout:
        print(result.stdout)
        raise RuntimeError(name)
    built.append(name)
    print("checked",name,flush=True)

for t in targets:
    fill("TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties."+t)
print("ready:",len(built),"additional source modules built")
