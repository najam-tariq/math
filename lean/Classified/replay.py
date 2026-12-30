#!/usr/bin/env python3
"""Replay every local module body over its standard 4.36 imports (not transitive private ones).
This is an additional, separate Lean kernel pass, not a replacement kernel.
Run from this folder, after build.py: lake env python3 -B replay.py [-j 2].
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import subprocess as sp
import argparse
import json
import time
import os
import re
import hashlib
import tempfile
import resource

root=Path(__file__).resolve().parent
os.chdir(root)
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("-j", type=int, default=2)
args=parser.parse_args()
if "LEAN_PATH" not in os.environ or args.j<1: parser.error("use lake env and a positive job count")
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return json.loads(Path(p).read_text())
cert=read("build-receipt.json")
if cert["cwd"]!=str(root) or cert["exit_code"]!=0: raise RuntimeError("run a fresh build first")
for f,h in {**cert["sources"],**cert["build_inputs"]}.items():
    if digest(Path(f))!=h: raise RuntimeError("build input mismatch: "+f)
checks=Path("checks")
mods=read(checks/"modules.json")
dest=Path(mods["Witness"]["command"][-2]).parent
if not dest.is_relative_to(root/".lake"):raise RuntimeError("wrong build root")
for mod,rec in mods.items():
    expect=dest.joinpath(*mod.split(".")).with_suffix(".olean")
    if not expect.is_file() or str(expect)!=rec["command"][-2]:raise RuntimeError(mod)
if set(mods)!={".".join(Path(f).with_suffix("").parts) for f in cert["sources"]}:raise RuntimeError("incomplete build")
run=Path(tempfile.mkdtemp(prefix="replay-",dir=root/".lake"))
driver=run/"ReplayLocal.lean"
driver.write_bytes((checks/"ReplayLocal.lean.in").read_bytes())
os.environ["LEAN_PATH"]=str(dest)+os.pathsep+os.environ["LEAN_PATH"]
limit,hard=resource.getrlimit(resource.RLIMIT_STACK)
if 0 < limit < 2**30:
    resource.setrlimit(resource.RLIMIT_STACK,(2**30 if hard<0 else min(hard,2**30),hard))
def replay(mod):
    cmd=["lean","-j2","--run",str(driver),mod]
    start=time.time()
    p=sp.run(cmd,text=True,capture_output=True)
    (run/(mod+".log")).write_text(p.stdout+p.stderr)
    m=re.fullmatch("PASS "+re.escape(mod)+r" (\d+) (\d+) (\d+)",p.stdout.strip())
    if p.returncode or not m:
        raise RuntimeError((mod,p.returncode,(p.stdout+p.stderr)[-712:]))
    return dict(exit=0,source=mods[mod]["source"],decls=int(m[1]),proofs=int(m[2]),nonlogical=int(m[3]),
                seconds=round(time.time()-start,3))
passed={}
failed={}
print("replay",run,len(mods),flush=True)
with ThreadPoolExecutor(max_workers=args.j) as pool:
    jobs={pool.submit(replay,k): k for k in sorted(mods,key=lambda m:-mods[m]["seconds"])}
    for job in as_completed(jobs):
        k=jobs[job]
        try:
            passed[k]=job.result()
        except Exception as ex:
            failed[k]=str(ex)
            if len(failed)<=4:print("failure",str(ex),flush=True)
        if (len(passed)+len(failed))%20==0:print(len(passed),"passed,",len(failed),"failed",flush=True)
report=dict(lean=cert["lean_version"],cwd=str(root), command=f"lake env python3 -B replay.py -j {args.j}",
            kernel="Lean.Kernel.Environment.replay",level="exported (honours import all)",trustLevel=0,
            driver=digest(driver),script=digest(Path("replay.py")),build=digest(Path("build-receipt.json")),
            kernel_command=["lean","-j2","--run",str(driver),"<module>"],modules=passed,failed=failed)
(run/"report.json").write_text(json.dumps(report,sort_keys=True,indent=1)+"\n")
if failed or set(passed)!=set(mods):raise SystemExit("incomplete replay")
(run/"report.json").replace(checks/"replay.json")
print(len(passed),"passed",sum(r["decls"] for r in passed.values()),"declarations",flush=True)
