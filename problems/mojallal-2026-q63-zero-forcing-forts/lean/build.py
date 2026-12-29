"""Clean build with Lean core only: python build.py. At most 2 single-threaded compiles at once.
Output goes to a temporary folder that is removed afterwards."""
import os,re,subprocess,sys,tempfile,time
from concurrent.futures import ThreadPoolExecutor
here=os.path.dirname(os.path.abspath(__file__))
tc=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/")
stages=[["Basic","Transfer"],["Graph","Sanity"],["FortNumber","Fractional"],["Main"]]
mods=["ZF63"+m for s in stages for m in s];bad=False
for m in mods:
    t=open(f"{here}/{m}.lean",encoding="utf8").read()
    if re.search(r"\b(sorry|admit|axiom|native_decide|bv_decide|unsafe|implemented_by|extern)\b",t):
        print("forbidden word in",m);bad=True
with tempfile.TemporaryDirectory() as d:
    # leanchecker launches lean by name. Keep both on the same toolchain.
    env=dict(os.environ,LEAN_PATH=d,PATH=tc+os.pathsep+os.environ.get("PATH",os.defpath))
    def run(m,cmd):
        t=time.time();p=subprocess.run(cmd,cwd=here,env=env,capture_output=True,text=True,encoding="utf8",timeout=600)
        print(f"{m}: exit {p.returncode}, {time.time()-t:.0f}s\n{p.stdout}{p.stderr}",end="",flush=True)
        return p.returncode
    with ThreadPoolExecutor(2) as ex:
        for s in stages:
            r=list(ex.map(lambda m:run(m,[tc+"lean","-j1","-Dlinter.unusedSectionVars=false","-Dlinter.unusedSimpArgs=false",
                "-o",os.path.join(d,m+".olean"),m+".lean"]),["ZF63"+x for x in s]))
            if any(r): sys.exit(1)
        if "--check" in sys.argv:  # replay every declaration through the kernel again
            r=list(ex.map(lambda m:run("leanchecker "+m,[tc+"leanchecker",m]),mods))
            bad|=any(r)
sys.exit(bad)
