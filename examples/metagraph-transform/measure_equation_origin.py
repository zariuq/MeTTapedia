"""Paired whole-program instruction counts for the diagnostic PeTTa origin port.

Each increment includes parsing, running and printing that guest request.
The enabled observer writes original events; the independent Lean/Python
comparison runs separately. These are not measurements of a deployed hook.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider",required=True,type=Path)
    parser.add_argument("--build",required=True,type=Path)
    parser.add_argument("--work-dir",type=Path)
    parser.add_argument("--repeat",type=int,default=12)
    args=parser.parse_args()
    if args.repeat<2: parser.error("at least two repetitions")
    build = args.build.resolve(strict=True)
    require_manifest = (build/"inputs.sha256").read_text()
    setup=["!(add-atom &self (= (port-origin $x) (quote (value $x))))",
           "!(add-atom &self (= (port-origin a) (quote (fixed a))))"]
    call="!(collapse (port-origin a))"
    edit="!(add-atom &self (= (port-origin a) (quote (added a))))"
    answer="((value a) (fixed a))"
    specs=[("setup",[],[]),("cold",[call],[answer]),("warm",[call]*(args.repeat+1),[answer]*(args.repeat+1)),
           ("edit",[call,edit],[answer,"true"]),("after",[call,edit,call],[answer,"true","((value a) (fixed a) (added a))"])]
    with tempfile.TemporaryDirectory(dir=args.work_dir) as d:
        d=Path(d).resolve()
        print("route,setup,cold_call,mean_warm_call,append,first_call_after_append")
        for name in ["control","observer"]:
            binary=build/name
            with binary.open("rb") as f: digest=hashlib.file_digest(f,"sha256").hexdigest()
            if f"{digest}  {name}\n" not in require_manifest:
                raise ValueError(f"{name} is not the qualified binary")
            totals={}
            for label,lines,want in specs:
                guest=d/"specimen.metta"
                guest.write_text("\n".join(setup+lines)+"\n")
                trace=d/"count.out"
                cmd=["valgrind","--tool=callgrind","--quiet",f"--callgrind-out-file={trace}",binary,
                     "--lang","petta","--profile","extended",guest]
                proc=subprocess.run(cmd,cwd=args.provider,capture_output=True,text=True,timeout=90,check=True)
                if proc.stdout.splitlines()!=["true","true"]+want:
                    raise ValueError((label,name,proc.stdout,want))
                errors=proc.stderr.splitlines()
                if any(not l.startswith(("[compiled-declaration]","[application-attempt]","[application-origin]")) for l in errors):
                    raise ValueError((label,name,errors[-4:]))
                observed=sum(l.startswith("[application-origin]") for l in errors)
                expected=sum(2 if l==answer else 3 if l.startswith("((value") else 0 for l in want)
                if observed!=(expected if name=="observer" else 0): raise ValueError(("origin count",label,name,observed,expected))
                total=re.search(r"^summary: (\d+)$",trace.read_text(),re.M)
                if not total: raise ValueError("missing instruction summary")
                totals[label]=int(total[1])
            v=totals
            print(f"{name},{v['setup']},{v['cold']-v['setup']},{(v['warm']-v['cold'])/args.repeat:.1f},"
                  f"{v['edit']-v['cold']},{v['after']-v['edit']}",flush=True)


if __name__=="__main__":
    main()

