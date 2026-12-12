#!/usr/bin/env python3
"""Check the per-run grant against the original provider and the private explorer."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from scoped_report import expected_report, OPEN_REFUSALS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    args = parser.parse_args()
    root = args.build.resolve(strict=True)
    # Even setting the superseded switch cannot grant permission.
    env = dict(os.environ, CETTA_TCALC_OPEN_SPACE="1")
    total = 0
    with TemporaryDirectory() as work:
        p = Path(work)/"test.tcalc"
        def run(exe, host, prof):
            cmd = [root/exe, "--lang", "tcalc"]
            if host: cmd.extend(("--space-engine",host))
            r = subprocess.run([*cmd,"--profile",prof,p],capture_output=True,env=env,timeout=20)
            return r.returncode,r.stdout,r.stderr
        for host in ("native","native-candidate-exact"):
            for name,src,used in [
                ("ground","(edge a b)\n(rule f (take (edge $x $y)) (make (done $x)))",[False]*3),
                ("delayed","(seed)\n(rule f (take (seed)) (make (phase)))\n"
                 "(rule g (take (phase)) (make (live $z $z)))",[False,True,True]),
                ("already open","(live $x)\n(rule close (take (live $x)) (make (done)))",[True]*3),
                ("unreachable open output","(seed)\n(rule f (take (missing)) (make (live $z)))",[False]*3),
            ]:
                p.write_text(src+"\n")
                for n,actual_use in enumerate(used,1):
                    profile=f"step=one;budget={n}"
                    private=run("cetta-original",None,profile)
                    default=run("cetta-original",host,profile)
                    if private[0] or ((default[0]==2 and default[2] in OPEN_REFUSALS)!=actual_use):
                        raise ValueError((name,n,"oracle",default,private))
                    for exe in ("cetta-scoped","cetta-scan","cetta-bulk"):
                        for flag in ("",";store-atoms=ground",";store-atoms=open"):
                            expected=(0,expected_report(private[1],actual_use),b"") if flag.endswith("open") else default
                            got=run(exe,host,profile+flag)
                            if got!=expected: raise ValueError((exe,name,n,flag,got,expected))
                            total+=1
            p.write_text("(live $x)\n")
            for flag in ("true", "shared", "", "ground;store-atoms=open", "open;store-atoms=ground"):
                r,out,err=run("cetta-bulk",host,"step=one;store-atoms="+flag)
                if r!=2 or out or b"store-atoms" not in err: raise ValueError(("invalid profile",flag,r,out,err))
                if ";" not in flag and err!=b"error: store-atoms accepts ground or open for a hosted run\n":
                    raise ValueError(("bad admission diagnostic",flag,err))
                total+=1
            for grant in ("ground","open"):
                got=run("cetta-bulk",None,"step=one;store-atoms="+grant)
                if got!=(2,b"",b"error: store-atoms requires a hosted tcalc space\n"): raise ValueError(got)
                total+=1
            private=run("cetta-original",None,"step=one")
            default=run("cetta-original",host,"step=one")
            ok=(0,expected_report(private[1],True),b"")
            if private[0] or default[2] not in OPEN_REFUSALS: raise ValueError(("unexpected controls",private,default))
            records=(ok,default,default,ok)
            def joined(i):
                return b"".join(rec[i]+f"[end {j} {rec[0]}]\n".encode() for j,rec in enumerate(records))
            actual=run("repeat-profile",host,"step=one;store-atoms=open")
            if actual!=(0,joined(1),joined(2)): raise ValueError(("per-process grant leaked",actual))
            total+=len(records)
    print(f"{total} profile observations: budget boundaries, unused grants, invalid settings and same-process isolation")


if __name__=="__main__":
    main()
