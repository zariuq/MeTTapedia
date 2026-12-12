#!/usr/bin/env python3
"""A depth cut must not force exponential validation of an open shared key."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from scoped_report import expected_report, OPEN_REFUSALS


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline",type=Path)
    parser.add_argument("candidate",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory() as work:
        p=Path(work)/"growth.tcalc"
        p.write_text("(cell $x)\n(rule grow (take (cell $x)) (make (cell (g $x $x))))\n")
        for n in (1,12,40):
            profile=f"step=one;budget={n}"
            def run(binary,host,settings):
                return subprocess.run([binary.resolve(strict=True),"--lang","tcalc",
                                       *(["--space-engine",host] if host else []),"--profile",settings,p],
                                      capture_output=True,timeout=10)
            private=run(args.baseline,None,profile)
            suffix=f"(explored (states {n+1}) (work {n}) (finished false) (cycle false))\n".encode()
            if private.returncode or private.stderr or not private.stdout.endswith(suffix) or private.stdout.count(b"\n")!=2:
                raise ValueError(("private frontier",n,private.stdout,private.stderr))
            for mode in ("native","native-candidate-exact"):
                old=run(args.candidate,mode,profile)
                if old.returncode!=2 or old.stdout or old.stderr not in OPEN_REFUSALS: raise ValueError(old)
                grant=run(args.candidate,mode,profile+";store-atoms=open")
                if grant.returncode or grant.stderr or grant.stdout!=expected_report(private.stdout,True):
                    raise ValueError(("open frontier",n,mode,grant.stdout,grant.stderr))
    print("Both providers: ground refusal and open growth at depths 1, 12 and 40 preserve the exact cut")


if __name__=="__main__":
    main()
