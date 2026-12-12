#!/usr/bin/env python3
"""Price one patch at a time, keeping program, interpretation and observations fixed."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from scoped_report import expected_report


def cases():
    for depth in (4,14):
        fuel="(s "*depth+"z"+")"*depth
        yield ("eager-key-on-open-growth",depth,"unit","dag",True,
               f"(keep $t)\n(open $t)\n(fuel {fuel})\n"
               "(rule double (take (open (pair $x $x)) (fuel (s $n))) (make (open $x) (fuel $n)))\n"
               "(rule stop (take (keep $k) (fuel z)) (make (done)))\n")
    for copies in (1,512):
        yield ("counted-change",copies,"dag","counted",True,
               "(gate)\n(cell $x)\n"+"(mirror $x)\n"*copies+
               "(rule set (take (gate)) (read (cell $x)) (tell (= $x yes)) (make (set)))\n")
        yield ("checked-write",copies,"counted","scoped",False,
               "(gate)\n"+"(spare)\n"*copies+
               "(rule end (take (gate)) (make (done)))\n")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path,help="build_scoped_provider.py --price-stages output")
    root=parser.parse_args().build.resolve(strict=True)
    csvout=csv.writer(sys.stdout,lineterminator="\n")
    csvout.writerow(["change","size","stage","binary_sha256","process_instructions"])
    with TemporaryDirectory() as work:
        p=Path(work)/"sample.tcalc"
        trace=p.with_suffix(".ir")
        for case,n,left,right,needed,src in cases():
            p.write_text(src)
            opts=["--lang","tcalc"]
            run=lambda cmd:subprocess.run(cmd,capture_output=True,timeout=120,check=True)
            private=run([root/"cetta-original",*opts,"--profile","step=one",p])
            if private.stderr: raise ValueError(private.stderr)
            profile="step=one;store-atoms=open" if needed else "step=one"
            for stage in (left,right):
                binary=root/("cetta-"+stage)
                res=run(["valgrind","--tool=callgrind","--quiet",f"--callgrind-out-file={trace}",
                         binary,*opts,"--space-engine","native","--profile",profile,p])
                if res.stderr or res.stdout!=expected_report(private.stdout,needed):
                    raise ValueError((case,n,stage,res.stderr,res.stdout))
                count=re.search(r"^summary: (\d+)$",trace.read_text(),re.M)
                if not count or not int(count[1]): raise ValueError("missing instruction count")
                with binary.open("rb") as f: pin=hashlib.file_digest(f,"sha256").hexdigest()
                csvout.writerow([case,n,stage,pin,count[1]])
                sys.stdout.flush()
        for shape in ("closed","mixed"):
            for stage in ("unit","dag"):
                binary=root/("key-cetta-"+stage)
                res=run(["valgrind","--tool=callgrind","--quiet",f"--callgrind-out-file={trace}",
                         "--collect-atstart=no","--toggle-collect=tc_canonical_key",binary,shape])
                if res.stderr or res.stdout!=b"100 canonical bags of 128 distinct terms\n":
                    raise ValueError((shape,stage,res.stdout,res.stderr))
                count=re.search(r"^summary: (\d+)$",trace.read_text(),re.M)
                if not count or not int(count[1]): raise ValueError("unobserved canonical-key calls")
                with binary.open("rb") as f: pin=hashlib.file_digest(f,"sha256").hexdigest()
                csvout.writerow(["key-region-"+shape,128,stage,pin,count[1]])
                sys.stdout.flush()


if __name__=="__main__":
    main()
