#!/usr/bin/env python3
"""Recheck one ordinary workload with a common executable path and shuffled order."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import platform
import random
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source",type=Path)
    parser.add_argument("build",type=Path)
    parser.add_argument("--repeats",type=int,default=10)
    parser.add_argument("--workload",choices=("relation_take_over","presence_table_churn"),default="relation_take_over")
    args=parser.parse_args()
    tree=args.source.resolve(strict=True)
    build=args.build.resolve(strict=True)
    baseline=None
    records=csv.writer(sys.stdout,lineterminator="\n")
    records.writerow(["workload","layout","rep","variant","instructions","answer_sha256"])
    rng=random.Random(137)
    if args.repeats<1: parser.error("repeats must be positive")
    with TemporaryDirectory(dir=build) as temp:
        work=Path(temp)
        path=work/"cetta"
        for folder in ("lib","langdef"): (work/folder).symlink_to(tree/folder)
        for i in range(args.repeats):
            names=["cetta-original","cetta-scoped","cetta-bulk"]
            rng.shuffle(names)
            for name in names:
                shutil.copy2(build/name,path)
                for fixed in (True,False):
                    cmd=["perf","stat","-x,","-o",work/"stats","-e","instructions:u","--",
                         path,"--lang","he",f"tests/petta/{args.workload}.metta"]
                    if fixed: cmd=["setarch",platform.machine(),"-R",*cmd]
                    r=subprocess.run(cmd,cwd=tree,env=dict(os.environ,CETTA_PLACEMENT_KEY="1",LC_ALL="C",TMPDIR=temp),
                                     capture_output=True,check=True,timeout=60)
                    if baseline is None: baseline=r.stdout
                    if r.stderr or r.stdout!=baseline: raise ValueError((name,r.stdout,r.stderr))
                    m=re.search(r"^(\d+),,instructions:u,",(work/"stats").read_text(),re.M)
                    if m is None: raise ValueError("no instruction count")
                    records.writerow([args.workload,"fixed" if fixed else "random",i,name,m[1],hashlib.sha256(r.stdout).hexdigest()])
                    sys.stdout.flush()


if __name__=="__main__":
    main()
