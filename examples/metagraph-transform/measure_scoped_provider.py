#!/usr/bin/env python3
"""Measure closed controls, open probes and materialization with Callgrind, after checking emitted reports."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from scoped_report import expected_report


def workloads():
    for kind,n,k in [("prepare",768,0),("read",16,4),("read",768,96),
                     ("fork",16,2),("fork",768,32),("ground-read",768,96),("ground-fork",768,32)]:
        roots=[f"(bulk {i})" for i in range(n)]
        ground=kind.startswith("ground")
        if "fork" in kind:
            roots += ["(gate)", "(cell fixed)" if ground else "(cell $x)",
                      "(mirror fixed)" if ground else "(mirror $x)",*[f"(opt {i})" for i in range(k)]]
            if ground:
                roots.append("(rule choose (take (gate)) (read (opt $v) (cell fixed)) (make (done $v)))")
            else:
                roots.append("(rule choose (take (gate)) (read (opt $v) (cell $x)) (tell (= $v $x)) (make (done)))")
        else:
            roots.append("(other a)" if ground else "(other $x)")
            roots += [f"(rule miss{i} (read (needle {i})) (make (never)))" for i in range(k)]
        yield kind,n,k,ground,"\n".join(roots)+"\n"


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path,help="output of build_scoped_provider.py")
    args=parser.parse_args()
    base=args.build.resolve(strict=True)
    records=csv.writer(sys.stdout,lineterminator="\n")
    records.writerow(["workload","background","rules_or_choices","binary","region","instructions"])
    with tempfile.TemporaryDirectory() as work:
        path=Path(work)/"work.tcalc"
        trace=Path(work)/"count.ir"
        for kind,n,k,ground,source in workloads():
            path.write_text(source)
            opts=["--profile","step=one;store=multiset;budget=1",path]
            oracle=subprocess.run([base/"cetta-original","--lang","tcalc",*opts],capture_output=True,check=True)
            for name in ("cetta-original","cetta-scan","cetta-scoped","cetta-bulk"):
                if name=="cetta-bulk" and not (base/name).is_file(): continue
                if not ground and name=="cetta-original": continue
                binary=base/name
                regions=[("whole",None)]
                if kind!="prepare":
                    probe="sp_open_with_residents" if name in ("cetta-scoped","cetta-bulk") and not ground else "sp_open"
                    regions.append(("probe",probe))
                if "fork" in kind:
                    commit="sp_commit_bindings" if not ground else "sp_commit"
                    regions.append(("commit",commit))
                for label,symbol in regions:
                    cli=["valgrind","--tool=callgrind","--quiet",f"--callgrind-out-file={trace}"]
                    if symbol: cli+=["--collect-atstart=no",f"--toggle-collect={symbol}"]
                    flags=["--profile",opts[1]+("" if ground else ";store-atoms=open"),path]
                    p=subprocess.run([*cli,binary,"--lang","tcalc","--space-engine","native",*flags],
                                     capture_output=True,timeout=120,check=True)
                    if p.stdout!=expected_report(oracle.stdout,not ground) or p.stderr:
                        raise ValueError(f"{kind}/{name}: semantic disagreement or diagnostic")
                    summary=re.search(r"^summary: (\d+)$",trace.read_text(),re.M)
                    if not summary or int(summary[1])<=0: raise ValueError(f"unobserved {name}/{symbol}")
                    records.writerow([kind,n,k,name,label,int(summary[1])]); sys.stdout.flush()


if __name__=="__main__":
    main()
