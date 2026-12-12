#!/usr/bin/env python3
"""Check all flat tcalc/CHR/ρ corpus files with their authored profiles and golden outputs."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
from scoped_report import expected_report, OPEN_REFUSALS


def run(exe, host, profile, f, enabled=False):
    if enabled: profile=(profile+";" if profile else "")+"store-atoms=open"
    return subprocess.run([exe,"--lang","tcalc",*(["--space-engine","native"] if host else []),
                           *(["--profile",profile] if profile else []),f],capture_output=True,timeout=60)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("control",type=Path)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("fixtures",type=Path)
    args=parser.parse_args()
    control,candidate=args.control.resolve(strict=True),args.candidate.resolve(strict=True)
    stats=Counter()
    refused_by_axis=Counter()
    admitted=[]
    failed=[]
    for f in sorted(p for p in args.fixtures.iterdir() if p.suffix in (".tcalc",".chr",".rho")):
        expected=f.with_suffix(".expected").read_bytes()
        header=f.read_text().splitlines()[:1]
        m=re.match(r"^(?:;|//|%) profile: (.*)$",header[0]) if header else None
        profile=m[1] if m else None
        def obs(r): return r.returncode,r.stdout,r.stderr
        def refusal(r): return r.returncode==2 and not r.stdout and r.stderr.startswith(b"error: tcalc on a CeTTa space: ")
        private=run(control,False,profile,f)
        default=run(control,True,profile,f)
        if obs(default)!=obs(run(candidate,True,profile,f)):
            failed.append((f.name,"default hosted route changed")); continue
        host=run(candidate,True,profile,f,True)
        if obs(private)!=obs(run(candidate,False,profile,f)) or private.stdout+private.stderr!=expected:
            failed.append((f.name,"private/golden")); continue
        if refusal(host):
            if not refusal(default):
                failed.append((f.name,"lost existing hosted admission"))
            axis=re.search(rb": its (\w+) is not yet run here",host.stderr)
            refused_by_axis[axis[1].decode() if axis else "other"]+=1
            stats["unsupported"]+=1; continue
        needed=refusal(default) and default.stderr in OPEN_REFUSALS
        if (host.returncode,host.stdout,host.stderr)!=(private.returncode,expected_report(private.stdout,needed),private.stderr):
            failed.append((f.name,"host differs")); continue
        if host.returncode:
            stats["diagnostic"]+=1; continue
        stats["hosted"]+=1
        old=default
        if needed: admitted.append(f.name)
        elif obs(old)!=obs(host): failed.append((f.name,"changed earlier hosted result"))
    if not stats["hosted"] or not admitted: raise ValueError("no scoped hosted admissions exercised")
    print("authored corpus:",dict(stats),"first unsupported axis:",dict(refused_by_axis),
          "new hosted admissions:",len(admitted),admitted)
    if failed: raise ValueError(str(failed))


if __name__=="__main__":
    main()
