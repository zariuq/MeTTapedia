"""Native visitor-stop boundary across imports (EquationMemberVisits.assess).

Two imports each offer two values; self has no matching declarations.
An entry snapshot is not an emitted answer. The stop after answer four
has the same answer word as exhaustion and a different end reason.
"""
import argparse
import itertools
from pathlib import Path
import re
import subprocess


CASES = list(itertools.product(range(2), range(2), range(2), range(6)))
# cut -> (members entered including self, number emitted, end reason)
EXPECTED = [(3,4,"exhausted"), (2,1,"visitor-stop"), (2,2,"visitor-stop"),
            (3,3,"visitor-stop"), (3,4,"visitor-stop"), (3,4,"exhausted")]


def require(test, detail):
    if not test:
        raise ValueError(detail)


def check(lines, observed):
    at = iter(lines)
    results = []
    for case in CASES:
        start = next(at, "").split()
        require(len(start)==8 and start[0]=="start" and tuple(map(int,start[1:5]))==case, ("wrong case", case, start))
        owners = list(map(int,start[5:]))
        require(len(set(owners))==3,"member alias in fixture")
        count, n, reason = EXPECTED[case[-1]]
        entered, snapshots, offers = [], [], []
        revision = None
        for line in at:
            if line.startswith("end "):
                require(line==f"end {n} {reason}",("wrong terminal",case,line))
                break
            match = re.fullmatch(r"\[he-member\] (\d+) (\d+) \(port-he-origin select\)",line)
            if match:
                entered.append(int(match[1]))
                revision = int(match[2])
                continue
            match = re.fullmatch(r"\[he-declaration\] (\d+) \(= \(port-he-origin select\) (\d+)\)",line)
            if match and entered:
                snapshots.append((entered[-1], int(match[1]), int(match[2])))
                continue
            match = re.fullmatch(r"\[he-original\] (\d+) (\d+) (\d+) (\d+)",line)
            require(match and entered and int(match[1])==entered[-1] and int(match[2])==revision,
                    ("unattributed emission",case,line))
            offers.append((int(match[1]),int(match[3]),int(match[4])))
        else:
            raise ValueError(("missing terminal",case))
        require(entered==(owners[:count] if observed else []),("wrong members",case,entered))
        raw = [(owners[1+i//2],i%2,i) for i in range(4)]
        require(snapshots==(raw[:2*(count-1)] if observed else []),("wrong inventory",case,snapshots))
        require(len(offers)==(n if observed else 0) and len(set(offers))==len(offers)
                and all(event in raw and event[0]==owners[1+i//2] for i,event in enumerate(offers)),
                ("wrong offers",case,offers))
        results.append((n,reason))
    require(next(at,None) is None,"trailing cases")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path)
    args = parser.parse_args()
    def run(name):
        return subprocess.run([args.build.resolve()/name],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              text=True,check=True,timeout=30).stdout.splitlines()
    control = check(run("cut-control"),False)
    captured = run("cut-observed")
    require(check(captured,True)==control,"observer changed the terminal observation")

    for cut in (2,4):
        corrupted=captured.copy()
        i=next(i for i,l in enumerate(corrupted) if l.startswith(f"start 0 0 0 {cut} "))
        owner=corrupted[i].split()[-1]
        end=corrupted.index(f"end {cut} visitor-stop",i)
        if cut==2:
            corrupted.insert(end,f"[he-member] {owner} 0 (port-he-origin select)")
            wanted="wrong members"
        else:
            corrupted[end]="end 4 exhausted"
            wanted="wrong terminal"
        try:
            check(corrupted,True)
        except ValueError as exc:
            require(exc.args[0][0]==wanted,("unintended rejection", exc))
        else:
            raise ValueError("invalid cut trace accepted")
    print("48 visitor histories agree. Later-member visit and false exhaustion rejected.")


if __name__=="__main__":
    main()
