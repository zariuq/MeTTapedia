"""Check original equation activations against the member's authored fixture.

Run complete histories and every query prefix separately. A zero-event route,
reconstructed second lookup, wrong first demand, or stale provenance fails.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def audit(text, expected, route):
    by_key, events, attempts = {}, [], []
    for line in text.splitlines():
        attempt = re.fullmatch(r"\[application-attempt\] (\d+) (\d+) (\d+)",line)
        if attempt:
            k = tuple(map(int,attempt.groups()))
            require(route=="compiled" and k in by_key,("activation without original compiled slot",k))
            attempts.append(k)
            continue
        p = re.fullmatch(r"\[compiled-declaration\] (\d+) (\d+) (\d+) (.*)",line)
        if p:
            k = tuple(map(int,p.groups()[:3]))
            require(k not in by_key or by_key[k] == p[4], ("ambiguous source slot", k))
            by_key[k] = p[4]
            continue
        p = re.fullmatch(r"\[application-origin\] (compiled|search) (\d+) (\d+) (\d+)(?: (.*))?",line)
        require(p is not None,("unexpected observer output",line))
        require(p[1] == route,("uncovered route",p[1],route))
        k = tuple(map(int,p.groups()[1:4]))
        require(route == "search" or k in by_key, ("missing compilation origin",k))
        if route=="compiled":
            require(k in attempts,("publication without an original activation",k))
        events.append((*k,p[5] if route=="search" else by_key[k]))
    wanted = [(r["edit"],o["slot"],o["schema"]) for r in expected for o in r["issued"]]
    require(len(wanted) == len(events), ("wrong number of original events",route,events,wanted))
    clocks = {}
    require(len({i for i,*_ in events}) == 1, "changed space lifetime")
    for (_,rev,pos,decl),(edition,slot,src) in zip(events,wanted):
        require((pos,decl)==(slot,src), ("wrong original declaration",pos,decl,slot,src))
        require(clocks.setdefault(edition,rev)==rev, "split unchanged entry revision")
    ordered = [clocks[k] for k in sorted(clocks)]
    require(ordered == sorted(set(ordered)), "stale or regressing entry revision")
    return events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build",type=Path,help="private build with control, observer and inputs.sha256")
    parser.add_argument("--provider",type=Path,required=True,help="provider root for standard libraries")
    parser.add_argument("--work-dir",type=Path)
    args = parser.parse_args()
    build = args.build.resolve(strict=True)
    require((build/"inputs.sha256").is_file(), "observer build has no completed manifest")
    fixture = Path(__file__).with_name("petta-application-origin.metta")
    rows = json.loads(fixture.with_suffix(".expected.json").read_text())
    require([r["query"] for r in rows] == ["word-one","word-two","limited","word-edited"],"incomplete reference")
    lines = [line for line in fixture.read_text().splitlines() if line.strip()]
    markers = [next(i for i,s in enumerate(lines) if s.startswith("!("+r["query"]+" ")) for r in rows]
    require(markers[-1]==len(lines)-1, "untested fixture tail")
    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        for route in ["compiled","search"]:
            for profile in ["default","extended"]:
                for cut,i in enumerate(markers,1):
                    prefix = Path(work)/"prefix.metta"
                    prefix.write_text("\n".join(lines[:i+1])+"\n")
                    env = os.environ.copy()
                    env.pop("CETTA_OPEN_EQUATIONS_REFERENCE",None)
                    if route=="search":
                        env["CETTA_OPEN_EQUATIONS_REFERENCE"]="1"
                    args_=["--lang","petta"]+([] if profile=="default" else ["--profile","extended"])+[prefix]
                    def run(binary):
                        return subprocess.run([build/binary,*args_],cwd=args.provider,env=env,
                                              text=True,capture_output=True,check=True,timeout=30)
                    normal, observed = run("control"),run("observer")
                    require(not normal.stderr and observed.stdout==normal.stdout,("control mismatch",normal,observed))
                    expected = rows[:cut]
                    answers = [s for s in normal.stdout.splitlines() if s.startswith(("(word-", "(limited "))]
                    wanted = [f'({r["query"]} ('+' '.join(o["value"] for o in r["issued"])+'))' for r in expected]
                    require(answers==wanted and normal.stdout.splitlines()[0]=="(base-size 0)",("wrong answer or entry baseline",answers,wanted))
                    audit(observed.stderr,expected,route)
                    if cut==len(rows):
                        # Exchange the two identical declarations without changing a single printed answer.
                        corrupt = [dict(r,issued=list(r["issued"])) for r in expected]
                        a,b = corrupt[0]["issued"][:2]
                        require(a["value"]==b["value"] and a["slot"]!=b["slot"],"weak duplicate control")
                        corrupt[0]["issued"][:2]=[b,a]
                        try:
                            audit(observed.stderr,corrupt,route)
                        except ValueError as exc:
                            require("wrong original declaration" in str(exc),("wrong mutant failure",exc))
                        else:
                            raise ValueError("observer accepted exchanged equal declarations")
                print(f"{profile}/{route}: every query prefix, first demand, edit and duplicate-origin mutant checked")


if __name__=="__main__":
    main()

