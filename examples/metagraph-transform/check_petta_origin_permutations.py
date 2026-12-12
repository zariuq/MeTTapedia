"""Move equal and overlapping declarations without renaming them to tag results.

Input patterns, expected matches and quoted answers are authored guest data.
The test records one original receipt per consumed quoted body; a blind route
is not counted as coverage. Randomization permutes declarations, not answers.
"""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile
from check_petta_application_origins import audit,require


def sources():
    rng=random.Random(40965)
    fixture=json.loads(Path(__file__).with_name("petta-origin-permutations.json").read_text())
    spec=fixture["clauses"]
    emitted=set()
    while len(emitted)<24:
        items=spec.copy()
        rng.shuffle(items)
        marks=[rng.randrange(4)==0 for _ in items]
        signature=tuple(zip(items,marks))
        if signature in emitted:
            continue
        emitted.add(signature)
        queries=[rng.choice(["a a","a b","b b"]),rng.choice(["z a","a z","b a"])]
        def eq(kind):
            return fixture["source"][kind]
        slots=[]
        def expected(label, vs, edit, first=False):
            matches=fixture["matches"][vs]
            word=[dict(slot=i,schema=eq(kind),value=matches[kind]) for i,kind in enumerate(slots)
                  if kind in matches]
            return dict(query=label,edit=edit,issued=word[:1] if first else word)
        code=["!(base-size (size-atom (collapse (get-atoms &self))))"]
        for n,(item,gap) in enumerate(zip(items,marks)):
            if gap:
                code.append(f"!(add-atom &self (ordinary-gap g{n}))")
                slots.append(None)
            code.append(f"!(add-atom &self {eq(item)})")
            slots.append(item)
        for label,vs in zip(["all-a","all-b"],queries):
            code.append(f"!({label} (collapse (port-origin {vs})))")
        code.append(f"!(first-cut (collapse (once (port-origin {queries[0]}))))")
        code += [f"!(remove-atom &self {eq(spec[0])})",f"!(add-atom &self {eq(spec[0])})",
                 "!(after-edit (collapse (port-origin gone b)))"]
        phase=len(slots)
        oracle=[expected("all-a",queries[0],phase),expected("all-b",queries[1],phase),
                expected("first-cut",queries[0],phase,True)]
        slots.remove(spec[0])
        slots.append(spec[0])
        oracle.append(expected("after-edit","gone b",phase+2))
        yield "\n".join(code)+"\n",oracle


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider",type=Path,required=True)
    parser.add_argument("--build",type=Path,required=True)
    parser.add_argument("--work-dir",type=Path)
    args=parser.parse_args()
    build=args.build.resolve(strict=True)
    require((build/"inputs.sha256").is_file(),"no pinned observer manifest")
    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        paths=[]
        rows=[]
        for i,(program,oracle) in enumerate(sources()):
            path=Path(work).resolve()/f"edits-{i}.metta"
            path.write_text(program)
            paths.append(path)
            rows.extend(oracle)
        require(len(rows)==4*len(paths),"truncated reference")
        receipts=sum(len(r["issued"]) for r in rows)
        for profile in ["default","extended"]:
            for route in ["compiled","search"]:
                env=os.environ.copy()
                env.pop("CETTA_OPEN_EQUATIONS_REFERENCE",None)
                if route=="search": env["CETTA_OPEN_EQUATIONS_REFERENCE"]="1"
                for i,path in enumerate(paths):
                    case=rows[4*i:4*i+4]
                    flags=["--lang","petta"]+([] if profile=="default" else ["--profile","extended"])
                    def run(name):
                        return subprocess.run([build/name,*flags,path],cwd=args.provider,capture_output=True,text=True,
                                              timeout=30,env=env,check=True)
                    plain,probe=run("control"),run("observer")
                    require(not plain.stderr and plain.stdout==probe.stdout,("guest output",i))
                    out=[l for l in plain.stdout.splitlines() if l!="true" and l!="(base-size 0)"]
                    expected=[f'({r["query"]} ('+' '.join(o["value"] for o in r["issued"])+'))' for r in case]
                    require(out==expected,(i,out,expected))
                    try:
                        audit(probe.stderr,case,route)
                    except ValueError as exc:
                        raise ValueError((profile,route,path.name,case,exc)) from exc
                print(f"{profile}/{route}: {len(paths)} catalogues, {len(rows)} calls, {receipts} original receipts")


if __name__=="__main__":
    main()

