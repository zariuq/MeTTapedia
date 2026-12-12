"""Check the fixture's clause schedules with a value matcher and guest evaluators.

The two physical programs install the same clauses in different orders.
Only passive heads are exercised; the test does not dispatch a prepared
runtime route or treat an unobserved callback as a declaration citation.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
from check_equation_emission_vectors import parse, require, var


def match(p, v, env):
    if var(p):
        if p in env:
            return v == env[p]
        env[p] = v
        return True
    if not isinstance(p, tuple):
        return p == v
    if not isinstance(v, tuple):
        return False
    if len(p) == 3 and p[0] == "cons":
        return bool(v) and match(p[1], v[0], env) and match(p[2], v[1:], env)
    return fields(p, v, env)


def fields(ps, vs, env):
    return len(ps) == len(vs) and all(match(p, v, env) for p, v in zip(ps, vs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--swi-petta", type=Path)
    parser.add_argument("--modes", nargs="+", choices=["default","off","linear","index","conjunctive","verify"],
                        default=["default"], help="CeTTa PeTTa match-decision routes to compare")
    parser.add_argument("--work-dir", type=Path)
    args = parser.parse_args()
    fixture = json.loads(args.fixture.read_text())
    require(fixture["format"]=="petta-clause-order-v1","wrong fixture")
    cases = {s["name"]:s for s in fixture["plans"] if s["host"]}
    require(len(cases)==sum(s["host"] for s in fixture["plans"]), "duplicate sample")
    emitted = {n:[] for n in cases}
    witnesses=fixture["separatingCalls"]
    require(set(witnesses)=={name for name,s in cases.items() if s["result"]=="conflict"},
            "missing or extraneous separating call")
    for name,s in cases.items():
        pats = [[parse(term) for term in ps] for ps in s["patterns"]]
        witness = witnesses.get(name)
        for arguments in ([witness] if witness is not None else [])+s["probes"]:
            values = [parse(term) for term in arguments]
            selected = [i for i,p in enumerate(pats) if fields(p,values,{})]
            def output(order):
                return [f"hit{i}" for i in order if i in selected]
            source,target=output(range(len(pats))),output(s["order"])
            if witness==arguments:
                require(source!=target,("not a separating input",name,arguments))
            if s["result"]=="ready":
                require(source==target,("unexpected order sensitivity",name,arguments))
            emitted[name].append(dict(name=name,arguments=arguments,source=source,target=target,witness=witness))

    code, expected, labels = [], [], []
    for n,(name,s) in enumerate(cases.items()):
        results=emitted[name]
        witnesses=[results[0]["witness"]] if results and s["result"]=="conflict" else []
        require([r["arguments"] for r in results]==witnesses+s["probes"], ("truncated or reordered input",name))
        for mode,order in [("source",range(len(s["patterns"]))),("target",s["order"])]:
            symbol = f"order-probe-{n}-{mode}"
            for i in order:
                args_=" ".join(s["patterns"][i])
                code.append(f"(= ({symbol} {args_}) hit{i})")
            for r in results:
                args_=" ".join(r["arguments"])
                code.append(f"!(collapse ({symbol} {args_}))")
                expected.append("("+" ".join(r[mode])+")")
                labels.append((name,mode,r["arguments"]))
    print(f"{len(cases)} passive catalogues, {sum(len(v) for v in emitted.values())} independent argument selections.")
    engines=[]
    if args.cetta:
        binary=args.cetta.resolve(strict=True)
        for profile in ["default","extended"]:
            for mode in args.modes:
                engines.append((f"CeTTa PeTTa {profile}/{mode}",[binary,"--lang","petta"]+
                                ([] if profile=="default" else ["--profile","extended"]),mode))
    if args.swi_petta:
        engines.append(("SWI PeTTa",["bash",args.swi_petta.resolve(strict=True),"--silent"],"default"))
    with tempfile.TemporaryDirectory(dir=args.work_dir) as td:
        file=Path(td)/"ordered-clauses.metta"
        file.write_text("\n".join(code)+"\n")
        failures = []
        for label,cmd,mode in engines:
            env=dict(os.environ,RUST_LOG="error")
            env.pop("CETTA_PETTA_MATCH_DECISION",None)
            if mode != "default":
                env["CETTA_PETTA_MATCH_DECISION"]=mode
            proc=subprocess.run([*cmd,file],capture_output=True,text=True,timeout=60,check=True,env=env)
            got=proc.stdout.splitlines()
            require(not proc.stderr and len(got)==len(expected), (label,len(got),len(expected),proc.stderr))
            wrong=[(key,actual,want) for key,actual,want in zip(labels,got,expected) if actual!=want]
            if wrong:
                failures.append((label,wrong))
                print(f"{label}: {len(wrong)}/{len(got)} mismatched; first: {wrong[0]}")
            else:
                print(f"{label}: {len(got)} original and reordered guest answer words.")
            for fixture_name,want in [
                ("petta-clause-observers.metta",["(first second)","(second first)","(first second)","(second first)","(yes)","(probe-effect)"]),
                ("petta-clause-order-tail.metta",["(first)","(first)","(second)"])]:
                control=subprocess.run([*cmd,args.fixture.resolve().with_name(fixture_name)],capture_output=True,
                                       text=True,timeout=60,check=True,env=env)
                require(not control.stderr,(label,fixture_name,control.stderr))
                if control.stdout.splitlines()!=want:
                    failures.append((label,fixture_name,control.stdout.splitlines(),want))
                    print(f"{label}: {fixture_name}: got {control.stdout.splitlines()}, expected {want}")
        require(not failures,failures)


if __name__=="__main__":
    main()

