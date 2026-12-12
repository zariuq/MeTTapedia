#!/usr/bin/env python3
"""Use physical tcalc atoms to observe legality; weights are an external readout."""
import argparse
from itertools import product
import json
from math import prod
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

from check_open_ports_host import read_expr


def selections(atoms,takes,reads,allow):
    domain=[i for i,a in enumerate(atoms) if allow(a)]
    out=set()
    for word in product(domain,repeat=len(takes)+len(reads)):
        taken=word[:len(takes)]
        if (len(set(taken))!=len(taken) or set(taken).intersection(word[len(takes):]) or
                any(atoms[i]["label"]!=p for i,p in zip(word,takes+reads,strict=True))):
            continue
        out.add(word)
    return out


def observe(words,atoms):
    return sum(prod(atoms[i]["weight"] for i in w) for w in words)


def expected(atoms,takes,reads):
    a,b=(selections(atoms,takes,reads,lambda i:i[side]) for side in ("old","new"))
    return [observe(a&b,atoms),observe(a-b,atoms),observe(b-a,atoms)]


def run_host(binary,engine,path,case,allow):
    atoms=case["atoms"]; ts=case["takes"]; rs=case["reads"]
    def item(label,slot): return f"(item ({label}) {slot})"
    alive=[i for i,a in enumerate(atoms) if allow(a)]
    lines=["(gate)",*(item(atoms[i]["label"],f"id{i}") for i in alive)]
    slots=[f"$v{i}" for i in range(len(ts)+len(rs))]
    inputs=[item(a,v) for a,v in zip(ts+rs,slots,strict=True)]
    fields=["(take (gate) "+" ".join(inputs[:len(ts)])+")"]
    if rs: fields.append("(read "+" ".join(inputs[len(ts):])+")")
    fields.append("(make (proof "+" ".join(slots)+"))")
    path.write_text("\n".join([*lines,"(rule pick "+" ".join(fields)+")"])+"\n")
    r=subprocess.run([binary,"--lang","tcalc",*(["--space-engine",engine] if engine else []),
                      "--profile","step=one",path],capture_output=True,check=True,timeout=10)
    if r.stderr: raise ValueError((case["name"],r.stderr))
    lines=[read_expr(s) for s in r.stdout.decode().splitlines()]
    if (lines[0][0]!="interpretation" or lines[-1][0]!="explored" or
            dict(lines[-1][1:])["finished"]!="true"): raise ValueError(lines)
    words=set(); unchanged=False
    for tag,*body in lines[1:-1]:
        if tag!="outcome": raise ValueError((case["name"],body))
        proof=[x for x in body if x and x[0]=="proof"]
        if not proof:
            if unchanged or sorted(body)!=sorted([("gate",),*(("item",(atoms[i]["label"],),f"id{i}") for i in alive)]):
                raise ValueError((case["name"],"unexpected no-firing observation",body))
            unchanged=True
            continue
        if len(proof)!=1: raise ValueError(proof)
        if any(not re.fullmatch("id[0-9]+",s) for s in proof[0][1:]): raise ValueError(proof)
        word=tuple(int(s[2:]) for s in proof[0][1:])
        if word in words or len(word)!=len(slots): raise ValueError(word)
        words.add(word)
        residue=sorted(("item",(atoms[i]["label"],),f"id{i}") for i in alive if i not in word[:len(ts)])
        if sorted(x for x in body if x!=proof[0])!=residue: raise ValueError((case["name"],"residue",body))
    if unchanged==bool(words): raise ValueError((case["name"],"wrong empty-search observation"))
    return words


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures",type=Path)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--binary",type=Path)
    mode.add_argument("--emit-cases",action="store_true",help="print the independent fixture without running a native engine")
    parser.add_argument("--samples",type=int,default=80)
    parser.add_argument("--seed",type=int,default=9327)
    args=parser.parse_args()
    cases=json.loads(args.fixtures.read_text()); rng=random.Random(args.seed)
    for i in range(args.samples):
        atoms=[dict(label=rng.choice("ab"),weight=rng.randrange(6),old=bool(rng.randrange(2)),
                    new=bool(rng.randrange(2))) for _ in range(rng.randrange(6))]
        ts=[rng.choice("ab") for _ in range(rng.randrange(3))]
        rs=[rng.choice("ab") for _ in range(rng.randrange(3))]
        cases.append(dict(name=f"random-{i}",atoms=atoms,takes=ts,reads=rs,expected=expected(atoms,ts,rs)))
    if args.emit_cases:
        print(json.dumps(cases)); return
    count=0
    with TemporaryDirectory() as work:
        root=Path(work)
        for case in cases:
            atoms=case["atoms"]; ts=case["takes"]; rs=case["reads"]
            if expected(atoms,ts,rs)!=case["expected"]: raise ValueError(case)
            if not args.binary: continue
            for engine in (None,"native","native-candidate-exact"):
                old,new,both=[run_host(args.binary.resolve(strict=True),engine,root/"case.tcalc",case,allow)
                              for allow in (lambda a:a["old"],lambda a:a["new"],lambda a:a["old"] and a["new"])]
                if (old!=selections(atoms,ts,rs,lambda a:a["old"]) or
                    new!=selections(atoms,ts,rs,lambda a:a["new"]) or both!=old&new or
                    [observe(both,atoms),observe(old-new,atoms),observe(new-old,atoms)]!=case["expected"]):
                    raise ValueError((case["name"],engine,old,new,both))
                count+=3
    print(f"{len(cases)} edits, {count} tcalc runs; compared exact selected occurrences and residues")


if __name__=="__main__":
    main()
