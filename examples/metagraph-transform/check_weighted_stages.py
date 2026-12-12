#!/usr/bin/env python3
"""Recompute three ordinary Nat programs. Rule deletion removes the rule.
Derivation counts permit subtraction here, independently of the tagged algebra."""
import argparse
import json
from math import prod
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

def parts(k=0,l=0,g=0):
    return dict(kept=k,lost=l,gained=g)

def annotation(p,side):
    return p["kept"]+(p[side] if side!="kept" else 0)

def stages(name,seeds,rules,depth):
    def run(side):
        coeff=[annotation(p,side) for p in seeds]
        enabled=[(c,annotation(c["weight"],side)) for c in rules if annotation(c["weight"],side)]
        layers=[[0]*len(seeds)]
        for _ in range(depth):
            layer=coeff.copy()
            for c,w in enabled:
                v=w*prod(layers[-1][i] for i in c["reads"])
                for i in c["makes"]: layer[i]+=v
            layers.append(layer)
        return layers
    kept,old,new=map(run,("kept","lost","gained"))
    changed=lambda p:p["lost"]!=0 or p["gained"]!=0
    base={i for i,p in enumerate(seeds) if changed(p)}
    for c in rules:
        if changed(c["weight"]): base.update(c["makes"])
    # Independent indexed forward search. Read ports can repeat in a
    # derivation, but marking a target twice never means recomputing it twice.
    outgoing=[set() for _ in seeds]
    for c in rules:
        if any(c["weight"].values()):
            for i in c["reads"]: outgoing[i].update(c["makes"])
    seen=set(); result=[]
    for n in range(depth+1):
        result.append([dict(parts=parts(k,o-k,v-k),marked=i in seen)
                       for i,(k,o,v) in enumerate(zip(kept[n],old[n],new[n],strict=True))])
        seen=base.union(*(outgoing[i] for i in seen))
    return dict(name=name,seeds=seeds,rules=rules,stages=result)

def clause(rs,ms,w):
    return dict(reads=rs,makes=ms,weight=w)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root",type=Path)
    parser.add_argument("--samples",type=int,default=80)
    parser.add_argument("--seed",type=int,default=417)
    args=parser.parse_args(); rng=random.Random(args.seed)
    cases=[
        stages("withdraw cyclic seed",[parts(0,1,0)],[clause([0],[0],parts(1))],5),
        stages("equal replacement and blocked head",[parts(0,4,4),parts(),parts(),parts()],
               [clause([0],[1],parts(1)),clause([0,2],[3],parts(1))],4),
        stages("replace rule and seed",[parts(2,3,5),parts()],
               [clause([0,0],[1,1],parts(0,2)),clause([0],[1],parts(0,0,3))],3),
        stages("empty premises repeated rule",[parts()],[clause([],[0],parts(2,3,1))]*2,3),
    ]
    for i in range(args.samples):
        size=rng.randrange(1,6)
        coin=lambda:parts(*(rng.choice([0,0,0,1,2]) for _ in range(3)))
        ports=lambda:[rng.randrange(size) for _ in range(rng.randrange(3))]
        cases.append(stages(f"generated-{i}",[coin() for _ in range(size)],
                            [clause(ports(),ports(),coin()) for _ in range(rng.randrange(5))],
                            rng.randrange(1,5)))
    with TemporaryDirectory() as work:
        p=Path(work)/"cases.json";p.write_text(json.dumps(cases))
        cmd=["lake","env","lean","-M","8192","-DwarningAsError=true","--run",
             Path(__file__).with_name("WeightedStageCheck.lean").resolve(),p]
        subprocess.run(cmd,cwd=args.lean_root.resolve(strict=True),check=True,timeout=180)
        cells=sum(sum(map(len,c["stages"])) for c in cases)
        print(f"{cells} cell/depth observations; both a colliding and a seven-bucket index")
        # A stale cache would be accepted if only scalar equality were tested.
        bad=cases[1]["stages"][2][1];bad["parts"]=parts(4);bad["marked"]=False
        p.write_text(json.dumps([cases[1]]))
        res=subprocess.run(cmd,cwd=args.lean_root.resolve(strict=True),capture_output=True,timeout=120)
        if not res.returncode or b"disagreement at stage 2, atom 1" not in res.stderr+res.stdout:
            raise ValueError("the identity-erasing mutant did not fail at the targeted cell")
        print("identity-erasing replacement mutant rejected")

if __name__=="__main__":
    main()
