#!/usr/bin/env python3
"""Generate small bag-isomorphism and persistent-branch cases with independent oracles."""
import argparse
import json
import random

from check_open_bags_host import canonical, names
from check_open_ports_host import is_var


def show(t):
    return "("+" ".join(map(show,t))+")" if isinstance(t,tuple) else t


def rename(t, fn):
    if isinstance(t,tuple):
        return tuple(rename(x,fn) for x in t)
    return fn.get(t,t)


def solution(eqs):
    # Standard finite-tree elimination. Apply the whole substitution before
    # comparing the next equation; do not identify cycles with finite terms.
    subst={}
    def apply(t):
        if isinstance(t,tuple): return tuple(map(apply,t))
        return apply(subst[t]) if t in subst else t
    work=list(eqs)
    while work:
        a,b=(apply(x) for x in work.pop(0))
        if a==b: continue
        if is_var(b) and not is_var(a): a,b=b,a
        if is_var(a):
            if a in names(b): return None
            subst[a]=b
        elif isinstance(a,tuple) and isinstance(b,tuple) and len(a)==len(b) and a[0]==b[0]:
            work.extend(zip(a[1:],b[1:]))
        else:
            return None
    return apply


def generate(count, forks, seed):
    rand=random.Random(seed)
    pool=["$x","$y","$z","$k"]
    const=["a","b","17",'"$x"']
    def term(depth, leaves):
        if depth==0 or rand.randrange(3)==0: return rand.choice(leaves+const)
        return (rand.choice(["f","p","mark"]),*(term(depth-1,leaves) for _ in range(rand.randrange(1,3))))
    cs=[]
    for i in range(count):
        left=[term(2,pool) for _ in range(rand.randrange(5))]
        frame=[term(1,pool) for _ in range(rand.randrange(3))]
        dest=rand.sample(pool,len(pool))
        fixed=rand.sample(pool,rand.randrange(3))
        if i%3==0:
            rest=[v for v in pool if v not in fixed]
            fn=dict(zip(rest,rand.sample(rest,len(rest))))
        else: fn=dict(zip(pool,dest))
        right=[rename(t,fn) for t in left];rand.shuffle(right)
        caller=[rename(t,fn) for t in frame]
        if i%5==1: right.append(term(1,pool))
        if i%5==2 and right: right[rand.randrange(len(right))]=term(2,pool)
        if i%5==3 and caller: caller.reverse()
        if i%7==1 and left: left.append(left[0]);right.append(rename(left[0],fn))
        same=canonical(left,frame,fixed)==canonical(right,caller,fixed)
        cs.append(dict(name=f"bag-{seed}-{i}",fixed=fixed,left=list(map(show,left)),right=list(map(show,right)),
                       leftFrame=list(map(show,frame)),rightFrame=list(map(show,caller)),
                       same=same,sameRoots=canonical(left,rigid=fixed)==canonical(right,rigid=fixed),labellings=None))
    bs=[]
    for i in range(forks):
        data=[term(2,pool+["$fixed"]) for _ in range(rand.randrange(5))]
        if data and i%3==0: data.append(data[0])
        ports=[term(1,pool+["$fixed"]) for _ in range(rand.randrange(4))]
        base=[]
        if i%3==1: base=[("$x","$y")]
        elif i%3==2: base=[("$x",("f","$z"))]
        def edits():
            return [(rand.choice(pool),term(1,pool)) for _ in range(1+rand.randrange(3))]
        a,b=edits(),edits()
        if i%5==0: a=[("$y","$z"),("$z",("loop","$y"))]
        if i%5==1: a=[("$y","a"),("$y","b")]
        if i%5==2: b=[("$y",("nest","$k")),("$k","b")]
        def pack(fn):
            return dict(roots=[show(fn(t)) for t in data],caller=[show(fn(t)) for t in ports])
        def result(es):
            fn=solution(base+es)
            return pack(fn) if fn else None
        fmt=lambda es:[[show(l),show(r)] for l,r in es]
        bs.append(dict(name=f"fork-{seed}-{i}",fixed=["$fixed"],source=pack(lambda t:t),entry=fmt(base),
                       left=fmt(a),right=fmt(b),initial=result([]),resultL=result(a),resultR=result(b)))
    return dict(version=1,comparisons=cs,branches=bs,runs=[])


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cases",type=int,default=128);p.add_argument("--forks",type=int,default=64)
    p.add_argument("--seed",type=int,default=19);a=p.parse_args()
    if min(a.cases,a.forks)<1:p.error("expected a positive case and fork count")
    print(json.dumps(generate(a.cases,a.forks,a.seed)))
