#!/usr/bin/env python3
"""Compare scoped transfer contents, without identifying guest schedulers.

The tcalc oracle uses whole-atom take/make with real higher-order patterns.
The CeTTa part port tests structural reads and persistent path replacement;
it receives an independently instantiated replacement and is not a binder
matcher. Neither port claims identical occurrence IDs, cost, or fuel.
"""
import argparse
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def require(ok, label):
    if not ok:
        raise ValueError(label)


def term(s):
    stream = iter(re.findall(r"\(|\)|[^\s()]+", s))
    def one(first):
        if first != "(":
            require(first not in (None, ")"), "invalid term")
            return first
        out = []
        for token in stream:
            if token == ")":
                return tuple(out)
            out.append(one(token))
        raise ValueError("unclosed term")
    answer = one(next(stream))
    require(next(stream, None) is None, "trailing term")
    return answer


def show(t):
    return "("+" ".join(map(show,t))+")" if isinstance(t,tuple) else t


def children(t):
    if not isinstance(t, tuple):
        return ()
    return t[1:] if t[0] in ("pair","lam") else ()


def find(t,path):
    depth = 0
    for i in path:
        fields = children(t)
        if not 0 <= i < len(fields):
            return None
        depth += t[0] == "lam"
        t = fields[i]
    return depth,t


def put(t,path,v):
    if not path:
        return v
    i,*tail=path
    args=list(children(t))
    require(0<=i<len(args),"invalid write")
    args[i]=put(args[i],tail,v)
    return (t[0],*args)


def transform(t, variable, crossed=0):
    if t[0]=="v":
        return variable(int(t[1]),crossed)
    require(t[0] in ("pair","lam"),"invalid fixture constructor")
    return (t[0],*(transform(x,variable,crossed+(t[0]=="lam")) for x in t[1:]))


def lift(t,amount):
    return transform(t,lambda i,k: ("v",str(i if i<k else i+amount)))


def specialize(value,formals,uses):
    if len(set(formals))!=len(formals) or len(formals)!=len(uses):
        return None
    def subst(i,k):
        if i<k:
            return ("v",str(i))
        if i-k not in formals:
            raise KeyError(i-k)
        return lift(uses[formals.index(i-k)],k)
    try:
        return transform(value,subst)
    except KeyError:
        return None


def run(suite,word,host=None):
    host=term(suite["root"]) if host is None else host
    path=suite["locations"]; history=[]
    for name in word:
        e=suite["events"][name]; p,q=path[e["from"]],path[e["to"]]
        old,write=find(host,p),find(host,q)
        if (old is None or write is None or old[0]!=e.get("captureDepth",suite["scopeDepth"]) or
                write[0]!=e.get("useDepth",suite["scopeDepth"])):
            return history,None
        if any(e.get(r)=="B.0-is-nearest" for r in ("writer","demand")) and find(host,path["B"]+[0])[1]!=("v","0"):
            return history,None
        v=specialize(old[1],e.get("capture",suite["defaultCapture"]),list(map(term,e["use"])))
        if v is None:
            return history,None
        updated=put(host,q,v); history.append((host,p,old[1],q,v,updated)); host=updated
    return history,host


def compatible(suite,host,i,j):
    p=suite["locations"]
    def fields(name):
        event=suite["events"][name]; reads=[p[event["from"]]]
        for role in ("demand","writer"):
            query=event.get(role)
            if query is None:
                continue
            require(query in ("B.0-is-nearest","observe-B.0","if-B.0-is-outer-observe-C.0"),"unknown read programme")
            reads.append(p["B"]+[0])
            if query=="if-B.0-is-outer-observe-C.0" and find(host,reads[-1])[1]!=("v","0"):
                reads.append(p["C"]+[0])
        return p[event["to"]],reads
    if any(run(suite,[name],host)[1] is None for name in (i,j)):
        return False
    def separate(a,b):
        k=min(len(a),len(b))
        return a[:k]!=b[:k]
    wa,ra=fields(i); wb,rb=fields(j)
    return all(separate(wa,a) for a in [wb,*rb]) and all(separate(wb,a) for a in ra)


def tref(t):
    if not isinstance(t,tuple):
        return t
    if t[0]=="v":
        return "^"+t[1]
    return "("+t[0]+" "+" ".join(map(tref,t[1:]))+")"


def oracle_script(suite,word,history):
    start=term(suite["root"])
    lines=["RESET","FIRE locals=0 fresh=0 cut=after budget=-1","MAKE 0 0 0 "+tref(start),"END"]
    expected=["ADMITTED"]
    paths=suite["locations"]; ports=suite["statePorts"]
    for j,name in enumerate(word):
        e=suite["events"][name]; src=e["from"]; dest=e["to"]
        formals=e.get("capture",suite["defaultCapture"])
        if src not in ports or dest not in ports or len(set(formals))!=len(formals) or "demand" in e or "writer" in e:
            return None
        lhs,rhs=start,start
        for n,port in enumerate(ports):
            spine=formals if port==src else range(find(start,paths[port])[0])
            original=("@apply","$"+str(n),*("^"+str(i) for i in spine))
            replacement=("@apply","$"+str(ports.index(src)),*(tref(term(x)) for x in e["use"])) if port==dest else original
            lhs=put(lhs,paths[port],original); rhs=put(rhs,paths[port],replacement)
        lines += [f"FIRE locals={len(ports)} fresh=0 cut=after budget=-1",f"TAKE {j+1} {tref(lhs)}","MAKE 0 0 0 "+tref(rhs),"END"]
        if j==len(history):
            # The capture cannot be lowered to the supplied parameters:
            # the original root must still be readable after refusal.
            previous=start if not history else history[-1][-1]
            lines += ["FIRE locals=0 fresh=0 cut=after budget=-1",f"READ {j+1} {tref(previous)}","END"]
            expected+=["REFUSED","ADMITTED"]; break
        updated=history[j][-1]
        lines+=["FIRE locals=0 fresh=0 cut=after budget=-1",f"READ {j+2} {tref(updated)}","END"]
        expected+=["ADMITTED","ADMITTED"]
    return lines,expected


def cetta_program(suite,cases):
    lines=["!(import! &self part)"]; count=0
    for _,history,_ in cases:
        for old,p,v,q,putval,new in history:
            path=lambda indices: "("+" ".join(str(i+1) for i in indices)+")"
            lines.append(f"!(let $root {show(old)} (let $next (part:replace $root {path(q)} {show(putval)}) "
                         f"(verified (== (part:at $root {path(p)}) {show(v)}) (== $next {show(new)}) (== $root {show(old)}))))")
            count+=1
    return "\n".join(lines)+"\n",count


def invoke(command,*,source=None,env=None):
    proc=subprocess.run(command,input=source,text=True,capture_output=True,timeout=45,env=env)
    require(proc.returncode==0 and not proc.stderr,(command,proc.returncode,proc.stderr))
    return proc.stdout.splitlines()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("vectors",type=Path); p.add_argument("--tcalc-reference",type=Path)
    p.add_argument("--cetta",type=Path); p.add_argument("--work-dir",type=Path)
    args=p.parse_args()
    suite=json.loads(args.vectors.read_text())
    require(suite["format"]=="scoped-transfer-exchange/1","format")
    cases=[]
    def test(name,word,target,source):
        history,out=run(source,word)
        require(out==(term(target) if target is not None else None),name)
        cases.append((source,word,history,out))
    for source in (suite,suite["nestedScopes"]):
        for row in source["runs"]:
            test(row["id"],row["word"],row["expectedRoot"],source)
            if row["initialSwap"] is not None:
                require(compatible(source,term(source["root"]),*row["word"])==row["initialSwap"],row["id"])
    family=suite["independentFamily"]
    for order in itertools.permutations(family["word"]):
        test(order,order,family["expectedRoot"],suite)
    snapshot=term(suite["root"]); cut=suite["prefixControl"]
    _,later=run(suite,cut["prefix"])
    require(compatible(suite,snapshot,*cut["pair"])==cut["initial"] and
            compatible(suite,later,*cut["pair"])==cut["afterPrefix"],"wrong dynamic predecessor")
    print(f"{len(cases)} complete or refused runs against scoped substitution")
    if args.tcalc_reference:
        t=args.tcalc_reference.resolve(strict=True); lines=[]; wanted=[]
        for source,word,history,_ in cases:
            trial=oracle_script(source,word,history)
            if trial is not None:
                cmds,replies=trial; lines+=cmds; wanted+=replies
        source="\n".join(lines)+"\n"
        for tag,command,env in [
                ("ocaml",[t/"build/tcalc_spec","--oracle"],None),
                *((be,[t/"build/tcalc_showcase","--oracle"],dict(os.environ,TCALC_REF_BACKEND=be))
                  for be in ("c","x86","checked","vericore"))]:
            output=invoke(command,source=source,env=env)
            actual=[l.split()[0] for l in output]
            require(actual==wanted,(tag,[(n,a,b) for n,(a,b) in enumerate(zip(actual,wanted)) if a!=b][:3],len(actual),len(wanted)))
            print(f"{tag}: {len(actual)} original firing and reached-root verdicts")
    if args.cetta:
        source,count=cetta_program(suite,[(w,h,out) for _,w,h,out in cases])
        with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
            f=Path(work)/"parts.metta"; f.write_text(source)
            for dialect in ("he","petta"):
                output=invoke([args.cetta.resolve(strict=True),"--lang",dialect,"--profile","extended",f])
                require(len(output)==count+1,(dialect,"length",len(output)))
                expected="[(verified True True True)]" if dialect=="he" else "(verified true true true)"
                require(all(s==expected for s in output[1:]),(dialect,output[:4]))
                print(f"{dialect}: {count} structural read, copy and old-root checks")


if __name__=="__main__":
    main()
