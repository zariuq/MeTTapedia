"""Check live guards against independent models and original reference firings.

Edits select one assertion occurrence, most recent first. The tcalc
reference has no history deletion request: issue a fresh script from the
surviving assertions. A refuted history is not installed into the guest.
"""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def readings(batches, query):
    # Finite separating interpretations of this specimen only. Symbolic
    # bodies range over the coordinate z and distinct constants/constructors.
    def truth(name, x, y, z, f, g):
        return {"xr": x=="r", "xb": x=="b", "yr": y=="r", "yb": y=="b",
                "xy": x==y, "xz": x==z, "zy": z==y, "xx": True, "rb": False,
                "compound": (x,y)==("r","b"), "outerApart": f==("p","z","r"),
                "innerApart": False, "binderLink": f==("p",g,"r"), "project": g=="z"}[name]
    out = set()
    for x,y,z in itertools.product("rbg", repeat=3):
        for g in ("r","b","z"):
            for f in ("r","b","z",("p","z","r"),("p","r","r"),("p","b","r")):
                args = (x,y,z,f,g)
                if all(all(truth(e,*args) for e in h["eq"]) and not any(truth(e,*args) for e in h["apart"])
                       for h in batches):
                    out.add(truth(query,*args))
    return out


def check_model(batches, test):
    mask = readings(batches,test["q"])
    exact = {"equal":{True}, "different":{False}, "open":{False,True}, "inconsistent":set()}
    if test["status"] == "not-forced":
        require(False in mask,(batches,test))
    elif test["status"] != "unfinished":
        require(mask == exact[test["status"]],(batches,test,mask))


PAIRS = {
    "xr":("?0","a"), "xb":("?0","b"), "yr":("?1","a"), "yb":("?1","b"),
    "xy":("?0","?1"), "xz":("?0","?2"), "zy":("?2","?1"), "xx":("?0","?0"), "rb":("a","b"),
    "compound":("(pair ?0 ?1)","(pair a b)"),
    "outerApart":("(lam (lam (@apply ?3 ^1)))","(lam (lam (pair ^1 a)))"),
    "innerApart":("(lam (lam (@apply ?3 ^1)))","(lam (lam (pair ^0 a)))"),
    "binderLink":("(lam (@apply ?3 ^0))","(lam (pair (@apply ?4 ^0) a))"),
    "project":("(lam (@apply ?4 ^0))","(lam ^0)"),
}


def op(verb,name):
    x,y=PAIRS[name]
    return f"{verb} {x} | {y}"


class History:
    def __init__(self):
        self.steps=[]
        self.native_declines=set()
        self.fire(["MAKE 0 0 0 (slot $0)", "MAKE 0 0 0 (pool $0 $1 $2 $3 $4)"], locals_=5)

    def fire(self,commands,verdict="ADMITTED",locals_=0,cut="after"):
        self.steps.append((f"FIRE locals={locals_} fresh=0 cut={cut} budget=-1\n" +
                           "\n".join(commands)+"\nEND\n", verdict))

    def add(self,b,accepted=True):
        self.fire([*(op("TELL",x) for x in b["eq"]),*(op("APART",x) for x in b["apart"])],
                  "ADMITTED" if accepted else
                  ("REFUSED reason=SHAPES" if "xx" in b["apart"] else "REFUSED reason=UNSOLVABLE"))


def original(batches, tests):
    h = History()
    prefix = []
    for b in batches:
        prefix.append(b)
        consistent = bool(readings(prefix,"xx"))
        h.add(b,consistent)
        if not consistent:
            require(all(t["status"]=="inconsistent" for t in tests),prefix)
            return h
    for test in tests:
        values = readings(prefix,test["q"])
        for verb,good in (("EQ",values=={True}),("DIFF",values=={False})):
            if verb=="DIFF" and "nativeDiff" in test:
                # The semantic expectation remains ADMITTED. Theory §15e uses
                # first-order refutation; these two probes need a pattern-aware check.
                require(good and test["nativeDiff"]=="NO_VERDICT", ("invalid native boundary",test))
                h.native_declines.add(len(h.steps))
            h.fire([op(verb,test["q"])], "ADMITTED" if good else "REFUSED reason=GUARD:0")
    return h


def histories(data):
    all_=[]
    for case in data["histories"]:
        for probe in case["tests"]:
            check_model(case["batches"],probe)
        all_.append(original(case["batches"],case["tests"]))
    for case in data["edits"]:
        bs=case["batches"].copy()
        i=case["index"]
        if i<len(bs):
            require(case["calls"]==i+int(case["replacement"] is not None),case)
            pos=len(bs)-1-i
            bs[pos:pos+1]=[] if case["replacement"] is None else [case["replacement"]]
        else:
            require(case["calls"] is None,case)
        check_model(bs,case["test"])
        all_.append(original(bs,[case["test"]]))
    for case in data["attempts"]:
        h=original(case["batches"],[])
        matching=case["matching"]
        require(matching["eq"] in ([],["xr"]) and not matching["apart"],case)
        # Native fuel and the contextual solver's residual budget are different.
        # Compare the native verdict with the semantic model at the same cut.
        pre=case["batches"]+[matching]
        full=pre+[case["tells"]]
        cut=case["timing"]
        ask=pre if cut=="before" else full
        feasible=bool(readings(full,"xx"))
        forced=readings(ask,"xr")==({True} if case["mode"]=="equal" else {False})
        if case["right"]!=2:
            verdict="REFUSED reason=FITS"
        elif not readings(pre,"xx") or (cut=="after" and not feasible):
            verdict="REFUSED reason=UNSOLVABLE"
        elif not forced:
            verdict="REFUSED reason=GUARD:0"
        elif not feasible:
            verdict="REFUSED reason=UNSOLVABLE"
        else:
            verdict="ADMITTED"
        if case["status"]!="unresolved":
            require(verdict=={"allow":"ADMITTED","conflict":"REFUSED reason=UNSOLVABLE",
                              "guard":"REFUSED reason=GUARD:0","missing-part":"REFUSED reason=FITS"}[case["status"]],case)
        commands=(["READ 99 (slot a)"] if case["right"]!=2 else []) + (["READ 1 (slot a)"] if matching["eq"] else [])
        tells=case["tells"]
        commands += [*(op("TELL",x) for x in tells["eq"]),*(op("APART",x) for x in tells["apart"])]
        commands += [op("EQ" if case["mode"]=="equal" else "DIFF","xr"),"MAKE 0 0 0 (published)"]
        h.fire(commands,verdict,cut=cut)
        h.fire(["READ 3 (published)"],"ADMITTED" if verdict=="ADMITTED" else "REFUSED reason=FITS")
        if verdict!="ADMITTED":
            # A fresh compatible tell after refusal must still work when
            # the entry store allows it. This catches leaked bindings/watches.
            for x in ("xr","xb"):
                if True in readings(case["batches"],x):
                    h.fire([op("TELL",x),"MAKE 0 0 0 (retry)"])
                    h.fire(["READ 3 (retry)"])
                    break
        all_.append(h)
    for s in data["schedules"]:
        h=History()
        past=[]
        accepted=0
        actual=[]
        for i,event in enumerate(s["steps"]):
            full=past+[event["matching"],event["tells"]]
            cut=event["timing"]
            ask=past+[event["matching"]] if cut=="before" else full
            q="xr" if event["left"]==1 else "xx"
            require(event["right"]==2 and event["left"] in (1,2),event)
            consistent=bool(readings(full,"xx"))
            ready=readings(ask,q)==({True} if event["mode"]=="equal" else {False})
            if (cut=="after" and not consistent) or (ready and not consistent):
                result,diagnostic="conflict","REFUSED reason=UNSOLVABLE"
            elif not ready:
                result,diagnostic="guard","REFUSED reason=GUARD:0"
            else:
                result,diagnostic="allow","ADMITTED"
            actual.append(result)
            require(event["matching"]["eq"]==event["matching"]["apart"]==[],"unsupported selected match")
            eq="EQ" if event["mode"]=="equal" else "DIFF"
            guard=op(eq,q) if q=="xr" else f"{eq} a | a"
            h.fire([guard,*(op("TELL",x) for x in event["tells"]["eq"]),
                    *(op("APART",x) for x in event["tells"]["apart"]),f"MAKE 0 0 0 (product {i})"],diagnostic,cut=cut)
            if result=="allow":
                accepted+=1
                past=full
                h.fire([f"READ {2+accepted} (product {i})"])
            else:
                h.fire([f"READ {3+accepted} (product {i})"],"REFUSED reason=FITS")
        require(actual==s["outcomes"],(s["name"],actual))
        for q,want in (("xr",s["queryX"]),(s["other"],s["queryOther"])):
            vals=readings(past,q)
            require(vals==({"equal":{True},"different":{False},"open":{False,True}}[want]),s["name"])
            for verb,good in (("EQ",vals=={True}),("DIFF",vals=={False})):
                h.fire([op(verb,q)],"ADMITTED" if good else "REFUSED reason=GUARD:0")
        all_.append(h)
    # Native plain unknowns beneath binders are distinct from explicit
    # dependency spines. Replay both sides of the delayed-alias control.
    for index in (0,1):
        h=History()
        h.fire([f"APART (lam ?0) | (lam (f ^{index}))"])
        h.fire(["TELL ?0 | (f ?1)"])
        h.fire(["TELL ?1 | ^0"],"ADMITTED" if index==0 else "REFUSED reason=UNSOLVABLE")
        all_.append(h)
    return all_


def check_plan(plan):
    """Finite specimen oracle, independent of the typed prefix checker."""
    events=plan["events"]
    def attempt(base, index):
        event=events[index]
        pre=base+[event["matching"]]
        end=pre+[event["tells"]]
        cut=event["timing"]
        q="xx" if event["left"]==2 else "xr"
        want=True if event["mode"]=="equal" else False
        guard=readings(pre if cut=="before" else end,q)=={want}
        if not readings(pre,"xx") or (cut=="after" and not readings(end,"xx")):
            return base,"conflict"
        if not guard:
            return base,"guard"
        if not readings(end,"xx"):
            return base,"conflict"
        # This fixture's zero-budget tell adds a previously unconstrained
        # variable; its retained equation really is nonempty.
        if event["tells"]["fuel"]==0 and event["tells"]["eq"]:
            return base,"unresolved"
        return end,"allow"
    def prefix(word):
        base=[]
        for i,event in enumerate(word):
            base,out=attempt(base,event)
            if out!="allow":
                return base,out,i
        return base,None,len(word)
    word=list(plan["source"])
    _,stop,n=prefix(word)
    require((stop is None,stop,n)==(plan["sourceComplete"],plan["stop"],plan["prefixCount"]),plan)
    for index in plan["swaps"]:
        good=index+1<len(word)
        if good:
            a,b=word[index:index+2]
            k,fail,_=prefix(word[:index])
            left,l=attempt(k,a); _,r=attempt(k,b)
            good=(fail is None and l==r=="allow" and events[a]["event"]!=events[b]["event"] and
                  bool(readings(left+[events[b]["matching"],events[b]["tells"]],"xx")))
        if not good:
            require(plan["target"] is None,plan)
            return
        word[index],word[index+1]=word[index+1],word[index]
    require(word==plan["target"],plan)


def run_backends(path,hs):
    source="".join("RESET\n"+"".join(s for s,_ in h.steps) for h in hs)
    expected=["NO_VERDICT" if i in h.native_declines else value
              for h in hs for i,(_,value) in enumerate(h.steps)]
    def run(cmd,be,text):
        r=subprocess.run(cmd,input=text,text=True,capture_output=True,check=True,timeout=60,
                         env=dict(os.environ,TCALC_REF_BACKEND=be))
        return r.stdout.splitlines()
    for be,cmd in [("ocaml",[path/"build/tcalc_spec","--oracle"]),
                   *((be,[path/"build/tcalc_showcase","--oracle"]) for be in ("c","x86","checked"))]:
        out=run(cmd,be,source)
        verdicts=["ADMITTED" if s.startswith("ADMITTED ") else s for s in out]
        require(verdicts==expected,(be,len(out),len(expected),[(i,a,b) for i,(a,b) in enumerate(zip(verdicts,expected)) if a!=b][:12]))
        for h in hs:
            for i in h.native_declines:
                before="RESET\n"+"".join(s for s,_ in h.steps[:i])
                suffix="FIRE locals=0 fresh=0 cut=after budget=-1\nMAKE 0 0 0 sentinel\nEND\nRESOLVE ?0\n"
                skipped=run(cmd,be,before+suffix)[-2:]
                attempted=run(cmd,be,before+h.steps[i][0]+suffix)[-2:]
                require(attempted==skipped and skipped[0].startswith("ADMITTED ") and skipped[1].startswith("RESOLVED "),
                        (be,i,"a pattern-boundary decline changed the continuation",attempted,skipped))
        print(f"{be}: {len(out)} verdicts, including {sum(len(h.native_declines) for h in hs)} checked pattern-boundary declines")
    cmd=[path/"build/tcalc_showcase","--oracle"]
    admitted=declined=0
    for h in hs:
        steps=h.steps
        out=run(cmd,"vericore","RESET\n"+"".join(s for s,_ in steps))
        require(len(out)==len(steps),"truncated strict history")
        for idx,(res,(_,want)) in enumerate(zip(out,steps)):
            if res=="NO_VERDICT":
                prefix="RESET\n"+"".join(s for s,_ in steps[:idx])
                suffix="FIRE locals=0 fresh=0 cut=after budget=-1\nMAKE 0 0 0 sentinel\nEND\nRESOLVE ?0\n"
                skipped=run(cmd,"vericore",prefix+suffix)[-2:]
                attempted=run(cmd,"vericore",prefix+steps[idx][0]+suffix)[-2:]
                require(attempted==skipped and skipped[0].startswith("ADMITTED ") and skipped[1].startswith("RESOLVED "),
                        (idx,"changed state on strict decline",attempted,skipped))
                declined+=1
                break
            require(("ADMITTED" if res.startswith("ADMITTED ") else res)==want,("strict",idx,res,want))
            admitted+=1
    print(f"vericore: {admitted} decided prefix verdicts; {declined} genuine declines")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors",type=Path)
    parser.add_argument("--tcalc-reference",type=Path)
    args=parser.parse_args()
    data=json.loads(args.vectors.read_text())
    require(data["format"]=="live-scoped-knowledge-v1","unexpected format")
    cases=histories(data)
    for plan in data["plans"]:
        check_plan(plan)
    print(f'{len(cases)} independent histories; {len(data["plans"])} prefix certificates')
    if args.tcalc_reference:
        run_backends(args.tcalc_reference.resolve(strict=True),cases)


if __name__=="__main__":
    main()
