"""HE original-event differential for ordinary local equations with print bodies.

Compare (physical declaration, unevaluated print body) as a bag at each
query. Check the effect stream against a control without instrumentation.
Do not infer a physical declaration from its printed body.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile


def require(test, why):
    if not test:
        raise ValueError(why)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider",type=Path,required=True)
    parser.add_argument("--control",type=Path,required=True)
    parser.add_argument("--observer",type=Path,required=True)
    parser.add_argument("--work-dir",type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        for profile in ["default","extended"]:
            flags=[] if profile=="default" else ["--profile","extended"]
            def run(binary,fixture=here/"he-application-origin.metta"):
                return subprocess.run([binary.resolve(),"--lang","he",*flags,fixture],
                                      cwd=args.provider,capture_output=True,text=True,timeout=30,check=True)
            plain, probe = run(args.control), run(args.observer)
            require(not plain.stderr and plain.stdout==probe.stdout,"observer altered public answers or effects")
            raw = [line for line in plain.stdout.splitlines() if line.startswith(("[(raw-entry ","[(raw-edited ","[(raw-open "))]
            require(len(raw)==3,"missing public inventories")
            requests, events, tokens = [], [], []
            for line in probe.stderr.splitlines():
                entry=re.fullmatch(r"\[he-entry\] (\d+) (\d+) (.*)",line)
                if entry:
                    tokens.append((entry[1],int(entry[2])))
                    requests.append(dict(declarations=[],query=entry[3]))
                    events.append([])
                    continue
                decl=re.fullmatch(r"\[he-declaration\] (\d+) (.*)",line)
                if decl:
                    require(requests and not events[-1],"late entry observation")
                    requests[-1]["declarations"].append((int(decl[1]),decl[2]))
                    continue
                event=re.fullmatch(r"\[he-original\] (\d+) (\d+) (\d+) \(println! ([^() ]+)\)(?: caller=([^ ]+))?",line)
                require(event and tokens[-1]==(event[1],int(event[2])),("emission without matching entry",line))
                events[-1].append((int(event[3]),event[4],event[5]))
            require(len(requests)==4 and re.fullmatch(r"\(port-he-origin open-case \$[^ ]+\)",requests[3]["query"]) and
                    [q["query"] for q in requests[:3]]==["(port-he-origin a)","(port-he-origin b)","(port-he-origin miss)"],
                    ("coverage",requests))
            require(tokens[0]==tokens[1] and len({i for i,_ in tokens})==1 and tokens[3][1]>tokens[2][1]>tokens[1][1],"lost edit")
            for n,q in enumerate(requests):
                defs = [schema for _,schema in q["declarations"]]
                data = raw[[0,0,1,2][n]].replace(" (ordinary-gap one)","")
                require(len(defs)==[4,4,4,7][n] and "("+ " ".join(defs) +")" in data,"raw guest catalogue disagrees with host scan")
            # Name a declaration and which equal copy, not its absolute rank:
            # deleting an unrelated declaration may reorder the backing store.
            # HEEquationEmission.capture_exact gives the source interpretation.
            fixture_answers=json.loads((here/"he-application-origin.expected.json").read_text())
            words_=fixture_answers["queries"]
            require(len(words_)==len(requests),"incomplete fixture")
            wants=[]
            for q,word in zip(requests,words_):
                slots={}
                for rank,schema in q["declarations"]:
                    slots.setdefault(schema,[]).append(rank)
                wants.append([(slots[fixture_answers["declarations"][kind]][copy],effect,caller)
                              for kind,copy,effect,caller in word])
            require([Counter(xs) for xs in wants]==[Counter(xs) for xs in events],(wants,events))
            effects = [line for line in plain.stdout.splitlines() if not line.startswith("[")]
            require(Counter(effects)==Counter(s for group in wants for _,s,_ in group),"lost or repeated actual body effect")
            words = [l for l in plain.stdout.splitlines() if l.startswith(("[(word-one ","[(word-two ","[(edited ","[(open-answers "))]
            require(words==["[(word-one (() () ()))]","[(word-two (()))]","[(edited (() ()))]","[(open-answers (() () ()))]"],words)
            equal = [e for e in events[0] if e[1]=="equal-result"]
            require(len(equal)==2 and equal[0][0]!=equal[1][0],"equal copies lost")
            bad = [equal[0] if e==equal[1] else e for e in events[0]]
            require(Counter(bad)!=Counter(wants[0]) and Counter(v for _,v,_ in bad)==Counter(v for _,v,_ in wants[0]),
                    "an observer of values alone should miss this defect")
            require(Counter(v for _,_,v in wants[3])==Counter(["left","left","right"]),"caller bindings conflated")
            source=(here/"he-application-origin.metta").read_text().splitlines()
            for n,label in enumerate(["word-one","word-two","edited","open-answers"],1):
                stop=next(i for i,l in enumerate(source) if l.startswith("!("+label+" "))
                prefix=Path(work)/"prefix.metta"
                prefix.write_text("\n".join(source[:stop+1])+"\n")
                c,p=run(args.control,prefix),run(args.observer,prefix)
                require(not c.stderr and c.stdout==p.stdout,("prefix effect mismatch",label))
                require(Counter(l for l in p.stdout.splitlines() if not l.startswith("["))==
                        Counter(s for group in wants[:n] for _,s,_ in group),("effect at wrong prefix",label))
                # Tokens are process-local. Check which original entry an event
                # belongs to before comparing physical ranks across these runs.
                def entered(stream):
                    owner=None
                    result=[]
                    group=-1
                    for line in stream.splitlines():
                        fields=line.split(maxsplit=3)
                        if fields and fields[0]=="[he-entry]":
                            group+=1
                            owner=tuple(fields[1:3])
                        elif fields and fields[0]=="[he-original]":
                            require(tuple(fields[1:3])==owner,("wrong entry",line))
                            result.append((group,fields[3]))
                    return result
                observed_prefix=entered(p.stderr)
                full_prefix=[a for a in entered(probe.stderr) if a[0]<n]
                require(len(observed_prefix)==sum(map(len,wants[:n])) and observed_prefix==full_prefix,
                        ("missing, stale or deferred original event",label))
            print(f"{profile}: four HE entry snapshots and prefixes; nine original occurrences and body effects, three open caller bindings.")


if __name__=="__main__":
    main()

