#!/usr/bin/env python3
"""Check exact open-bag identity, private branch readback, and the hosted admission boundary."""
import argparse
from collections import Counter
import hashlib
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from check_open_ports_host import read_expr, is_var
from check_prefix_host import trace_file, check_trace


def names(t):
    if isinstance(t, tuple):
        return set().union(*(names(x) for x in t))
    return {t} if is_var(t) else set()


def canonical(roots, frame=(), rigid=()):
    """Independent exhaustive name labelling, not a permutation of the atom occurrences."""
    fixed = set(rigid)
    vs = sorted(set().union(*(names(t) for t in (*roots,*frame))) - fixed)
    def code(t, ids):
        if isinstance(t, tuple):
            return 0, tuple(code(x, ids) for x in t)
        if t in fixed:
            return 1, t
        if is_var(t):
            return 2, ids[t]
        return 3, t
    def spelling(order):
        ids = dict(zip(order,range(len(vs))))
        return tuple(sorted(code(t,ids) for t in roots)),tuple(code(t,ids) for t in frame)
    return min(map(spelling,permutations(vs)))


def group(terms):
    return "(" + " ".join(terms) + ")"


def package(w):
    return "refused" if w is None else group([group(w["roots"]),group(w["caller"])])


def checks(data):
    for c in data["comparisons"]:
        left,right,lc,rc=([read_expr(x) for x in c[k]] for k in ("left","right","leftFrame","rightFrame"))
        raw=canonical(left,rigid=c["fixed"])==canonical(right,rigid=c["fixed"])
        framed=canonical(left,lc,c["fixed"])==canonical(right,rc,c["fixed"])
        if (raw,framed)!=(c["sameRoots"],c["same"]):
            raise ValueError(f"{c['name']}: exhaustive name oracle got {raw,framed}")
        for a,b,want in (([],[],raw),(c["leftFrame"],c["rightFrame"],framed)):
            yield c["name"],group(["compare",*map(group,[c["fixed"],c["left"],c["right"],a,b])]),"same" if want else "different"
    for b in data["branches"]:
        eq=lambda field: group([group(p) for p in b[field]])
        yield b["name"],group(["branch",group(b["fixed"]),group(b["source"]["roots"]),eq("entry"),eq("left"),eq("right"),
                              group(b["source"]["caller"]),*(package(b[k]) for k in ("initial","resultL","resultR"))]),"branches match"


SPACE_BUILD = """
.PHONY: open-bag-space
open-bag-space:
	$(CC) $(CPPFLAGS) $(CFLAGS) -o "$(WORK)/bag-client" "$(INPUT)/check_open_bag_space.c" $(STABLE_OCCURRENCE_TRANSPORT_TEST_LINK_OBJ) $(LDFLAGS)
"""
PROVIDER_BUILD = """
.PHONY: open-bag-provider
open-bag-provider:
	@test "$(words $(filter native/tcalc/tcalc_core.%,$(CONFIG_BIN_OBJ)))" = 1
	@test "$(words $(filter native/tcalc/tcalc_core.%,$(STABLE_OCCURRENCE_TRANSPORT_TEST_LINK_OBJ)))" = 1
	$(CC) $(CPPFLAGS) $(CFLAGS) -Inative/tcalc -o "$(WORK)/payload" "$(INPUT)/check_open_commit_payload.c" $(filter native/tcalc/tcalc_core.%,$(CONFIG_BIN_OBJ)) $(LDFLAGS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -Inative/tcalc -c -o "$(WORK)/test-scope.o" "$(WORK)/test-scope.c"
	$(CC) $(CPPFLAGS) $(CFLAGS) -Inative/tcalc -DOPEN_BAG_SCOPED_PROBE -o "$(WORK)/scoped" "$(INPUT)/check_open_commit_payload.c" "$(INPUT)/check_commit_resident.c" "$(WORK)/test-scope.o" $(filter-out native/tcalc/tcalc_core.%,$(STABLE_OCCURRENCE_TRANSPORT_TEST_LINK_OBJ)) $(LDFLAGS)
"""
SCOPE = """/* Test-only access to the active final solver, not a public ABI. */
#include "open-scope-export.c"
void *open_bag_test_decision(TcDecideScope *s) { return s->x; }
TcTerm open_bag_test_image(void *p,TcTerm term) {
    Explorer *x=p; return close_term(x->terms,&x->solver,term,0);
}
"""


def build(source, target, makefile, work):
    subprocess.run(["make","--no-print-directory","-s","-f","Makefile","-f","-",target,
                    f"WORK={work}",f"INPUT={Path(__file__).resolve().parent}"],
                   cwd=source.resolve(strict=True), input=makefile,text=True,check=True)


def check_spaces(binary, data, timeout):
    trials=list(checks(data))
    result=subprocess.run([binary],input="".join(p+"\n" for _,p,_ in trials),capture_output=True,text=True,timeout=timeout)
    got=result.stdout.splitlines()
    for (name,_,want),actual in zip(trials,got):
        if actual!=want:
            raise ValueError(f"space {name}: expected {want!r}, got {actual!r}")
    if result.returncode or result.stderr or len(got)!=len(trials):
        near=trials[len(got)][0] if len(got)<len(trials) else "end"
        raise ValueError(f"space client near {near}: exit {result.returncode}, stderr {result.stderr[-250:]}")
    print(f"CeTTa spaces: {len(trials)} readback/identity observations matched")


def explorers(binary, data, root, trace, timeout):
    counts=Counter()
    for ix,c in enumerate(data["runs"]):
        source=root/f"run-{ix}.tcalc"
        source.write_text("\n".join(c["source"])+"\n")
        expected={canonical(tuple(map(read_expr,atoms))) for atoms in c["outcomes"]}
        if len(expected)!=len(c["outcomes"]) or not expected:
            raise ValueError(f"{c['name']}: outcomes must denote distinct terminal classes")
        for budget in c["budgets"]:
            for native in (False,True):
                route="hosted" if native else "private"
                cli=[str(binary),"--lang","tcalc",*(["--space-engine","native"] if native else []),
                     "--profile",f"step=one;store=multiset;budget={budget}",str(source)]
                p=subprocess.run(cli,capture_output=True,timeout=timeout)
                refused=(native and p.returncode==2 and not p.stdout and p.stderr in
                    (b"error: tcalc on a CeTTa space: an initial atom has unknowns, which this store does not hold yet\n",
                     b"error: tcalc on a CeTTa space: a firing made an atom with unknowns, which this store does not hold yet\n"))
                if trace:
                    # An unsupported make is detected *inside* the hosted explorer.
                    before=refused and b"an initial atom" in p.stderr
                    check_trace(trace,cli,native,before,timeout)
                if refused:
                    counts[route,"refusal"]+=1
                    continue
                lines=p.stdout.decode().splitlines()
                hdr=(f"(interpretation (version tcalc@0.1) (step one) (ask after-tells) (store multiset)"
                     f" (matches symmetric) (solver mgu-first-order) (observe outcomes) (budget {budget}) (backend c))")
                if p.stderr or p.returncode or len(lines)<2 or lines[0]!=hdr:
                    raise ValueError(f"{c['name']}/{route}: bad run {p.returncode} {p.stderr!r}")
                stat=re.fullmatch(r"\(explored \(states (\d+)\) \(work (\d+)\) \(finished (true|false)\) \(cycle false\)\)",lines[-1])
                if not stat: raise ValueError(lines[-1])
                states,work=map(int,stat.groups()[:2]);finished=stat[3]=="true"
                keys=[]
                for line in lines[1:-1]:
                    out=read_expr(line)
                    if not isinstance(out,tuple) or not out or out[0]!="outcome": raise ValueError(line)
                    keys.append(canonical(out[1:]))
                if not set(keys)<=expected or finished and set(keys)!=expected or (
                        finished != (work==states) or work!=min(budget,states) or len(keys)!=work-1):
                    raise ValueError(f"{c['name']}/{route}/{budget}: wrong terminal classes or work: {lines}")
                exact_states=1+len(expected)
                exact=(states==exact_states and work==min(budget,exact_states) and
                       finished==(work==exact_states) and len(keys)==len(set(keys)))
                counts[route,"exact" if exact else "duplicate-representation"]+=1
                if not exact:
                    print(f"{c['name']}/{route} fuel={budget}: states={states} work={work} finished={finished} "
                          f"printed={len(keys)} classes_so_far={len(set(keys))} exact_states={exact_states}")
    print("explorer observations:",dict(sorted(counts.items())))
    return any(k[1]!="exact" for k in counts)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    source=p.add_mutually_exclusive_group(required=True)
    source.add_argument("--space-source",type=Path,help="configured CeTTa tree with native store test objects")
    source.add_argument("--space-probe",type=Path,help="existing CeTTa space client")
    p.add_argument("--provider-source",type=Path,help="also compile real public commit and private scoped experiments")
    p.add_argument("--binary",type=Path,help="also run tcalc explorer fixtures")
    p.add_argument("--fixture",type=Path,default=Path(__file__).with_name("open-bags.json"))
    p.add_argument("--trace",action="store_true",help="verify the explorer entered under a debugger")
    p.add_argument("--inventory",action="store_true",help="record explicit refusals and duplicate keys separately")
    p.add_argument("--timeout",type=float)
    a=p.parse_args()
    data=json.loads(a.fixture.read_text())
    if data["version"]!=1 or not data["comparisons"] or not data["branches"]: raise ValueError("empty or unsupported suite")
    with tempfile.TemporaryDirectory(prefix="open-bag-check-") as directory:
        work=Path(directory)
        if a.space_source: build(a.space_source,"open-bag-space",SPACE_BUILD,work)
        probe=a.space_probe.resolve(strict=True) if a.space_probe else work/"bag-client"
        check_spaces(probe,data,a.timeout)
        if a.provider_source:
            # One white-box hook before the explorer's first backtracking
            # mark. The public-ABI control above links the unmodified object.
            source=a.provider_source/"native/tcalc"
            files=sorted(p for p in source.iterdir() if p.suffix in (".h",".c"))
            pin_inputs=lambda: [(p.name,hashlib.sha256(p.read_bytes()).digest()) for p in files]
            before=pin_inputs()
            core=(source/"tcalc_core.c").read_text()
            hook="return firings_selection(x, r, selected, 0, count);"
            if core.count(hook)!=1: raise ValueError("ambiguous or missing resident reservation boundary")
            reserved=("extern bool open_bag_probe_reserve(void *,TcDecideScope *);\n"
                      "    if (!open_bag_probe_reserve(x->store.store,&(TcDecideScope){x})) return TC_DECIDED_NO_MEMORY;\n    ")
            (work/"open-scope-core.c").write_text(core.replace(hook,reserved+hook))
            unity=(source/"tcalc_core.export.c").read_text()
            if unity.count('#include "tcalc_core.c"')!=1: raise ValueError("unexpected provider translation unit")
            (work/"open-scope-export.c").write_text(unity.replace('#include "tcalc_core.c"','#include "open-scope-core.c"'))
            (work/"test-scope.c").write_text(SCOPE)
            build(a.provider_source,"open-bag-provider",PROVIDER_BUILD,work)
            for name in ("payload","scoped"):
                subprocess.run([work/name],check=True,timeout=a.timeout)
            if pin_inputs()!=before: raise ValueError("tcalc sources changed during provider qualification")
        if a.binary:
            binary=a.binary.resolve(strict=True)
            digest=lambda: hashlib.sha256(binary.read_bytes()).hexdigest()
            pin=digest()
            gap=explorers(binary,data,work,trace_file(work) if a.trace else None,a.timeout)
            if digest()!=pin: raise ValueError("binary changed during check")
            print("binary sha256:",pin)
            return int(gap and not a.inventory)
    return 0


if __name__=="__main__":
    try: sys.exit(main())
    except (OSError,ValueError,KeyError,subprocess.SubprocessError) as err: sys.exit(f"open-bag check failed: {err}")
