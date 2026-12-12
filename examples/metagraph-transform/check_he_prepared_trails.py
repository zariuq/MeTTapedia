"""Check original prepared histories with an independent finite source evaluator."""
import argparse
from dataclasses import dataclass, field
from itertools import product
from pathlib import Path
import re
import subprocess

from build_petta_application_observer import digest
from call_ancestry import BranchLinks
from check_equation_emission_vectors import offer, parse as term, require
from check_he_checked_visit import environment
from check_he_prepared_origin_observer import assess as assess_imports, fixtures as import_fixtures
from check_petta_open_origin_observer import must_reject


FIXTURE = Path(__file__).with_name("he-prepared-trails.metta")
TRANSFER = Path(__file__).with_name("he-prepared-native-transfer.metta")
EDIT = term("(= (trail-leaf $x) (seen (new $x)))")
ROOTS = [term(s) for s in ("(trail-root tag)", "(trail-join tag)", "(trail-start tag)")]


def source_words(expr, declarations, depth=16):
    """Eager symbolic values, independently opened declaration occurrences.

    This finite fixture has neither foreign calls nor casts. The reference
    walks source syntax, rather than a prepared cursor or an answer-only log.
    """
    require(depth > 0, "source fixture exceeded its interpretation bound")
    if not isinstance(expr,tuple) or not expr:
        return [(expr,())]
    alternatives = [source_words(x,declarations,depth-1) for x in expr[1:]]
    results = []
    for choices in product(*alternatives):
        q = (expr[0],*(v for v,_ in choices))
        visited = sum((h for _,h in choices),())
        matches = [(r,hit[0]) for r,eq in enumerate(declarations)
                   if (hit := offer(eq,q,r)) is not None]
        if not matches:
            results.append((q,visited))
        for rank,body in matches:
            results.extend((v,visited+(rank,)+h)
                           for v,h in source_words(body,declarations,depth-1))
    return results


@dataclass(frozen=True)
class Origin:
    owner: int
    revision: int
    rank: int
    prefix: int
    head: str

    def own(self):
        return self.rank-self.prefix

    def view(self):
        return self.owner,self.revision,self.prefix


@dataclass
class Call:
    selected: list = field(default_factory=list)
    loans: list = field(default_factory=list)
    end: tuple = ()
    pending: list = field(default_factory=list)
    resumed: list = field(default_factory=list)
    packets: list = field(default_factory=list)


def trace_parts(text):
    native, source = [], []
    for line in text.splitlines():
        if line.startswith("[pure-source]\t"):
            fields = line.split("\t")
            require(len(fields) == 4, ("malformed source comparison", line))
            source.append(tuple(fields[1:]))
        else:
            native.append(line)
    return "\n".join(native),source


def source_agrees(text, required):
    native, source = trace_parts(text)
    require(all(verdict == "agree" and int(count) > 0 for _,verdict,count in source) and
            set(required) <= {name for name,_,_ in source}, ("source projection not checked",source))
    return native,source


def direct_import_trace(text):
    native,comparisons = source_agrees(text, ("pure-origin",))
    roots, previous = {}, []
    for line in native.splitlines():
        prefix, tag, raw, *tail = line.split("\t")
        require(prefix == "[pure-trail]", line)
        if tag == "compile":
            require(tail[-1] == "pure-origin", line)
            previous.append(["[pure-origin]",tag,raw,*tail[:-1]])
        elif tag == "select":
            branch, parent, occurrence = tail
            require(parent == "0" and branch not in roots, line)
            roots[branch] = (raw,occurrence)
        elif tag == "loan":
            ordinal, branch, role, result = tail
            require(role == "value" and branch in roots and roots[branch][0] == raw, line)
            previous.append(["[pure-origin]","value",raw,roots[branch][1],ordinal,result])
        elif tag == "end":
            previous.append(["[pure-origin]",tag,raw,*tail])
        else:
            raise ValueError(("unknown original import event",line))
    require({count for _,_,count in comparisons} == {"2","3"},
            ("left edit did not change the checked source word",comparisons))
    return "\n".join("\t".join(row) for row in previous)


def parse_trace(text, declarations):
    origins, calls, selected = {}, {}, {}
    branches = BranchLinks()

    def trail(owner, branch):
        return tuple(selected[node] for node in branches.path(owner,branch))

    for line in text.splitlines():
        prefix, tag, raw, *tail = line.split("\t")
        require(prefix == "[pure-trail]", line)
        ticket = int(raw)
        require(ticket > 0, line)
        if tag == "compile":
            require(ticket not in origins and len(tail) == 5,line)
            origin = Origin(*map(int,tail[:4]),tail[4])
            require(origin.owner > 0 and origin.revision > 0 and
                    0 <= origin.own() < len(declarations) and
                    origin.head == declarations[origin.own()][1][0],
                    ("compile receipt is not a written occurrence",origin))
            origins[ticket] = origin
            continue
        if tag == "select":
            branch,parent,compiled = map(int,tail)
            c = calls.setdefault(ticket,Call())
            require(not c.end and compiled in origins,
                    ("unavailable original ancestry",line))
            branches.add(ticket,branch,parent)
            selected[branch] = origins[compiled]
            c.selected.append(origins[compiled])
            continue
        require(ticket in calls, ("no original call",line))
        c = calls[ticket]
        if tag == "loan":
            ordinal, branch = map(int,tail[:2])
            require(not c.end and ordinal == len(c.loans)+1 and
                    branch != 0 and tail[2] == "value", ("not a qualified value loan",line))
            c.loans.append((term(tail[3]),trail(ticket,branch)))
        elif tag in ("end","cut"):
            require(not c.end and int(tail[0]) == len(c.loans), line)
            if tag == "end":
                require(len(tail) == 2 and tail[1] in ("final-value","exhausted"),line)
                c.end = ("complete",tail[1],0)
            else:
                require(len(tail) == 3 and tail[1] in ("limit","stale","native"),line)
                c.end = ("handoff",tail[1],int(tail[2]))
        elif tag == "pending":
            index, head, ordinal, branch, candidate = tail
            branch, candidate = int(branch),int(candidate)
            require(c.end and c.end[0] == "handoff" and len(c.pending) == int(index) and
                    (candidate in origins or (candidate == 0 and c.end[1] in ("native","stale"))),
                    ("unqualified pending work",line))
            c.pending.append((head,int(ordinal),trail(ticket,branch),origins.get(candidate)))
        elif tag == "packet":
            require(c.end and c.end[0] == "handoff" and len(c.pending) == c.end[2] and
                    tail in (["ready","none"],["entered","suspended"]),
                    ("native inspection without a complete outgoing boundary",line))
            c.packets.append(tuple(tail))
        elif tag == "resume":
            require(c.end == ("handoff","native",len(c.pending)) and
                    tail in (["ready","none"],["entered","suspended"]),
                    ("resume without the original handoff",line))
            c.resumed.append((tuple(tail),c.pending))
            c.end = ()
            c.pending = []
        else:
            raise ValueError(("unknown prepared history event",line))
    result = list(calls.values())
    require(all(c.end and c.end[2] == len(c.pending) for c in result),
            "missing original cursor ending or frontier")
    return result


def ranks(trail):
    return tuple(o.own() for o in trail)


def word(c):
    return [(v,ranks(path)) for v,path in c.loans]


def view(c):
    views = {o.view() for o in c.selected}
    frontiers = c.pending + [record for _,pending in c.resumed for record in pending]
    views |= {n.view() for _,_,_,n in frontiers if n is not None} | {
        o.view() for _,_,b,_ in frontiers for o in b
    }
    require(len(views) == 1, ("confused source view",views))
    return next(iter(views))


def cut(c, expected, why, head, next_ordinal, path, next_rank):
    require(c.end == ("handoff",why,1) and word(c) == expected,
            ("a handoff is not a final answer",c))
    [(h,n,trail,source)] = c.pending
    require((h,n,ranks(trail),source.own()) == (head,next_ordinal,path,next_rank),
            ("wrong pending ancestors or alternative",c.pending))


def complete(c, expect):
    require(c.end[0] == "complete" and word(c) == expect,
            ("original call word disagrees with source",word(c),expect))


def transfer(c, mode, native_rank, owner, after_edit):
    complete(c,[(("seen","decoded"),(native_rank,))])
    require(len(c.resumed)==1, "the native handoff was not completed once")
    (kind,pending), = c.resumed
    require(kind == mode and c.packets == [mode,mode], ("wrong native packet",c))
    native_frontier(pending,native_rank)
    require(view(c)[0] == owner and view(c)[1] > after_edit, "wrong native caller authority")


def native_frontier(pending,native_rank):
    require([(h,o,ranks(path),next_) for h,o,path,next_ in pending] == [
        ("trail-native",1,(),None),
        ("__cetta_lib_json_parse_v1",0,(native_rank,),None),
    ], ("wrong call or suspension on a native continuation",pending))


def host_assess(text, written):
    updated = written+[EDIT]
    calls = parse_trace(text,updated+[term(TRANSFER.read_text().strip())])
    require(len(calls)==8, "incomplete host controls")
    first,joined,limited,edited,fresh,ready,entered,stale_native = calls
    a,b,w = [source_words(q,written) for q in ROOTS]
    require(len(a)==2 and len({v for v,_ in a})==1 and
            len({p[-1] for _,p in a})==1 and len({p for _,p in a})==2,
            "weak tail-history discriminator")
    require(len(b)==4 and len({v for v,_ in b})==1 and len({p for _,p in b})==4,
            "weak continuation discriminator")
    complete(first,a)
    complete(joined,b)
    cut(limited,[],"limit","trail-hop",0,(8,),9)
    cut(edited,w[:1],"stale","trail-leaf",1,(8,9),7)
    complete(fresh,source_words(ROOTS[2],updated))
    old = view(first)
    require(all(view(c) == old for c in calls[1:4]) and
            view(fresh)[0] == old[0] and view(fresh)[1] > old[1],
            ("fresh scope not distinguished from retained frontier",list(map(view,calls))))
    transfer(ready,("ready","none"),len(updated),old[0],view(fresh)[1])
    transfer(entered,("entered","suspended"),len(updated),old[0],view(fresh)[1])
    require(stale_native.end == ("handoff","stale",2) and
            stale_native.packets == [("entered","suspended")]*2 and
            not stale_native.resumed and not stale_native.loans,
            ("a stale packet was replayed, dropped or completed",stale_native))
    native_frontier(stale_native.pending,len(updated))
    require(view(ready) == view(entered) == view(stale_native), "transfer changed source authority")
    return calls


def mutations(trace, written):
    rows = [r.split("\t") for r in trace.splitlines()]
    def pick(tag, ticket, field=None):
        return next(i for i,row in enumerate(rows)
                    if row[1:3] == [tag,str(ticket)] and (field is None or row[3] == str(field)))

    def alter(i, j, new, detail):
        copied = [row.copy() for row in rows]
        copied[i][j] = new
        must_reject(lambda: host_assess("\n".join("\t".join(r) for r in copied),written),detail)

    alter(pick("loan",1,2),4,rows[pick("loan",1,1)][4],"equal leaf with a different retired caller")
    alter(pick("loan",2,4),4,rows[pick("loan",2,2)][4],"continuation resumed under its other left answer")
    alter(pick("pending",4),6,rows[pick("loan",4,1)][4],"last loan substituted for pending prefix")
    alter(pick("pending",3),7,rows[pick("pending",4)][7],"wrong next occurrence at a bound")
    i = pick("cut",3)
    copied = rows[:i]+[["[pure-trail]","end","3","0","exhausted"]]+rows[i+2:]
    must_reject(lambda: host_assess("\n".join("\t".join(row) for row in copied),written),
                "transition limit reported as exhausted")
    i = pick("resume",7)
    copied = [row.copy() for row in rows]
    copied[i][3:] = ["ready","none"]
    must_reject(lambda: host_assess("\n".join("\t".join(row) for row in copied),written),
                "entered suspended return relabelled as an unentered invocation")
    copied = rows[:i]+rows[i+1:]
    must_reject(lambda: host_assess("\n".join("\t".join(row) for row in copied),written),
                "result without the original completion of its native handoff")
    alter(pick("cut",8),4,"native","stale invocation still allowed to resume")
    copied = [row.copy() for row in rows]
    copied[pick("packet",8)][3:] = ["ready","none"]
    must_reject(lambda: host_assess("\n".join("\t".join(row) for row in copied),written),
                "its already-entered stale packet treated as a fresh call")
    alter(pick("select",2),4,rows[pick("select",1)][3],"parent borrowed from another invocation")
    alter(pick("select",1),4,rows[pick("select",1)][3],"self-link masquerading as earlier ancestry")


def render(x):
    return "("+" ".join(map(render,x))+")" if isinstance(x,tuple) else x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("provider",type=Path)
    parser.add_argument("frozen",type=Path)
    parser.add_argument("build",type=Path)
    parser.add_argument("--standard-producer",action="store_true",help="also run the separately linked stock producer suite")
    args = parser.parse_args()
    provider,frozen,build = (p.resolve(strict=True) for p in (args.provider,args.frozen,args.build))
    pins = dict((line.split("  ",1)[1],line.split("  ",1)[0])
                for line in (build/"inputs.sha256").read_text().splitlines())
    require(pins["frozen-manifest"] == digest(frozen/"inputs.sha256") and
            pins["guest-control"] == digest(frozen/"control") and
            all(pins[n] == digest(build/n) for n in ("observer","trail-control","trail-observed")),
            "unqualified native comparison")
    written = [term(line) for line in FIXTURE.read_text().splitlines() if line.startswith("(")]
    want = [source_words(q,written) for q in ROOTS[:2]]
    def run(binary,*fields,trace=None):
        env = environment()
        env.pop("CETTA_PRIVATE_PREPARED_TRAIL", None)
        if trace:
            env["CETTA_PRIVATE_PREPARED_TRAIL"] = trace
        return subprocess.run([binary,*fields],cwd=provider,env=env,
                              text=True,capture_output=True,timeout=60,check=True)
    for profile,flags in (("default",[]),("extended",["--profile","extended"])):
        plain = run(frozen/"control","--lang","he",*flags,FIXTURE)
        quiet = run(build/"observer","--lang","he",*flags,FIXTURE)
        native = run(build/"observer","--lang","he",*flags,FIXTURE,trace="trail-")
        expected = "".join("["+render(tuple(v for v,_ in w))+"]\n" for w in want)
        require(not (plain.stderr or quiet.stderr) and plain.stdout == quiet.stdout ==
                native.stdout == expected, profile)
        trace,_ = source_agrees(native.stderr, ("trail-root","trail-join","trail-leaf"))
        calls = parse_trace(trace,written)
        require(len(calls)==2, ("bypassed original prepared cursor",profile))
        for c,expected in zip(calls,want,strict=True):
            complete(c,expected)
        require(view(calls[0]) == view(calls[1]), "unexpected guest source edit")
        print(f"{profile}: two equal tail answers and four equal continuation answers have exact original histories")
        plain = run(frozen/"control","--lang","petta",*flags,FIXTURE)
        native = run(build/"observer","--lang","petta",*flags,FIXTURE,trace="trail-")
        require(not plain.stderr and plain.stdout == native.stdout ==
                "".join(render(tuple(v for v,_ in w))+"\n" for w in want), profile)
        require(not parse_trace(native.stderr,written),("PeTTa did not take the expected bypass",profile))

        spec,old,updated = import_fixtures(FIXTURE.with_name("he-prepared-origin-imports"))
        plain = run(frozen/"control","--lang","he",*flags,spec)
        native = run(build/"observer","--lang","he",*flags,spec,trace="pure-origin")
        require(not plain.stderr and plain.stdout == native.stdout,
                ("source checking changed the imported answers",profile))
        assess_imports(direct_import_trace(native.stderr),old,updated)
        print(f"{profile}: 7 original imported loans agree with two independent source words")

    plain = run(build/"trail-control",FIXTURE,TRANSFER)
    native = run(build/"trail-observed",FIXTURE,TRANSFER,trace="trail-")
    require(not plain.stderr and plain.stdout == native.stdout and plain.stdout.splitlines() == [
        "case branches","accepted 2 built 2",
        "case resumptions","accepted 4 built 6",
        "case limit","not-finished bounded accepted 0 built 0",
        "case stale","not-finished edited accepted 1 built 1",
        "case fresh","accepted 3 built 3",
        "case native-ready","native entries 0 completions 1 accepted 1 built 1",
        "case native-entered","native entries 1 completions 1 accepted 1 built 1",
        "case native-stale","native stale packet retained; replacement not entered",
    ],("changed ownership or constructor counts",plain.stdout,native.stdout))
    trace,_ = source_agrees(native.stderr, ("trail-root","trail-join","trail-leaf","trail-native"))
    host_assess(trace,written)
    mutations(trace,written)
    print("PeTTa authored answers agree in both profiles; no loan through this prepared cursor.")
    print("Owned returns, bounded/stale cuts and native transfers agree; a stale entered packet cannot resume.")
    print("Eleven wrong histories, frontiers or completion claims refused.")
    if "observer-fault" in pins:
        require(pins["observer-fault"] == digest(build/"observer-fault"), "unqualified fault link")
        plain = run(frozen/"control","--lang","he",FIXTURE)
        fault = run(build/"observer-fault","--lang","he",FIXTURE,trace="trail-")
        _,source = trace_parts(fault.stderr)
        require(fault.stdout == plain.stdout and
                {name for name,verdict,_ in source if verdict == "disagree"} == {"trail-leaf"}
                and all(verdict in ("agree","disagree") for _,verdict,_ in source),
                ("false occurrence did not disagree independently of answer",source))
        print("Online false-rank receipt disagrees without changing the guest answers.")
    if args.standard_producer:
        plain = run(build/"producer-control")
        native = run(build/"producer-observed",trace="trail-")
        metric = re.compile(r"^(owned (?:scalar|nested) frontier: [^\n]*/ )(\d+)( metadata bytes,)",re.M)
        sizes = [[int(m[2]) for m in metric.finditer(p.stdout)] for p in (plain,native)]
        require(not plain.stderr and not native.stderr and all(len(s)==2 for s in sizes)
                and plain.stdout == native.stdout,
                ("standard producer fixture, including metadata, differs", sizes))
        if "prepared-base.i" in pins:
            require(pins["prepared-base.i"] == pins["prepared-out.i"] and all(
                pins[n] == digest(build/n) for n in ("prepared-base.i", "prepared-out.i")),
                "the optional observer changed compiled-out preprocessed source")
        print(f"Standard producer assertions and scalar/nested metadata {sizes[0]} agree exactly.")


if __name__ == "__main__":
    main()
