#!/usr/bin/env python3
"""Run the same addressed HOL program on the native Lean machine and the live tc_fire issuer."""
import argparse
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
LEAN = PROJECT / "lean/mettapedia"
VIEWS = ("dag", "flat", "frames")


@contextmanager
def worker(exe):
    with subprocess.Popen([exe,"--live","--policy","open"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True, bufsize=1) as proc:
        try:
            if proc.stdout.readline() != "READY 1\n":
                raise ValueError("unexpected Transform worker version")

            def send(*words):
                proc.stdin.write(" ".join(map(str,words)) + "\n")
                proc.stdin.flush()
                line = proc.stdout.readline().rstrip("\n").split()
                if line == ["REFUSED"]:
                    return None
                if not line or line[0] != "OK":
                    raise ValueError(f"{words[0]} returned {line}")
                return line[1:]

            yield send
            if send("QUIT") != []:
                raise ValueError("worker did not close normally")
        finally:
            proc.stdin.close()
            if proc.poll() is None:
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def tag(node):
    if isinstance(node,str):
        return node, {}
    (item,) = node.items()
    return item


def name(n):
    if n["namespaceComponents"]:
        raise ValueError("the common primitive fixture uses unqualified HOL names")
    return n["component"]


class Syntax:
    """Map numeric term/type/named rows to resident C handles; keep named BETA spelling."""
    def __init__(self, send, g):
        self.send, self.g = send, g
        self.types, self.terms, self.named_nodes = {}, {}, {}
        reserved = {name(k["name"]) for row in g["terms"] for op,k in [tag(row["key"])] if op == "free"}
        self.fresh = "two_machine_bound_"
        while any(n.startswith(self.fresh) for n in reserved):
            self.fresh += "_"

    def one(self,*words):
        value = self.send(*words)
        if value is None or len(value) != 1 or int(value[0]) <= 0:
            raise ValueError(f"source constructor refused: {words[0]}")
        return value[0]

    def ty(self,i):
        if i not in self.types:
            op,k = tag(self.g["types"][i])
            if op == "var":
                h = self.one("TYVAR",name(k["name"]).encode().hex())
            elif op == "op":
                names = {self.g["ops"]["boolOp"]: "bool", self.g["ops"]["fnOp"]: "fun"}
                h = self.one("TYPE",names[k["operator"]].encode().hex(),*(self.ty(t) for t in k["args"]))
            else:
                raise ValueError("unsupported type constructor")
            self.types[i] = h
        return self.types[i]

    def const(self,symbol,ty):
        if symbol != self.g["ops"]["eqConst"]:
            raise ValueError("constant outside this fixture's signature")
        return self.one("CONST","3d",self.ty(ty))

    def var(self,n,t):
        return self.one("VAR",n.encode().hex(),self.ty(t))

    def term(self,i,scope=()):
        row = self.g["terms"][i]
        need = row["need"]
        if need > len(scope):
            raise ValueError(f"open term {i} escaped its scope")
        # A closed term is independent of every enclosing binder. Open terms
        # can use precisely the indicated innermost binder suffix.
        key = (i,scope[:need])
        if key not in self.terms:
            op,k = tag(row["key"])
            if op == "free":
                h = self.var(name(k["name"]),k["ty"])
            elif op == "bound":
                h = scope[k["index"]]
            elif op == "const":
                h = self.const(k["symbol"],k["ty"])
            elif op == "app":
                h = self.one("APP",self.term(k["fn"],scope),self.term(k["arg"],scope))
            elif op == "lam":
                binder = self.var(self.fresh+str(len(scope)),k["domain"])
                h = self.one("LAM",binder,self.term(k["body"],(binder,*scope)))
            else:
                raise ValueError(f"unsupported term {op}")
            self.terms[key] = h
        return self.terms[key]

    def named(self,i):
        if i not in self.named_nodes:
            op,k = tag(self.g["named"][i]["key"])
            if op == "var":
                h = self.var(name(k["name"]),k["ty"])
            elif op == "const":
                h = self.const(k["symbol"],k["ty"])
            elif op == "app":
                h = self.one("APP",self.named(k["fn"]),self.named(k["arg"]))
            elif op == "abs":
                h = self.one("LAM",self.var(name(k["name"]),k["ty"]),self.named(k["body"]))
            else:
                raise ValueError(f"unsupported named constructor {op}")
            self.named_nodes[i] = h
        return self.named_nodes[i]


def instruction(source, syntax, published, ins):
    op,k = tag(ins["rule"])
    parents = [published[a] for a in ins["parents"]]
    if op in ("refl","assume"): return op.upper(), [syntax.term(k["term"])]
    if op == "axiom": return "AXIOM", [syntax.term(source["grants"][k["grant"]])]
    if op == "beta": return "BETA", [syntax.named(k["named"])]
    if op == "abs": return "ABS", [syntax.var(name(k["name"]),k["ty"]),*parents]
    if op in ("inst","instType"):
        operand = syntax.term if op == "inst" else syntax.ty
        return ("INST" if op == "inst" else "INST_TYPE"), parents + [operand(x) for pair in k["entries"] for x in pair]
    return {"trans":"TRANS","eqMp":"EQ_MP","deductAntisym":"DEDUCT","mkComb":"MK_COMB"}[op], parents


def fire(send, route, op, args):
    if route == "dag":
        return send("DAG",op,*args)
    if route == "flat":
        for i,arg in enumerate(args):
            if send("FLAT","SET",i,arg) != []:
                raise ValueError("could not stage flat input")
        return send("FLAT",op,len(args),*range(len(args)))
    if send("FRAME","BEGIN",op,len(args)) != []:
        raise ValueError("could not start frame")
    for arg in args:
        if send("FRAME","CITE",arg) != []:
            raise ValueError("could not cite a frame operand")
    result = send("FRAME","RETURN")
    if result is None and send("FRAME","CANCEL") != []:
        raise ValueError("could not discard refused frame")
    return result


def compare_live(binary, source, route, lean, output):
    # The proof path only sees the original program. Expected graph rows
    # are consulted after the last operation, solely for comparison.
    with worker(binary) as send:
        syntax = Syntax(send,source["graph"])
        ids, grants, events = [], {}, []
        steps = []
        for pc,ins in enumerate(source["code"]):
            before = list(map(int,send("STATS")))
            op,args = instruction(source,syntax,ids,ins)
            if op == "AXIOM":
                grant = ins["rule"]["axiom"]["grant"]
                result = send("AXIOM",f"wire_grant_{grant}".encode().hex(),*args)
            else:
                result = fire(send,route,op,args)
            after = list(map(int,send("STATS")))
            if after[0] != before[0]+(result is not None):
                raise ValueError(f"{route} publication-count discrepancy at {pc}")
            steps.append(after[1]-before[1])
            if result is None:
                events.append(None)
                continue
            [h] = result
            if h in ids:
                raise ValueError("proof occurrence ID was reused")
            ports = send("PORTS",h)
            if ports != [op,*args]:
                raise ValueError(f"{route} primitive operands changed at {pc}")
            support = send("SUPPORT",h)
            if op == "AXIOM":
                [actual_grant] = support
                grants[actual_grant] = grant
            parent_positions = [ids.index(k) for k in ports[1:] if k in ids]
            actual = {"ordinal":len(ids), "parents":parent_positions, "grants":sorted(grants[k] for k in support),
                      "theorem_handle":h, "ports":ports, "support_handles":support,
                      "conclusion":syntax.one("CONCL",h), "hyps":send("HYPS",h)}
            events.append(actual)
            ids.append(h)
        expected = Syntax(send,lean["graph"])
        for field in ("types","terms","named","scopes","uses"):
            prefix = source["graph"][field]
            if lean["graph"][field][:len(prefix)] != prefix:
                raise ValueError("Lean changed a source graph address")
        for i,(ins,actual,target) in enumerate(zip(source["code"],events,lean["events"],strict=True)):
            if actual is None or target is None:
                if actual != target:
                    raise ValueError(f"{route} disagrees on acceptance at {i}")
                continue
            if (actual["ordinal"] != target["ordinal"] or actual["parents"] != target["parents"] or
                target["rule"] != ins["rule"] or target["origin"] != ins["origin"] or
                actual["grants"] != sorted(target["parts"]["grants"])):
                raise ValueError(f"{route} differs on proof occurrence or grant at {i}")
            if send("ACONV",actual["conclusion"],expected.term(target["parts"]["conclusion"])) != ["1"]:
                raise ValueError(f"{route} differs on conclusion at {i}")
            unmatched = list(actual["hyps"])
            for h in target["parts"]["hypotheses"]:
                match = next((pos for pos,k in enumerate(unmatched) if send("ACONV",k,expected.term(h))==["1"]),None)
                if match is None:
                    raise ValueError(f"{route} differs on hypotheses at {i}")
                unmatched.pop(match)
            if unmatched:
                raise ValueError(f"{route} returned extra hypothesis at {i}")
        # The source-sensitive BETA pair shares one canonical redex. The live
        # named terms are alpha-equivalent, yet only one spelling is accepted.
        betas = [ins["rule"]["beta"]["named"] for ins in source["code"] if isinstance(ins["rule"],dict)
                 and "beta" in ins["rule"]]
        good, bad = betas
        if good == bad or source["graph"]["named"][good]["term"] != source["graph"]["named"][bad]["term"]:
            raise ValueError("the two named BETA operands lost their shared canonical term")
        if send("ACONV",syntax.named(good),syntax.named(bad)) != ["1"]:
            raise ValueError("the live BETA control changed more than source binder spelling")
        output.write_text(json.dumps({"events":events,"grant_identifiers":grants},indent=2)+"\n")
        return {"issued":len(ids),"refused":[i for i,v in enumerate(events) if v is None],"firing_deltas":steps}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--worker",type=Path,help="prebuilt hol_tcalc executable (default: build the workspace checker)")
    args = parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    w = Path(tempfile.mkdtemp(prefix="two-machine-",dir=args.out.resolve()))
    if args.worker:
        binary = args.worker.resolve()
    else:
        tcalc = PROJECT.parent/"tcalc"
        subprocess.run(["make","hol_tcalc"],cwd=tcalc,check=True)
        binary = tcalc/"hol_tcalc"
    subprocess.run(["lake","build","Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceCrosscheck"],
                   cwd=LEAN,check=True)
    cli = ["lake","env","lean","--run",HERE/"HOLTwoMachine.lean"]
    packet = w/"program.json"
    subprocess.run([*cli,"emit",packet],cwd=LEAN,check=True)
    raw = packet.read_bytes()
    source = json.loads(raw)
    reports = {}
    baseline = None
    for route in VIEWS:
        out = w/(route+".json")
        subprocess.run([*cli,"run",packet,route,out],cwd=LEAN,check=True)
        observed = json.loads(out.read_bytes())
        if baseline is not None and observed != baseline:
            raise ValueError("Lean views returned different complete graphs or proof observations")
        baseline = observed
        reports[route] = compare_live(binary,source,route,observed,w/("c-"+route+".json"))
    if len(set(map(tuple,(v["refused"] for v in reports.values())))) != 1 or reports["dag"]["refused"] != [14,15]:
        raise ValueError("the named BETA or wrong-premise EQ_MP control did not discriminate")
    if any(v["issued"] != 15 for v in reports.values()):
        raise ValueError("refusal prevented the final valid repeated-parent inference")
    if packet.read_bytes() != raw:
        raise ValueError("a receiver changed the source program")
    receipt = {"source_sha256":hashlib.sha256(raw).hexdigest(),"views":reports}
    (w/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt))


if __name__=="__main__":
    main()
