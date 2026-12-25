"""Ask the MeTTa provers and solvers for evidence and write `out/evidence.json`.

    produce.py --cetta BINARY --cetta-source DIRECTORY [--relay BINARY --relay-source DIRECTORY] [--out FILE]

The problems are written from `claims.json` by the receiver's own code. Superposition runs the given-clause
prover of CeTTa's `examples/atp`; exact sizes go to `sat:solve` and `asp:solve`. Each refutation is also read
by the compiled `Superposition.module`, once in CeTTa and once through `mixed:receive` in Relay, where the
problem text is parsed again. Finished answers are not trusted here: `check.py` decides.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
from check import HERE, clause, negated, numbered, show_expr as show, theory, write
import exact
from exact import need
from search import asp_text, sat_text
import superposition

PROVE = """!(import! &self ./examples/atp/superposition_query.metta)
!(case (gcc:certify {file} TPTP:NoLibraryRoot (lightest {policy}) {fuel})
   (((Certified $problem $proof) (Result $proof (sp:query $problem $proof)))
    ($reason $reason)))
"""
RECEIVE = """!(import-as! &self clause-check check)
!(import! &self mixed)
!(import! &self cnf)
!(import-as! &self lib_tptp tptp)
!(bind! &reader (tptp:open-reader strict))
!(bind! &problem (cnf:problem &reader {text}))
!(bind! &query (quote {query}))
!(let (Problem $sig $roots) &problem
    (let (Imported $lines $end) (mixed:receive $sig $roots &query 30000000)
       (Received (check:refutation $sig $roots $lines))))
!(let (Problem $sig $roots) &problem
    (case (mixed:receive $sig (cdr-atom $roots) &query 30000000) (((Rejected $why) refused) ($other $other))))
"""


def run(cmd, seconds, cwd):
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=seconds, cwd=cwd)
        return p.returncode, p.stdout, p.stderr, round(time.monotonic() - start, 2)
    except subprocess.TimeoutExpired:
        return "timeout", "", "", round(time.monotonic() - start, 2)


class Services:
    def __init__(self, a):
        self.a, self.judge, self.log = a, None, []
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        sys.path.insert(0, str(a.cetta_source / "tests" / "tcalc"))
        from guest_derivations import compile_source, invoke
        self.invoke = invoke
        self.calculus = compile_source(a.cetta, a.cetta_source / "examples/atp/Superposition.module", self.dir)

    def refute(self, problem, label, policy="kbo negative", fuel=200):
        """A certificate, or how the search ended."""
        f = self.dir / "problem.p"
        f.write_text(write(problem))
        code, out, err, wall = run([str(self.a.cetta), "--lang", "petta", "-e",
                                    PROVE.format(file=json.dumps(str(f)), policy=policy, fuel=fuel)], self.a.seconds, self.a.cetta_source)
        need(code == 0, f"{label}: the prover ended with {code} {err[-200:]}")
        e = exact.read_expr(out.strip().splitlines()[-1])
        entry = {"problem": label, "seconds": wall}
        self.log.append(entry)
        if e[0] != "Result":
            entry["answer"] = e[-1][-1] if type(e[-1]) is tuple else str(e[-1])
            return None, entry["answer"]
        _, proof, query = e
        entry |= {"answer": "refuted", "module": self.replay(query, label)}
        if self.a.relay:
            entry["relay"] = self.receive(write(problem), query, label)
        print(f"{label}: {entry}", flush=True)
        return show(proof), "refuted"

    def replay(self, query, label):
        """The judgment `refutes` of Superposition.module, and a refusal without the first clause."""
        def ask(q):
            text = show(q)
            lines = self.invoke(self.a.cetta, 256 * (len(self.calculus) + len(text)), label, input=self.calculus + "\n" + text + "\n")
            return [l.rsplit(" ", 1)[1][:-1] for l in lines if l.startswith("(queried ")]
        _, name, store, article = query
        need(ask(query) == ["answered"], f"{label}: the module does not accept the proof")
        need(ask(("query", name, store[2], article)) == ["refused"], f"{label}: accepted without the first clause")
        return "accepted, refused without the first clause"

    def receive(self, text, query, label):
        f = self.dir / "receive.metta"
        f.write_text(RECEIVE.format(text=json.dumps(text), query=show(query)))
        code, out, err, _ = run([str(self.a.relay), "--quiet", "--lang", "relay", str(f)], self.a.seconds, self.a.relay_source)
        last = out.strip().splitlines()[-2:]
        need(code == 0 and last == ["[(Received Accepted)]", "[refused]"], f"{label}: relay says {last} {err[-200:]}")
        return "accepted, refused without the first clause"

    def size(self, problem, n, service):
        clauses, names, _ = numbered(problem, n)
        f = self.dir / "size.metta"
        f.write_text((sat_text if service == "sat" else asp_text)(clauses, names))
        code, out, _, wall = run([str(self.a.cetta), str(f)], self.a.seconds, self.dir)
        e = exact.read_expr(out.strip().splitlines()[-1])
        self.log.append({"problem": f"size {n}", "service": service, "seconds": wall, "answer": e[0]})
        return e


def versions(a):
    """Digests of the programs and libraries that gave the answers."""
    files = [("cetta", a.cetta)] + [(n, a.cetta_source / n) for n in (
        "examples/atp/given_clause.metta", "examples/atp/given_clause_certificate.metta", "examples/atp/superposition_query.metta",
        "examples/atp/Superposition.module", "lib/sat.metta", "lib/asp.metta")]
    if a.relay:
        files += [("relay", a.relay)] + [(n, a.relay_source / n) for n in (
            "lib/relay/modules.metta", "lib/relay_mixed.metta", "lib/relay_cnf.metta",
            "lib/relay_clause_check.metta", "lib/relay/lib_tptp.metta")]
    return {n: hashlib.sha256(f.read_bytes()).hexdigest() for n, f in files}


def equational(problem):
    try:
        check.convergent(problem)
        return True
    except exact.Refused:
        return False


def computation(problem, statement):
    """For a statement about `sep` at a ground configuration: the clauses that its run uses, found by running it."""
    (lit, *more), by = statement[2], {n: (n, r, c) for n, r, c in problem}
    if more or lit[0] != "rel" or lit[2] != "sep" or check.clause_vars([lit]):
        return None
    rules = [(n, *c[0][2:]) for n, _, c in problem if len(c) == 1 and c[0][0] == "eq" and c[0][1] and c[0][2][1] == "step"]
    now, used = lit[3][0], []
    while now not in (("app", "h0", ()), ("app", "h1", ())):
        for n, l, r in rules:
            s = {}
            if check.match(l[2][0], now, s):
                now, used = check.put(r, s), [*used, n]
                break
        else:
            return None
    return [by[n] for n in dict.fromkeys(["run0", "runs", *used, "c1" if now[1] == "h0" else "c2"])]


def table(problem, cells):
    """The tables of a `sat:solve` model, in the format of `claims.json`."""
    fns, rels = exact.signature(problem)
    need(not rels, "tables with relations are not needed here")
    value = {(str(c[1]), c[2]): c[3] for c in cells}
    n = max(value.values()) + 1

    def nest(f, k, args=()):
        return value[f, args] if k == len(args) else [nest(f, k, (*args, i)) for i in range(n)]
    return {"size": n, "fns": {f: nest(f, k) for f, k in fns.items()}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cetta", type=Path, required=True)
    ap.add_argument("--cetta-source", type=Path, required=True)
    ap.add_argument("--relay", type=Path)
    ap.add_argument("--relay-source", type=Path)
    ap.add_argument("--seconds", type=float, default=300)
    ap.add_argument("--out", type=Path, default=HERE / "out" / "evidence.json")
    a = ap.parse_args()
    a.out.parent.mkdir(parents=True, exist_ok=True)
    data, ask, out = json.loads((HERE / "claims.json").read_text()), Services(a), {}

    def refute(clauses, goal, label):
        """A proof that names its clauses. After a success the search is repeated with the used clauses
        only, as long as that removes any."""
        proof, end = ask.refute(negated(clauses, goal), label)
        if not proof:
            return None, end
        while True:
            used = superposition.check(negated(clauses, goal), superposition.read(proof))
            fewer = [clauses[i] for i in used if i < len(clauses)]
            again = len(fewer) < len(clauses) and ask.refute(negated(fewer, goal), label + ", used clauses only")[0]
            if not again:
                break
            clauses, proof = fewer, again
        return {"from": [n for n, _, _ in clauses], "certificate": proof}, "refuted"

    def derive(problem, statement, parts, label):
        """Refute each lemma and the statement in turn; an inversion only extends the clauses."""
        now, steps = list(problem), []
        for i, p in enumerate(parts):
            if p.startswith("invert "):
                n = p.removeprefix("invert ")
                steps.append({"invert": n})
                now.append((f"part{i}", "axiom", check.inverse(next(c for c in now if c[0] == n))))
            else:
                proof, end = refute(now, clause(p), f"{label}, {p}")
                need(proof, f"{label}: no proof of {p}, {end}")
                steps.append({"lemma": p, "proof": proof})
                now.append((f"part{i}", "axiom", clause(p)[2]))
        proof, end = refute(now, statement, label)
        if not proof and (chosen := computation(problem, statement)):
            proof, end = refute(chosen, statement, label + ", clauses of the computation")
        return {"kind": "derivation", "steps": steps, "proof": proof} if proof else \
            {"kind": "attempt", "service": "superposition", "outcome": end}

    rotation = ["invert gf", "a(b(X)) = X", "invert part1"]
    for c in data["claims"]:
        problem, statement, about, name = theory(data, c["theory"]), clause(c["statement"]), c["in"], c["name"]
        whole = negated(problem, statement)
        n = re.fullmatch(r"every model with (\d+) elements", about)
        items = out[name] = []
        if n:
            for service in ("sat", "asp"):
                e = ask.size(whole, int(n[1]), service)
                need(e[0] == "unsat", f"{name}: a model")
                items.append({"kind": "size", "size": int(n[1]), "service": service, "certificate": show(e[1])})
        elif about == "every model":
            items.append(derive(problem, statement, [], name))
            if items[0]["kind"] == "attempt" and equational(problem):
                items.append({"kind": "normal forms"})
        elif about == "every finite model":
            e = ask.size(whole, 2, "sat")
            if e[0] == "model":
                items.append({"kind": "table", "table": table(whole, e[1])})
            else:
                items.append({"kind": "size", "size": 2, "service": "sat", "certificate": show(e[1])})
                items.append(derive(problem, statement, rotation, name))
        else:
            items.append({"kind": "normal forms"} if about == "the normal-form algebra" else {"kind": "table"})
    a.out.write_text(json.dumps(out, indent=1) + "\n")
    a.out.with_name("log.json").write_text(json.dumps({"versions": versions(a), "answers": ask.log}, indent=1) + "\n")


if __name__ == "__main__":
    main()
