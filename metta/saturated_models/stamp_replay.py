"""Source-bound ordered-model and infinite quotient replay for the STAMP CNFs.

Generate separate packets with --produce; without it no search or ATP runs.
The input manifest, not an equation supplied by a proof, defines the question.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
import re
import subprocess
import tempfile

import vampire_extract as v

HERE = Path(__file__).resolve().parent


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parse(text):
    return [c for _, _, c in v.TPTPParser(text, strict=True).parse_cnfs(strict=True)]


def problem(row):
    text = row["cnf_raw"]
    require(sha256(text.encode()).hexdigest() == row["cnf_sha256"], "CNF digest mismatch")
    clauses = parse(text)
    require(len(clauses) == 2 and all(len(c) == 1 and isinstance(c[0], v.EqLit)
                                     for c in clauses), "expected two unit equations")
    a, b = (c[0] for c in clauses)
    require(a.pos and not b.pos and not (v.term_vars(b.lhs) | v.term_vars(b.rhs)),
            "expected one axiom and one ground disequality")
    cs, fs, _ = v.collect_signature(clauses)
    require(fs == [("m", 2)] and set(cs) <= set("abcd"), "outside STAMP signature")
    sig = f"(Sig ({' '.join(cs)}) ((m 2)))"
    s, t, u, w = map(v.term_to_metta, (a.lhs, a.rhs, b.lhs, b.rhs))
    return clauses, f"(Problem {sig} ((Eq {s} {t})) ((Neq {u} {w})))"


def witness(patterns, constants, functions):
    """Grow a ground term B and a context C with B and C[B] in the same state.

    Only the listed transitions accept; a missing transition goes to the sink.
    Match patterns backwards, sharing the state of every repeated variable.
    This is a sufficient search, not a decision procedure for nonlinear rules.
    """
    def match(term, state, env):
        if isinstance(term, v.Var):
            if env.get(term.name, state) == state:
                yield {**env, term.name: state}
        elif isinstance(term, v.Const):
            if state < n and term.name == leaves[state]:
                yield env
        elif term.func == symbol and state == n:
            for args in (base, step):
                yield from children(term.args, args, env)

    def children(terms, states, env):
        if not terms:
            yield env
        else:
            for sub in match(terms[0], states[0], env):
                yield from children(terms[1:], states[1:], sub)

    for symbol, arity in sorted(functions, key=lambda pair: pair[0] != "m"):
        for n in (1, 2):
            for leaves in permutations(constants, n):
                for base in product(range(n), repeat=arity):
                    for step in product(range(n+1), repeat=arity):
                        if n not in step:
                            continue
                        if any(next(match(t, q, {}), None) is not None
                               for t in patterns for q in range(n+1)):
                            continue
                        return leaves, symbol, base, step
    raise ValueError("no two-transition witness")


def render_ray(ray):
    leaves, symbol, base, step = ray
    n = len(leaves)
    require(n in (1, 2) and len(set(leaves)) == n, "bad leaves")
    require(len(base) == len(step) and n in step and
            all(type(q) is int and 0 <= q < n for q in base) and
            all(type(q) is int and 0 <= q <= n for q in step), "bad cycle")
    require(all(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_]*", x) for x in [*leaves, symbol]),
            "invalid signature symbols")
    states = " ".join(f"q{i}" for i in range(n+1))
    ctab = " ".join(f"({v.safe_sym(a)} q{i})" for i, a in enumerate(leaves))
    f = v.safe_sym(symbol)
    ftab = " ".join(f"({f} ({' '.join('q'+str(i) for i in args)}) q{n})"
                    for args in (base, step))
    nodes = [f"(Const {v.safe_sym(c)})" for c in leaves]
    root = f"(App {f} ({' '.join(nodes[q] for q in base)}))"
    nodes.append(root)
    args = [nodes[q] for q in step]
    args[step.index(n)] = "(Hole)"
    ctx = f"(App {f} ({' '.join(args)}))"
    return f"(UnderApproxDTA ({states}) ({ctab}) ({ftab})) (ProductiveCycle {ctx} {root})"


def as_record(pid, row, fast, slow, vampire):
    if pid in fast:
        return fast[pid]
    spec = slow[pid]
    strategy = spec["strat"]
    result = subprocess.run([vampire, "--decode", strategy, "--show_ordering", "on"],
                            text=True, input=row["cnf_raw"], capture_output=True,
                            timeout=15, check=True).stdout
    require("SZS status Satisfiable" in result, "no saturation")
    def block(tag):
        part = result.split(f"begin of function {tag} =====")[1].split(
            f"% ===== end of function {tag}")[0]
        return [s.split()[1:] for s in part.strip().splitlines() if not s.startswith("% $")]
    lpo = "to=lpo:" in strategy
    return dict(uses_lpo=lpo, prec_sf=block("precedences"),
                weights=[] if lpo else block("weights"),
                sat_raw=result.split("start Saturation.")[1].split("% SZS output end Saturation")[0])


def produce(pid, row, fast, slow, vampire):
    import ordered_cert_engine as oc
    orig, source = problem(row)
    record = as_record(pid, row, fast, slow, vampire)
    clauses = parse(record['sat_raw'])
    eqs = [(c[0].lhs, c[0].rhs) for c in clauses
           if len(c) == 1 and isinstance(c[0], v.EqLit) and c[0].pos]
    cs, fs, _ = v.collect_signature(orig + [(v.EqLit(True, a, b),) for a, b in eqs])
    order = oc.build_order_spec_from_vampire_record(record, cs, fs)
    pkt, info = oc.build_occ_certificate(orig, eqs, order, fuel=120)
    require(pkt is not None, f"certificate search failed: {info}")
    prefix = f"!(occ:verify-certificate\n  {source}\n  "
    require(pkt.startswith(prefix) and pkt.endswith(")\n"), "unexpected producer format")
    patterns = [lhs for _, _, lhs, _ in oc.active_dir_eqs(order, eqs)]
    ray = witness(patterns, cs, fs)
    return dict(cnf_sha256=row['cnf_sha256'], certificate=pkt[len(prefix):-2],
                ray=ray, other_clauses=len(clauses)-len(eqs))


def replay(row, packet, libraries, cetta):
    _, source = problem(row)
    require(row['cnf_sha256'] == packet["cnf_sha256"], "wrong input")
    cert = packet["certificate"]
    require(cert.startswith("(OrderedCompletionCert") and re.fullmatch(
        r"[A-Za-z0-9_()\s]+", cert), "invalid certificate format")
    depth = 0
    for pos, ch in enumerate(cert):
        depth += (ch == "(") - (ch == ")")
        if depth <= 0 and pos != len(cert)-1:
            raise ValueError("expected one certificate")
    require(depth == 0, "unfinished certificate")
    query = f"!(stamp:replay {source} {cert} {render_ray(packet['ray'])})"
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "read.metta"
        path.write_text(libraries + query + "\n")
        result = subprocess.run([cetta, "--quiet", "--lang", "petta", path],
                                capture_output=True, check=True, text=True, timeout=180)
    verdict = result.stdout.strip()
    require(len(verdict.splitlines()) == 1 and verdict.startswith("(InfiniteQuotient ")
            and "(Distinct " in verdict, f"failed replay: {verdict[:120]}")
    return verdict


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, help="directory with manifest_817.json")
    parser.add_argument("packets", type=Path)
    parser.add_argument("--produce", action="store_true", help="generate new packets before replay")
    parser.add_argument("--cetta", type=Path, default=v.CETTA_BIN)
    parser.add_argument("--vampire", type=Path, default=v.VAMPIRE_BIN)
    parser.add_argument("--only", nargs="+", help="run just the selected problem IDs")
    args = parser.parse_args()

    def load(name):
        return json.loads(read(args.data / (name + ".json")))

    rows = load("manifest_817")["rows"]
    targets = {r["id"]: r for r in rows if r["needs_infin_color"]}
    require(len(rows) == len({x["id"] for x in rows}) == 817 and len(targets) == 304,
            "unexpected benchmark membership")
    ids = args.only or sorted(targets)
    require(set(ids) <= targets.keys() and len(set(ids)) == len(ids), "bad selection")
    libs = "\n".join(read(HERE / (name + ".metta")) for name in (
        "trs_model", "ordered_completion_cert", "quotient_cardinality", "stamp_joint")) + "\n"
    if args.produce:
        fast = {r["id"]: r for r in load("vampire_268_exact_orderings")}
        slow = load("slow36_occ_certification")["per_problem"] | load("slow10_kbo_certification")
        require(set(fast).isdisjoint(slow) and set(fast) | set(slow) == targets.keys(), "wrong corpus")
        args.packets.mkdir(parents=True, exist_ok=True)
    stats = Counter()
    for pid in ids:
        try:
            require(re.fullmatch(r"[0-9]+_[0-9]+", pid), "bad ID")
            path = args.packets / (pid + ".json")
            if args.produce:
                data = produce(pid, targets[pid], fast, slow, args.vampire)
                with path.open("x") as f:
                    json.dump(data, f)
            packet = json.loads(read(path))
            verdict = replay(targets[pid], packet, libs, args.cetta.resolve())
            match = re.match(r"\(InfiniteQuotient \(EqCount (\d+)\) \(ActiveDirCount (\d+)\)", verdict)
            require(match is not None, "missing equation counts")
            equations, directions = map(int, match.groups())
            stats["unoriented"] += directions > equations
            stats["accepted"] += 1
            print(pid, verdict, flush=True)
        except Exception as exc:
            stats["failed"] += 1
            print(pid, type(exc).__name__, str(exc)[:240], flush=True)
    print(f"{stats['accepted']}/{len(ids)} ordered models with infinite quotient and distinct goal;"
          f" {stats['unoriented']} systems with both directions active")
    return int(stats["accepted"] != len(ids))


if __name__ == "__main__":
    raise SystemExit(main())
