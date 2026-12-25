"""Recover explicit finite countermodels from candidate tables, not outcome labels.

Both supplied ETP files are data sources only: we read the multiplication
table and test it and its opposite on the original CNFs. No Lean text runs.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

from stamp_replay import problem, read, require
import tptp_interp_verifier as iv
import vampire_extract as v

REV = "c680a76783d26778c910823416cc40a48df7518d"
TABLES = {
    924: "64759b690a1de754cea2a5501cc4e1398582deb1074edf5fde889566e5b867eb",
    929: "873e2a4ba735d1b8609192badddbc9cd002f0c4c39a72d74f729c86f33b9ddd3",
}
ETP = f"https://github.com/teorth/equational_theories/blob/{REV}/equational_theories/Generated/All4x4Tables"


def check_table(rows):
    n = len(rows)
    require(n and all(len(r) == n and all(type(z) is int and 0 <= z < n for z in r)
                      for r in rows), "malformed magma table")
    return tuple(map(tuple, rows))


def candidates(directory, seeds):
    for num, digest in TABLES.items():
        name = f"Refutation{num}.lean"
        data = (directory / name).read_bytes()
        require(sha256(data).hexdigest() == digest, f"expected {ETP}/{name}")
        table = check_table(json.loads(next(x for x in data.splitlines() if x.startswith(b"[["))))
        yield f"{ETP}/{name}", table
        yield f"opposite of {ETP}/{name}", tuple(zip(*table))
    if seeds:
        for path in sorted(seeds.glob("*.interp.tptp")):
            model = iv.parse_exported_tptp_finite_model(read(path))
            op = model["func_tab"]["m"]
            domain = range(model["size"])
            yield "candidate " + path.name, check_table([[op[x, y] for y in domain] for x in domain])


def value(term, env, table):
    if isinstance(term, (v.Var, v.Const)):
        return env[term.name]
    l, r = term.args
    return table[value(l, env, table)][value(r, env, table)]


def counter(eq, names, table):
    for xs in product(range(len(table)), repeat=len(names)):
        env = dict(zip(names, xs, strict=True))
        if value(eq.lhs, env, table) != value(eq.rhs, env, table):
            return env


@lru_cache(None)
def valid(eq, table):
    names = sorted(v.term_vars(eq.lhs) | v.term_vars(eq.rhs))
    return counter(eq, names, table) is None


def repack(t, env):
    if isinstance(t, v.Const):
        return v.Const(f"elt{env[t.name]}")
    return v.App(t.func, tuple(repack(a, env) for a in t.args))


def verify_group(ax, table, rows):
    """Check one universal premise and all its ground instances together.

    Fresh constants name elements, not the input symbols: a given 'a' may
    denote different elements in different questions. Only a constant-free
    axiom can be shared this way.
    """
    n = len(table)
    domain = range(n)
    funcs = {"m": {(i, j): table[i][j] for i in domain for j in domain}}
    cs = [(ax,)]
    for row, neg, env, origin in rows:
        lhs, rhs = repack(neg.lhs, env), repack(neg.rhs, env)
        cs.append((v.EqLit(False, lhs, rhs),))
    names = {f"elt{i}": i for i in domain}
    result, _ = v.verify_finite_model_in_cetta(cs, list(domain), names, funcs, {})
    require(result == f"(AcceptedFiniteModel (Size {n}))", result)
    for row, neg, env, origin in rows:
        text = iv.export_finite_model_tptp("stamp_" + row["id"], n, env, funcs, {},
                                           provenance_comment=origin)
        ok, reason = iv.verify_tptp_interp_independent(row["cnf_raw"], text)
        require(ok, reason)
        yield row, text


def replay_exports(directory, targets):
    """Group only identical, total binary operations and the same open axiom."""
    groups = defaultdict(list)
    by_name = {r["id"] + ".interp.tptp": r for r in targets}
    for path in sorted(directory.glob("*.interp.tptp")):
        row = by_name[path.name]
        clauses, _ = problem(row)
        ax, neg = (c[0] for c in clauses)
        require(not v.collect_signature([(ax,)])[0], "constant in shared axiom")
        text = read(path)
        ok, reason = iv.verify_tptp_interp_independent(row["cnf_raw"], text)
        require(ok, reason)
        model = iv.parse_exported_tptp_finite_model(text)
        env, op = model["const_tab"], model["func_tab"]["m"]
        domain = range(model["size"])
        table = check_table([[op[x, y] for y in domain] for x in domain])
        groups[ax, table].append((row, neg, env, "replayed interpretation"))
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("tables", type=Path, nargs="?", help="directory with the two ETP Lean sources")
    parser.add_argument("--replay", type=Path, help="directory of saved TPTP interpretations")
    parser.add_argument("--seeds", type=Path, help="additional candidate TPTP tables")
    parser.add_argument("--export", type=Path, help="new directory for verified interpretations")
    args = parser.parse_args()
    if args.replay and (args.tables or args.seeds or args.export):
        parser.error("--replay does not use seeds, tables or export")
    if not args.replay and not args.tables:
        parser.error("supply a table directory or --replay")
    rows = json.loads(read(args.data / "manifest_817.json"))["rows"]
    targets = [row for row in rows if row["needs_infin_color"]]
    require(len(targets) == len({row["id"] for row in targets}) == 304, "changed STAMP inputs")
    if args.replay:
        groups = replay_exports(args.replay, targets)
    else:
        tables = {}
        for origin, table in candidates(args.tables, args.seeds):
            tables.setdefault(table, origin)
        groups = defaultdict(list)
        for row in targets:
            clauses, _ = problem(row)
            ax, neg = (c[0] for c in clauses)
            require(not v.collect_signature([(ax,)])[0], "constant in open law")
            for table, source in tables.items():
                if valid(ax, table):
                    env = counter(neg, v.collect_signature(clauses)[0], table)
                    if env is not None:
                        groups[ax, table].append((row, neg, env, source))
                        break

    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    sizes = Counter()
    for (ax, table), batch in groups.items():
        for row, text in verify_group(ax, table, batch):
            name = row["id"]
            require(re.fullmatch(r"[0-9]+_[0-9]+", name), "bad ID")
            if args.export:
                (args.export / (name + ".interp.tptp")).write_text(text)
            print(name, len(table), sha256(text.encode()).hexdigest(), flush=True)
            sizes[len(table)] += 1
    print(f"{sizes.total()}/304 finite countermodels; {len(groups)} law/table checks; {dict(sizes)}")
    return int(sizes.total() < (94 if args.seeds or args.replay else 78))


if __name__ == "__main__":
    raise SystemExit(main())
