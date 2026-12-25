"""Cross-check the concrete 78 cases starting from the original two CNF clauses.

This is a fixed-fragment reader. It shares neither the task parser nor the
table evaluator of the discovery and finite-image code.
"""
import ast
from collections import Counter
import csv
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import sys


def require(test, context):
    if not test:
        raise ValueError(context)


def parse_expr(text):
    def term(node):
        if isinstance(node, ast.Name) and re.fullmatch("[a-zA-Z]", node.id):
            return node.id
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "m" and len(node.args) == 2 and not node.keywords):
            return tuple(map(term, node.args))
        raise ValueError(text)
    return term(ast.parse(text.strip(), mode="eval").body)


def ev(expr, table, env):
    if isinstance(expr, str):
        return env[expr]
    x, y = expr
    return table[ev(x, table, env)][ev(y, table, env)]


def parse(raw):
    text = " ".join(line.strip() for line in raw.splitlines() if not line.startswith("%"))
    match = re.fullmatch(
        r"\s*cnf\(left, axiom, ([^!=]+) = ([^!=]+)\)\.\s*cnf\(right, negated_conjecture, ([^!=]+) != ([^!=]+)\)\.\s*",
        text)
    require(match, text)
    return tuple(map(parse_expr, match.groups()))


def check(baseline, results):
    manifest = json.loads((baseline / "known/inputs/manifest_817.json").read_text())
    source = {r["id"]: r for r in manifest["rows"]
              if r["lhs_id"] in (1486, 2126) and r["cols"]["vam-fmb"]["status"] == "n"}
    with (baseline / "EVIDENCE_MATRIX.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if r["instance_id"] in source]
    require(len(rows) == len({r["instance_id"] for r in rows}) == len(source) == 78, "coverage")
    require(len({r["task_hash"] for r in rows}) == 78, "duplicate task")
    counts = Counter()
    checked = set()
    normalized = set()
    for row in rows:
        key = row["instance_id"]
        raw = source[key]["cnf_raw"]
        require(sha256(raw.encode()).hexdigest() == row["cnf_sha256"] == source[key]["cnf_sha256"], key)
        a, b, c, d = parse(raw)
        for group in ("certs_size21_78", "certs_min_78"):
            path = results / group / ("cert_" + row["task_hash"][:16] + ".json")
            cert = json.loads(path.read_text())
            n = cert["carrier_size"]
            require(cert["task_hash"] == row["task_hash"] and n in (11, 21), key)
            cells = cert["func_tables"]["m"]
            values = {tuple(x["args"]): x["val"] for x in cells}
            require(len(values) == len(cells) == n*n, key)
            env = cert["const_table"]
            require(all(type(v) is int and 0 <= v < n for v in [*env.values(), *values.values()]), key)
            table = tuple(tuple(values[i, j] for j in range(n)) for i in range(n))
            if (a, b, table) not in checked:
                for xyz in product(range(n), repeat=3):
                    assignment = dict(zip("XYZ", xyz))
                    require(ev(a, table, assignment) == ev(b, table, assignment), (key, xyz))
                checked.add((a, b, table))
            require(ev(c, table, env) != ev(d, table, env), (key, "goal collapsed"))
            if group == "certs_size21_78":
                normalized.add(table if source[key]["lhs_id"] == 1486 else tuple(zip(*table)))
            counts[group, n] += 1
    require(len(normalized) == 1, "more than one table up to opposition")
    require(counts == {("certs_size21_78", 21): 78, ("certs_min_78", 11): 68,
                       ("certs_min_78", 21): 10}, counts)
    print("78 original CNFs, 156 verified tables, one common size-21 operation up to opposition")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
