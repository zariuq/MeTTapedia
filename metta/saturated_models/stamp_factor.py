"""Factor STAMP ground-term algebras through supplied finite interpretations.

A separate replay establishes that the ordered presentations give infinite
models. Here only their equations matter: the target must validate all of
them, not only the input. The output carrier is the generated image.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

from tptp_interp_verifier import _parse_cnf_independent, parse_exported_tptp_finite_model


def need(test, why):
    if not test:
        raise ValueError(why)


def sexpr(text):
    stack = [[]]
    for word in re.findall(r"[()]|[^\s()]+", text):
        if word == "(":
            stack.append([])
        elif word == ")":
            need(len(stack) > 1, "extra close")
            node = tuple(stack.pop())
            stack[-1].append(node)
        else:
            stack[-1].append(word)
    need(len(stack) == len(stack[0]) == 1, "expected one presentation")
    return stack[0][0]


def presentation(text):
    tag, sig, _, laws, _, _, _ = sexpr(text)
    kind, cs, fs = sig
    need(tag == "OrderedCompletionCert" and kind == "Sig", "bad header")
    ops = tuple(f for f, n in fs if n == "2")
    need(len(ops) == len(fs) and len(set(cs + ops)) == len(cs + ops), "bad signature")
    need("m" in ops and laws, "missing magma or equations")

    def term(t):
        match t:
            case ("Var", str(x)):
                return "var", x
            case ("Const", c) if c in cs:
                return "const", c
            case ("App", f, (l, r)) if f in ops:
                return "app", f, (term(l), term(r))
        raise ValueError(f"ill-formed term: {t}")

    need(all(k == "Eq" for k, _, _ in laws), "not an equation")
    return cs, ops, tuple((term(l), term(r)) for _, l, r in laws)


def symbols(t, kind):
    own = {t[1]} if t[0] == kind else set()
    return own.union(*(symbols(x, kind) for x in t[2])) if t[0] == "app" else own


def evaluate(t, env, cs, ops):
    k, x = t[:2]
    if k == "var":
        return env[x]
    if k == "const":
        return cs[x]
    a, b = t[2]
    return ops[x][evaluate(a, env, cs, ops)][evaluate(b, env, cs, ops)]


def extend(n, cs, ops, laws):
    """Recover explicit definitions in either direction, in dependency order."""
    changed = True
    while changed:
        changed = False
        for eq in laws:
            for head, body in (eq, eq[::-1]):
                k, f = head[:2]
                if k == "var" or f in cs or f in ops:
                    continue
                args = () if k == "const" else head[2]
                xs = [a[1] for a in args if a[0] == "var"]
                if len(set(xs)) != len(args) or not symbols(body, "var") <= set(xs):
                    continue
                if symbols(body, "const") - cs.keys() or symbols(body, "app") - ops.keys():
                    continue
                if not args:
                    cs[f] = evaluate(body, {}, cs, ops)
                else:
                    ops[f] = tuple(tuple(evaluate(body, dict(zip(xs, (a, b))), cs, ops)
                                         for b in range(n)) for a in range(n))
                changed = True


@lru_cache(maxsize=1024)
def check_law(n, eq, constants, operations):
    cs, ops = dict(constants), dict(operations)
    l, r = eq
    xs = sorted(symbols(l, "var") | symbols(r, "var"))
    for vs in product(range(n), repeat=len(xs)):
        env = dict(zip(xs, vs))
        if evaluate(l, env, cs, ops) != evaluate(r, env, cs, ops):
            raise ValueError(f"equation failed at {env}: {eq}")
    return n ** len(xs)


def image(cs, ops):
    seen = set(cs.values())
    while True:
        step = {op[a][b] for op in ops.values() for a in seen for b in seen}
        if step <= seen:
            return sorted(seen)
        seen.update(step)


def factor(row, packet, text):
    digest = sha256(row["cnf_raw"].encode()).hexdigest()
    need(digest == packet["cnf_sha256"] == row["cnf_sha256"], "wrong input")
    ((ax,), (goal,)) = _parse_cnf_independent(row["cnf_raw"])
    need(ax[:2] == ("eq", True) and goal[:2] == ("eq", False), "unexpected source")
    terms = ax[2] + goal[2]
    base = set().union(*(symbols(t, "const") for t in terms))
    need(all(symbols(t, "app") <= {"m"} for t in terms), "unexpected operation")
    need(not any(symbols(t, "var") for t in goal[2]), "goal not ground")
    csig, fsig, laws = presentation(packet["certificate"])
    tab = parse_exported_tptp_finite_model(text)
    cs = dict(tab["const_tab"])
    clean = re.sub(r"%[^\n]*", "", text)
    mapping = re.findall(r"interpretation-mappings\s*,(.*?)\)\s*\.", clean, re.S)
    need(len(mapping) == 1 and mapping[0].count("=") == len(cs) + tab["size"] ** 2,
         "duplicate or missing mapping")
    need(set(cs) == base <= set(csig), "wrong constants")
    need(set(tab["func_tab"]) == {"m"} and not tab["pred_tab"], "wrong operations")
    n, m = tab["size"], tab["func_tab"]["m"]
    need(set(m) == set(product(range(n), repeat=2)), "incomplete table")
    ops = {"m": tuple(tuple(m[i, j] for j in range(n)) for i in range(n))}
    original = image(cs, ops)
    end = [evaluate(t, {}, cs, ops) for t in goal[2]]
    need(end[0] != end[1], "collapsed goal")
    extend(n, cs, ops, laws)
    need(set(cs) == set(csig) and set(ops) == set(fsig), "incomplete extension")
    checks = 0
    for eq in (ax[2], *laws):
        used = symbols(eq[0], "const") | symbols(eq[1], "const")
        checks += check_law(n, eq, tuple((c, cs[c]) for c in sorted(used)), tuple(ops.items()))
    return dict(id=row["id"], cnf=digest, model=sha256(packet["certificate"].encode()).hexdigest(),
                table=sha256(text.encode()).hexdigest(), carrier=n, original=original,
                generated=image(cs, ops), equations=len(laws), assignments=checks, goal=end,
                extra=len(csig) + len(fsig) - len(base) - 1)


def audit(root):
    rows = json.loads((root / "inputs/manifest_817.json").read_text())["rows"]
    index = {x["id"]: x for x in rows}
    need(len(index) == len(rows), "duplicate input")
    for path in sorted((root / "finite").glob("*.interp.tptp")):
        pid = path.name.removesuffix(".interp.tptp")
        packet = json.loads((root / "models" / (pid + ".json")).read_text())
        yield factor(index[pid], packet, path.read_text())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("--json", action="store_true")
    args = cli.parse_args()
    facts = list(audit(args.data))
    need(len(facts) == len({x["id"] for x in facts}) == 94, "expected 94 distinct pairs")
    if args.json:
        print(json.dumps(facts, sort_keys=True))
    else:
        print(len(facts), "separated images;", sum(r["extra"] > 0 for r in facts), "expanded signatures")
        print("carrier / original image / expanded image:", Counter(
            (r["carrier"], len(r["original"]), len(r["generated"])) for r in facts))
        print("equations:", sum(r["equations"] for r in facts),
              "assignments incl. source (before sharing):", sum(r["assignments"] for r in facts))
        print("distinct exhaustive checks:", check_law.cache_info())
