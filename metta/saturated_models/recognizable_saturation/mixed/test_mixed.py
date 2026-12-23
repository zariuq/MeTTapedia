"""Change the theory, the claim or the evidence and compare the outcome with the expected one.

    test_mixed.py        (also with python3 -O; no solver is needed)
"""
import copy
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
from check import HERE, settle, translate
from exact import Refused, read_expr

DATA = json.loads((HERE / "claims.json").read_text())
EVIDENCE = json.loads((HERE / "evidence.json").read_text())
CLAIM = {c["name"]: c for c in DATA["claims"]}
MACHINE = (HERE / DATA["theories"]["machine without dist"]["file"]).read_text().split("\n")
done, wrong = 0, []


def outcome(claim, item, **theories):
    data = copy.deepcopy(DATA)
    data["theories"] |= theories
    try:
        return settle(data, claim, item)
    except Refused as e:
        return f"REFUSED: {e}"


def expect(name, got, want):
    global done
    done += 1
    if want not in got:
        wrong.append(f"{name}: {got!r}, expected {want!r}")


def item(claim, kind):
    return copy.deepcopy(next(i for i in EVIDENCE[claim] if i["kind"] == kind))


def machine(old, new):
    """The clauses of the machine with one of them rewritten."""
    out = [l.replace(old, new) for l in MACHINE]
    assert_changed(out != MACHINE, old)
    return [l for l in out if l.strip()]


def assert_changed(ok, what):
    if not ok:
        raise SystemExit(f"test: {what!r} does not occur")


def certificate(proof, change):
    """Edit the certificate as nested tuples."""
    e = read_expr(proof["certificate"])
    new = change(e)
    assert_changed(new != e, "the part to change")
    return proof | {"certificate": check.show_expr(new)}


def rewrite(e, rule):
    """Apply a rule to the first node, outermost first, where it gives something."""
    hit = False

    def go(x):
        nonlocal hit
        if hit or type(x) is not tuple:
            return x
        y = rule(x)
        if y is not None:
            hit = True
            return y
        return tuple(map(go, x))
    return go(e)


# ------------------------------------------------------------ outcomes as recorded
WANT = {
    "outputs differ": ["established (uses run0, c1, c2)"], "one clock each": ["established (uses c1, c2)"],
    "accepted pair": ["established"], "rejected pair": ["established"], "bc": ["refuted"],
    "bac": ["open: superposition ended with saturated", "refuted"],
    "bac, finite": ["open: shown for models with 2 elements only", "established (uses gf, ab)"],
    "bac, normal forms": ["refuted"], "bac, swap": ["established"], "bc, swap": ["refuted"], "bac without gf": ["refuted"]}
for n in range(1, 5):
    WANT[f"bac, {n} elements" if n > 1 else "bac, 1 element"] = ["established", "established"]
for name, claim in CLAIM.items():
    expect(name, str(len(EVIDENCE[name])), str(len(WANT[name])))
    for i, w in zip(EVIDENCE[name], WANT[name]):
        expect(f"recorded: {name}", outcome(claim, i), w)

# ------------------------------------------------------------ the theory changes
c, d = CLAIM["outputs differ"], item("outputs differ", "derivation")
MD = "machine without dist"
expect("the clauses in another order", outcome(c, d, **{MD: list(reversed([l for l in MACHINE if l.strip()]))}), "established")
expect("a clause changed that the proof does not use", outcome(c, d, **{MD: machine("run(T,h0) = h0", "run(T,h0) = run(T,h0)")}), "established")
expect("an unused clause withdrawn", outcome(c, d, **{MD: [l for l in machine("st0,axiom", "withdrawn,axiom") if "withdrawn" not in l]}), "established")
expect("a used clause changed", outcome(c, d, **{MD: machine("run(z,C) = C", "run(z,C) = z")}), "REFUSED: last part: step")
expect("a used clause withdrawn", outcome(c, d, **{MD: [l for l in machine("(c2,axiom", "(withdrawn,axiom") if "withdrawn" not in l]}), "no clause c2")
expect("a used clause renamed", outcome(c, d, **{MD: machine("(c2,axiom", "(exit1,axiom")}), "no clause c2")
expect("the same, translated", outcome(c, translate(d, {"c2": "exit1"}, {}), **{MD: machine("(c2,axiom", "(exit1,axiom")}), "established (uses run0, c1, exit1)")
renamed = [re.sub(r"\bh1\b", "stop", l) for l in MACHINE if l.strip()]
stop = c | {"statement": "h0 != stop"}
expect("a symbol renamed", outcome(stop, d, **{MD: renamed}), "REFUSED")
expect("the same, translated", outcome(stop, translate(d, {}, {"h1": "stop"}), **{MD: renamed}), "established")
expect("translated by a map that merges two symbols", outcome(stop, translate(d, {}, {"h1": "h0"}), **{MD: renamed}), "REFUSED")
expect("translated, but the theory did not change", outcome(c, translate(d, {}, {"h1": "stop"})), "REFUSED")
expect("a second clause with the same name", outcome(c, d, **{MD: [l for l in MACHINE if l.strip()] + ["cnf(c1, axiom, h0 = h0)."]}), "clause name used twice")

F, B = CLAIM["bac, finite"], item("bac, finite", "derivation")
expect("no left inverse any more", outcome(F, B, exchange=DATA["theories"]["exchange without gf"]), "no clause gf")
expect("the inverse equation weakened", outcome(F, B, exchange=["cnf(gf, axiom, g(f(X)) = f(X)).", DATA["theories"]["exchange"][1]]), "not of the form F(G(X)) = X")
expect("a clause added", outcome(F, B, exchange=[*DATA["theories"]["exchange"], "cnf(more, axiom, a(c) = c)."]), "established")
for service in ("sat", "asp"):
    s2 = next(i for i in EVIDENCE["bac, 2 elements"] if i["service"] == service)
    expect(f"exact size, {service}: law withdrawn", outcome(CLAIM["bac, 2 elements"], s2, exchange=DATA["theories"]["exchange without gf"]), "REFUSED")
    expect(f"exact size, {service}: symbol renamed", outcome(CLAIM["bac, 2 elements"], s2, exchange=[t.replace("a(b(", "e(b(") for t in DATA["theories"]["exchange"]]), "REFUSED")
    expect(f"exact size, {service}: size changed", outcome(CLAIM["bac, 3 elements"], s2 | {"size": 3}), "REFUSED")
    expect(f"exact size, {service}: used for another size", outcome(CLAIM["bac, 3 elements"], s2), "open: shown for models with 2 elements only")
    expect(f"exact size, {service}: used for all finite models", outcome(F, s2), "open: shown for models with 2 elements only")
    expect(f"exact size, {service}: other statement", outcome(CLAIM["bac, 2 elements"] | {"statement": "b(c) = c"}, s2), "REFUSED")

# ------------------------------------------------------------ the claim changes
expect("another statement of the same form", outcome(F | {"statement": "b(c) = c"}, B), "REFUSED: last part")
expect("the finite argument used for all models", outcome(F | {"in": "every model"}, B), "open: shown for every finite model only")
expect("the finite argument used for one size", outcome(CLAIM["bac, 3 elements"], B), "established")
expect("all models include the finite ones", outcome(c | {"in": "every finite model"}, d), "established")
t = item("bc", "table")
expect("the table for another statement", outcome(CLAIM["bc"] | {"statement": "b(a(c)) = c"}, t), "open: holds in this table with 2 elements")
expect("the table for another size", outcome(CLAIM["bc"] | {"in": "every model with 3 elements"}, t), "open: fails in a table with 2 elements")
expect("a table that breaks a law", outcome(CLAIM["bc"], {"kind": "table", "table": t["table"] | {"fns": t["table"]["fns"] | {"g": [0, 0]}}}), "the table fails gf")
expect("a table without one symbol", outcome(CLAIM["bc"], {"kind": "table", "table": {"size": 2, "fns": {k: v for k, v in t["table"]["fns"].items() if k != "g"}}}), "symbols ['g'] do not match")
expect("a table with an extra symbol", outcome(CLAIM["bac without gf"], t), "symbols ['g'] do not match")
expect("a table with an entry True", outcome(CLAIM["bc"], {"kind": "table", "table": t["table"] | {"fns": t["table"]["fns"] | {"c": True}}}), "bad value")
expect("normal forms and finite models", outcome(F, {"kind": "normal forms"}), "open: the normal-form algebra need not be finite")
expect("normal forms of a growing rule", outcome(CLAIM["bac"], {"kind": "normal forms"}, exchange=["cnf(gf, axiom, g(X) = f(g(X)))."]), "the right side is not smaller")
expect("normal forms with a critical pair", outcome(CLAIM["bac"], {"kind": "normal forms"}, exchange=[*DATA["theories"]["exchange"], "cnf(bf, axiom, b(f(X)) = X)."]), "critical pair")
expect("a search that found nothing", outcome(CLAIM["bac"], {"kind": "attempt", "service": "superposition", "outcome": "out-of-fuel"}), "open")
expect("unknown evidence", outcome(CLAIM["bac"], {"kind": "vote"}), "unsupported evidence vote")
expect("unknown service", outcome(CLAIM["bac, 2 elements"], EVIDENCE["bac, 2 elements"][0] | {"service": "oracle"}), "unsupported service oracle")

# ------------------------------------------------------------ the derivation changes
expect("inversion of a lemma that is not there", outcome(F, B | {"steps": [B["steps"][0], B["steps"][2]]}), "REFUSED: part 1: no clause part1")
expect("the lemma without the inversion", outcome(F, B | {"steps": B["steps"][1:]}), "REFUSED: part 0: no clause part0")
expect("inversion of the wrong clause", outcome(F, B | {"steps": [{"invert": "ab"}, *B["steps"][1:]]}), "not of the form F(G(X)) = X")
expect("another lemma with the same proof", outcome(F, B | {"steps": [B["steps"][0], B["steps"][1] | {"lemma": "b(a(X)) = X"}, B["steps"][2]]}), "REFUSED: part 1")
for name, change, why in (
        ("one clause fewer", lambda p: p | {"from": p["from"][1:]}, "REFUSED: last part"),
        ("a clause twice", lambda p: p | {"from": [*p["from"], p["from"][0]]}, "a clause is named twice"),
        ("two clauses exchanged", lambda p: p | {"from": [p["from"][1], p["from"][0], *p["from"][2:]]}, "REFUSED: last part")):
    expect(name, outcome(c, d | {"proof": change(d["proof"])}), why)


def head(tag, f):
    return lambda e: rewrite(e, lambda x: f(x) if x and x[0] == tag else None)


STEPS = "fo-proof:steps-cons"
for name, change, why in (
        ("the first step missing", head(STEPS, lambda x: x[2]), "wrong number"),
        ("no steps", lambda e: (*e[:2], ("fo-proof:steps-nil",), e[3]), "no clause derived"),
        ("the last clause is an input", lambda e: (*e[:3], ("fo-proof:input-clause", ("fo-resolution:occurrence", e[1], 0))), "the last clause is not empty"),
        ("another parent, the same conclusion", lambda e: rewrite(e, lambda x: ("fo-resolution:occurrence", x[1], x[2] + 1)
                                                                  if x and x[0] == "fo-resolution:occurrence" else None), "REFUSED: last part: step 0"),
        ("another literal", head("fo-proof:parent", lambda x: (*x[:2], x[2] + 1, x[3])), "no such literal"),
        ("the other direction", head("fo-proof:left-to-right", lambda x: ("fo-proof:right-to-left",)), "REFUSED: last part: step 0"),
        ("another position", head("fo-proof:position-cons", lambda x: (x[0], x[1] + 1, x[2])), "REFUSED: last part: step 0"),
        ("a variable without a value", head("fo-proof:bindings-cons", lambda x: x[2]), "exactly the variables of the parent"),
        ("another conclusion", head("fo-resolution:literal-positive", lambda x: ("fo-resolution:literal-negative", x[1])), "the conclusion is not the one stated"),
        ("an input of another file", lambda e: (e[0], '"0"', *e[2:]), "an input of another file"),
        ("an unknown rule", head("fo-proof:superposition", lambda x: ("fo-proof:magic", *x[1:])), "unknown rule magic")):
    expect(name, outcome(c, d | {"proof": certificate(d["proof"], change)}), why)

print(f"{done} checks, {len(wrong)} wrong" + (", without assert" if not __debug__ else ""))
for w in wrong:
    print("  ", w)
sys.exit(1 if wrong else 0)
