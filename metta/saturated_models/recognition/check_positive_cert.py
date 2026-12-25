"""Independent Relay-compatible replay checker for PartitionWitness certificates.

No discovery logic is imported or executed. Given a serialized `(system, witness_wire)`
JSON bundle, decodes the `List Nat` wire representation of a finite bottom-up tree
automaton partition witness, checks well-formedness, checks `sepBool(out0) == True`
and `sepBool(out1) == False`, checks step-invariance across every rewrite rule under
arbitrary root substitutions, evaluates sample queries, and optionally runs a self-contained
mutation suite verifying that invalid witnesses are rejected.

Usage:
    python3 -O -I check_positive_cert.py BUNDLE.json [--mutations]
"""

import argparse
import copy
import json
import sys
from pathlib import Path


def decode_wire(wire: list):
    """Decode `[states, leafState, *pairTable, *in0]` into a well-formed witness or None."""
    if not isinstance(wire, list) or len(wire) < 2:
        return None
    if not all(type(x) is int and x >= 0 for x in wire):
        return None
    m, leaf = wire[0], wire[1]
    rest = wire[2:]
    if m <= 0 or leaf >= m or len(rest) != m * m + m:
        return None
    pt = rest[: m * m]
    in0_raw = rest[m * m :]
    if any(s >= m for s in pt):
        return None
    in0 = [x != 0 for x in in0_raw]
    return {"states": m, "leaf": leaf, "pair_table": pt, "in0": in0}


def step_table(w, a: int, b: int) -> int:
    return w["pair_table"][a * w["states"] + b]


def eval_tree(w, tree) -> int:
    if tree == "leaf":
        return w["leaf"]
    if isinstance(tree, list) and len(tree) == 3 and tree[0] == "pair":
        return step_table(w, eval_tree(w, tree[1]), eval_tree(w, tree[2]))
    raise ValueError(f"Malformed closed tree: {tree!r}")


def sep_bool(w, tree) -> bool:
    return w["in0"][eval_tree(w, tree)]


def eval_pat(w, env: dict, pat) -> int:
    if pat == "leaf":
        return w["leaf"]
    if isinstance(pat, list) and len(pat) == 2 and pat[0] == "var":
        return env[pat[1]]
    if isinstance(pat, list) and len(pat) == 3 and pat[0] == "pair":
        return step_table(w, eval_pat(w, env, pat[1]), eval_pat(w, env, pat[2]))
    raise ValueError(f"Malformed pattern: {pat!r}")


def reach_states(w, pat) -> set:
    if pat == "leaf":
        return {w["leaf"]}
    if isinstance(pat, list) and len(pat) == 2 and pat[0] == "var":
        return set(range(w["states"]))
    if isinstance(pat, list) and len(pat) == 3 and pat[0] == "pair":
        sa = reach_states(w, pat[1])
        sb = reach_states(w, pat[2])
        return {step_table(w, a, b) for a in sa for b in sb}
    raise ValueError(f"Malformed pattern: {pat!r}")


def vars_of(pat) -> list:
    if pat == "leaf":
        return []
    if isinstance(pat, list) and len(pat) == 2 and pat[0] == "var":
        return [pat[1]]
    if isinstance(pat, list) and len(pat) == 3 and pat[0] == "pair":
        return vars_of(pat[1]) + vars_of(pat[2])
    raise ValueError(f"Malformed pattern: {pat!r}")


def check_all_assign(w, lhs, rhs, vs: list, env: dict) -> bool:
    if not vs:
        return w["in0"][eval_pat(w, env, lhs)] == w["in0"][eval_pat(w, env, rhs)]
    v, rest = vs[0], vs[1:]
    for s in range(w["states"]):
        env[v] = s
        if not check_all_assign(w, lhs, rhs, rest, env):
            return False
    return True


def certify_rule(w, lhs, rhs) -> bool:
    sl = reach_states(w, lhs)
    sr = reach_states(w, rhs)
    if all(not w["in0"][s] for s in sl) and all(not w["in0"][s] for s in sr):
        return True
    if all(w["in0"][s] for s in sl) and all(w["in0"][s] for s in sr):
        return True
    vs = list(dict.fromkeys(vars_of(lhs) + vars_of(rhs)))
    return check_all_assign(w, lhs, rhs, vs, {})


def verify_entry(entry: dict) -> tuple:
    """Return (accepted: bool, reason: str)."""
    try:
        return check_entry(entry)
    except (TypeError, KeyError, ValueError, RecursionError) as err:
        return False, f"malformed input: {err}"


def check_entry(entry: dict) -> tuple:
    w = decode_wire(entry["witness_wire"])
    if w is None:
        return False, "malformed witness wire"
    if type(entry["states"]) is not int or entry["states"] != w["states"]:
        return False, "state count mismatch"
    sys_obj = entry["system"]
    rules = sys_obj["rules"]
    if not isinstance(rules, list) or type(entry["rule_count"]) is not int or len(rules) != entry["rule_count"]:
        return False, "rule count mismatch"
    if not sep_bool(w, sys_obj["out0"]):
        return False, "sepBool(out0) is False"
    if sep_bool(w, sys_obj["out1"]):
        return False, "sepBool(out1) is True"
    for idx, rule in enumerate(rules):
        if not isinstance(rule, list) or len(rule) != 2:
            return False, f"malformed rule {idx}"
        if any(type(v) is not int or v < 0 for pat in rule for v in vars_of(pat)):
            return False, f"invalid variable in rule {idx}"
        if not certify_rule(w, rule[0], rule[1]):
            return False, f"rule {idx} violates partition invariance"
    for q in entry.get("queries", []):
        got = sep_bool(w, q["tree"])
        if got is not q["expected"]:
            return False, f"query {q.get('name', '?')} gave {got}, expected {q['expected']}"
    return True, f"accepted ({w['states']} states, {len(sys_obj['rules'])} rules)"


def run_mutations(bundle: dict) -> list:
    """Verify surgical mutations on accepted entries are rejected for the expected reason."""
    accepted = [e for e in bundle["entries"] if e["expect_accept"]]
    if not accepted:
        raise RuntimeError("No accepted entries available for mutation tests")
    base = accepted[0]
    results = []

    # 1. Truncated wire
    m1 = copy.deepcopy(base)
    m1["witness_wire"] = m1["witness_wire"][:-1]
    ok, why = verify_entry(m1)
    if ok:
        raise RuntimeError("Mutation truncated_wire unexpectedly accepted")
    results.append(("truncated_wire", why))

    # 2. Out-of-range transition entry
    m2 = copy.deepcopy(base)
    m2["witness_wire"][2] = m2["witness_wire"][0]
    ok, why = verify_entry(m2)
    if ok:
        raise RuntimeError("Mutation oob_state unexpectedly accepted")
    results.append(("oob_state", why))

    # 3. Flip out0 acceptance bit
    m3 = copy.deepcopy(base)
    wit3 = decode_wire(m3["witness_wire"])
    s0 = eval_tree(wit3, m3["system"]["out0"])
    m3["witness_wire"][2 + wit3["states"] * wit3["states"] + s0] = 0
    ok, why = verify_entry(m3)
    if ok:
        raise RuntimeError("Mutation flip_out0 unexpectedly accepted")
    results.append(("flip_out0", why))

    # 4. Flip out1 acceptance bit
    m4 = copy.deepcopy(base)
    wit4 = decode_wire(m4["witness_wire"])
    s1 = eval_tree(wit4, m4["system"]["out1"])
    m4["witness_wire"][2 + wit4["states"] * wit4["states"] + s1] = 1
    ok, why = verify_entry(m4)
    if ok:
        raise RuntimeError("Mutation flip_out1 unexpectedly accepted")
    results.append(("flip_out1", why))

    # 5. Break rule invariance by injecting a rule mapping out0 -> out1
    m5 = copy.deepcopy(base)
    m5["system"]["rules"] = list(m5["system"]["rules"]) + [[m5["system"]["out0"], m5["system"]["out1"]]]
    m5["rule_count"] += 1
    ok, why = verify_entry(m5)
    if ok:
        raise RuntimeError("Mutation break_rule_invariance unexpectedly accepted")
    results.append(("break_rule_invariance", why))

    for label, change, reason in [
        ("boolean_index", lambda e: e["witness_wire"].__setitem__(1, False), "malformed witness wire"),
        ("removed_rules", lambda e: e["system"].update(rules=[]), "rule count mismatch"),
        ("forged_count", lambda e: e.update(states=True), "state count mismatch"),
        ("extra_side", lambda e: e["system"]["rules"][0].append("leaf"), "malformed rule 0"),
    ]:
        altered = copy.deepcopy(base)
        change(altered)
        if verify_entry(altered) != (False, reason):
            raise RuntimeError(f"Missed or misdiagnosed mutation: {label}")
        results.append((label, reason))
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("bundle", type=Path, help="Path to positive_witnesses.json")
    ap.add_argument("--mutations", action="store_true", help="Also run surgical witness mutations")
    args = ap.parse_args()

    bundle = json.loads(args.bundle.read_text(encoding="utf-8"))
    if bundle.get("schema") != "partition-witness-bundle/1":
        raise SystemExit(f"Unexpected schema: {bundle.get('schema')!r}")

    names = [e["name"] for e in bundle["entries"]]
    if not names or len(set(names)) != len(names):
        raise SystemExit("Empty or duplicate witness list")
    passed = 0
    for entry in bundle["entries"]:
        ok, why = verify_entry(entry)
        if ok is not entry["expect_accept"]:
            raise SystemExit(
                f"Entry {entry['name']!r}: got accept={ok} ({why}), expected {entry['expect_accept']}"
            )
        passed += 1

    mut_msg = ""
    if args.mutations:
        muts = run_mutations(bundle)
        mut_msg = f", {len(muts)}/{len(muts)} mutations rejected"

    print(f"positive witnesses checked: {passed}/{len(bundle['entries'])} match expected polarity{mut_msg}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
