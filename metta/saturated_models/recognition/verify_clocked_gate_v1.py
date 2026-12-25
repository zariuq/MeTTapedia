"""Independent executable verifier for the clocked-gate-v1 shared boundary fixture.

Reads the JSON fixture (never consulting `expected` while computing outcomes),
expands numerals and B(g, w) into binary trees, runs deterministic root-only
rewriting, certifies every silent query by an explicit fixed point or cycle,
checks the revision sequence across budgets 0..4, and verifies the concrete
permission-leak failure of the broken reset mutation.

Usage:
    python3 -O -I verify_clocked_gate_v1.py PATH/TO/clocked-gate-v1.json [--json-out OUT.json]
"""

import argparse
import json
import sys
from pathlib import Path

LEAF = "leaf"


def bnum(n: int):
    t = LEAF
    for _ in range(n):
        t = (LEAF, t)
    return t


def box(g, w):
    return ((LEAF, g), w)


def compile_expr(expr, t_val: int):
    """Compile a JSON term/pattern expression with reset parameter `t_val` instantiated."""
    if isinstance(expr, int):
        return ("lit", bnum(expr))
    if isinstance(expr, str):
        if expr == "t":
            return ("lit", bnum(t_val))
        if expr == "w":
            return ("var", "w")
        raise ValueError(f"Unknown atom in expression: {expr!r}")
    if isinstance(expr, list) and len(expr) == 3 and expr[0] == "B":
        g = compile_expr(expr[1], t_val)
        w = compile_expr(expr[2], t_val)
        return ("pair", ("pair", ("lit", LEAF), g), w)
    raise ValueError(f"Unsupported expression: {expr!r}")


def eval_closed(pat):
    tag = pat[0]
    if tag == "lit":
        return pat[1]
    if tag == "pair":
        return (eval_closed(pat[1]), eval_closed(pat[2]))
    raise ValueError(f"Open variable in closed query: {pat!r}")


def match_root(pat, tree, env: dict) -> bool:
    tag = pat[0]
    if tag == "var":
        name = pat[1]
        if name in env:
            return env[name] == tree
        env[name] = tree
        return True
    if tag == "lit":
        return pat[1] == tree
    if tag == "pair":
        if not isinstance(tree, tuple):
            return False
        return match_root(pat[1], tree[0], env) and match_root(pat[2], tree[1], env)
    raise ValueError(f"Bad pattern tag: {tag!r}")


def subst_pat(pat, env: dict):
    tag = pat[0]
    if tag == "var":
        return env[pat[1]]
    if tag == "lit":
        return pat[1]
    if tag == "pair":
        return (subst_pat(pat[1], env), subst_pat(pat[2], env))
    raise ValueError(f"Bad pattern tag: {tag!r}")


def step_deterministic(rules, tree):
    """Return (next_tree, fired_rule_index_or_None). Asserts determinism."""
    hits = []
    for idx, (lhs, rhs) in enumerate(rules):
        env = {}
        if match_root(lhs, tree, env):
            hits.append((idx, subst_pat(rhs, env)))
    if len(hits) > 1:
        raise RuntimeError(f"Nondeterminism: rules {[h[0] for h in hits]} both matched")
    if len(hits) == 1:
        return hits[0][1], hits[0][0]
    return tree, None


def classify_with_certificate(rules, out0, out1, start, max_steps: int = 100):
    """Produce (label, steps_or_cert) purely from rules and start tree."""
    seen = {}
    cur = start
    for step_idx in range(max_steps + 1):
        if cur == out0:
            return "zero", {"kind": "reach", "steps": step_idx, "target": 0}
        if cur == out1:
            return "one", {"kind": "reach", "steps": step_idx, "target": 1}
        if cur in seen:
            first = seen[cur]
            period = step_idx - first
            return "silent", {
                "kind": "cycle",
                "prefix_steps": first,
                "period": period,
            }
        seen[cur] = step_idx
        nxt, fired = step_deterministic(rules, cur)
        if fired is None:
            return "silent", {"kind": "fixed_point", "steps": step_idx}
        cur = nxt
    raise RuntimeError(f"Exceeded max_steps={max_steps} without outcome or cycle")


def observe_bounded(rules, out0, out1, start, budget: int) -> str:
    """Bounded readout up to `budget` rewrite steps (inclusive)."""
    cur = start
    for _ in range(budget):
        if cur == out0:
            return "zero"
        if cur == out1:
            return "one"
        cur, _ = step_deterministic(rules, cur)
    if cur == out0:
        return "zero"
    if cur == out1:
        return "one"
    return "unresolved"


def build_rules(transitions, t_val: int):
    return [(compile_expr(lhs, t_val), compile_expr(rhs, t_val)) for lhs, rhs in transitions]


def build_broken_reset_rules(transitions, t_val: int):
    """Mutate the reset rules B(0,6)->B(t,4), B(0,7)->B(t,5) to retain permission 0."""
    mutated = []
    replaced = 0
    for lhs, rhs in transitions:
        if (
            isinstance(rhs, list)
            and len(rhs) == 3
            and rhs[0] == "B"
            and rhs[1] == "t"
        ):
            mutated.append((compile_expr(lhs, t_val), compile_expr(["B", 0, rhs[2]], t_val)))
            replaced += 1
        else:
            mutated.append((compile_expr(lhs, t_val), compile_expr(rhs, t_val)))
    if replaced != 2:
        raise RuntimeError(f"Expected 2 reset rules to mutate, got {replaced}")
    return mutated


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fixture", type=Path, help="Path to clocked-gate-v1.json")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional JSON receipt output")
    args = ap.parse_args()

    data = json.loads(args.fixture.read_text(encoding="utf-8"))
    if data.get("schema") != "clocked-gate/1":
        raise SystemExit(f"Unexpected schema: {data.get('schema')!r}")

    out0 = bnum(data["outputs"][0])
    out1 = bnum(data["outputs"][1])
    transitions = data["transitions"]
    queries_raw = data["initial"]
    queries = [eval_closed(compile_expr(q, 0)) for q in queries_raw]

    # 1. Producer pass: compute all 27 observations without looking at `expected`.
    produced = []
    for inst in data["instances"]:
        t_val = inst["t"]
        rules = build_rules(transitions, t_val)
        # Verify outputs are terminal (stuck)
        if step_deterministic(rules, out0)[1] is not None:
            raise SystemExit(f"out0 is not stuck at t={t_val}")
        if step_deterministic(rules, out1)[1] is not None:
            raise SystemExit(f"out1 is not stuck at t={t_val}")
        obs_list = []
        for q_raw, q_tree in zip(queries_raw, queries):
            label, cert = classify_with_certificate(rules, out0, out1, q_tree)
            obs_list.append({"query": q_raw, "label": label, "certificate": cert})
        produced.append({"t": t_val, "observations": obs_list})

    # 2. Oracle comparison pass against `expected`.
    mismatches = []
    total_obs = 0
    silent_certified = 0
    for prod_inst, oracle_inst in zip(produced, data["instances"]):
        expected = oracle_inst["expected"]
        if len(prod_inst["observations"]) != len(expected):
            raise SystemExit("Observation count mismatch")
        for obs, exp in zip(prod_inst["observations"], expected):
            total_obs += 1
            if obs["label"] != exp:
                mismatches.append((prod_inst["t"], obs["query"], obs["label"], exp))
            if obs["label"] == "silent":
                if obs["certificate"]["kind"] not in ("fixed_point", "cycle"):
                    raise SystemExit(f"Uncertified silence: {obs}")
                silent_certified += 1

    if mismatches:
        raise SystemExit(f"Oracle mismatches: {mismatches}")

    # Verify specific boundary claims:
    # - B(2,6) takes 4 steps to 8 at t=2
    t2_b26 = produced[0]["observations"][0]
    if not (t2_b26["label"] == "zero" and t2_b26["certificate"] == {"kind": "reach", "steps": 4, "target": 0}):
        raise SystemExit(f"B(2,6) at t=2 did not take 4 steps to 8: {t2_b26}")
    # - B(2,4) still reports 8 at t=1; B(0,6) is silent (fixed point) at t=1; B(0,6) cycles at t=3
    t1_b24 = produced[1]["observations"][2]
    t1_b06 = produced[1]["observations"][3]
    t3_b06 = produced[2]["observations"][3]
    if t1_b24["label"] != "zero":
        raise SystemExit(f"B(2,4) at t=1 expected zero: {t1_b24}")
    if not (t1_b06["label"] == "silent" and t1_b06["certificate"]["kind"] == "fixed_point"):
        raise SystemExit(f"B(0,6) at t=1 expected fixed_point silence: {t1_b06}")
    if not (t3_b06["label"] == "silent" and t3_b06["certificate"] == {"kind": "cycle", "prefix_steps": 1, "period": 2}):
        raise SystemExit(f"B(0,6) at t=3 expected 2-cycle silence: {t3_b06}")
    # - Index 0 as a tree is silent (not output zero) in all three instances
    for prod_inst in produced:
        if prod_inst["observations"][8]["label"] != "silent":
            raise SystemExit(f"Query 0 was not silent at t={prod_inst['t']}")

    # 3. Revision sequence 2 -> 1 -> 3 -> 2 on B(2,6) at budgets 0..4
    rev = data["revision"]
    rev_start = eval_closed(compile_expr(rev["initial"], 0))
    rev_table = []
    for t_val in rev["reset_values"]:
        rules = build_rules(transitions, t_val)
        row = {str(b): observe_bounded(rules, out0, out1, rev_start, b) for b in rev["budgets"]}
        rev_table.append({"t": t_val, "budgets": row})
    # Verify exact revision semantics: at budget 4, 2->zero, 1->unresolved, 3->unresolved, 2->zero
    expected_b4 = ["zero", "unresolved", "unresolved", "zero"]
    actual_b4 = [r["budgets"]["4"] for r in rev_table]
    if actual_b4 != expected_b4:
        raise SystemExit(f"Revision budget-4 mismatch: got {actual_b4}, expected {expected_b4}")

    # 4. Broken reset mutation (retaining permission 0 instead of resetting to t)
    broken_results = {}
    for t_val in (1, 3):
        broken_rules = build_broken_reset_rules(transitions, t_val)
        b26_lbl, b26_cert = classify_with_certificate(broken_rules, out0, out1, queries[0])
        b06_lbl, b06_cert = classify_with_certificate(broken_rules, out0, out1, queries[3])
        if b26_lbl != "zero" or b06_lbl != "zero":
            raise SystemExit(f"Broken reset mutation failed to leak at t={t_val}: {(b26_lbl, b06_lbl)}")
        broken_results[str(t_val)] = {
            "B(2,6)": {"label": b26_lbl, "certificate": b26_cert},
            "B(0,6)": {"label": b06_lbl, "certificate": b06_cert},
        }

    summary = {
        "schema": "clocked-gate-v1-verification/1",
        "observations_verified": total_obs,
        "silent_certified": silent_certified,
        "instances": produced,
        "revision": rev_table,
        "broken_reset_leak": broken_results,
    }
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(
        f"clocked-gate-v1 verified: {total_obs}/27 observations match, "
        f"{silent_certified}/{silent_certified} silent states certified (fixed-point/cycle), "
        f"revision 2->1->3->2 budgets 0..4 pass, broken-reset leaks confirmed at t=1,3"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
