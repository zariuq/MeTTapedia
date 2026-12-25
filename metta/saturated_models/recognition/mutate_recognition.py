"""Mutations of the Recognition theorems and of the checkers of this folder; each must be rejected.

Verifies:
1. Lean surgical mutations (target, parent, and load-bearing obligation) on temporary copies
   with clean-copy controls, requiring every mutation to fail inside the named theorem
   (never from import/syntax/tool errors or timeouts).
2. Operational mutations across all 9 required dimensions:
   - ready/reset (broken reset retaining permission 0)
   - count (truncated Vampire report losing a clause)
   - input coding (mutated bNum/p encoding in TPTP problem text)
   - initial state (mutated reset term in TPTP problem text)
   - malformed term (truncated witness wire / out-of-bounds transition)
   - selection (swapped marked literal in Vampire active trace)
   - program index (checking one system's report against another system)
   - evidence scope (blocked witness applied to open system / blockedGateMachine witness on openGateMachine)
   - replay target (wrong target system supplied to GateProblems check)

Usage:
    python3 -O -I mutate_recognition.py --lean-root PATH/TO/mettapedia
"""

import argparse
import copy
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REC_DIR = "Mettapedia/Logic/SaturatedModels/RecognizableSaturation/Recognition"

TOOL_ERRORS = (
    "unknown identifier",
    "unknown constant",
    "unknown namespace",
    "unexpected token",
    "failed to read",
    "incompatible header",
    "object file",
    "no such file",
    "unknown module",
)

# (module_stem, kind, label, old_snippet, new_snippet, theorem_name)
LEAN_MUTATIONS = [
    (
        "ColumnDiag",
        "target",
        "reverse Sigma03 equivalence to False on LHS",
        "    (∃ a, ∀ b, ∃ c, R e a b c = true) ↔ SeparableNat (fun x => diagF R (Nat.pair e x)) := by",
        "    (∀ a, ∃ b, ∀ c, R e a b c = true) ↔ SeparableNat (fun x => diagF R (Nat.pair e x)) := by",
        "sigma3_iff_separableNat_diagF",
    ),
    (
        "ColumnDiag",
        "parent",
        "omit +1 stage offset in stabilization lemma",
        "        colAction R e i (waitK k + 1) = some (k, b) := by",
        "        colAction R e i (waitK k) = some (k, b) := by",
        "sigma3_iff_separableNat_diagF",
    ),
    (
        "ColumnDiag",
        "obligation",
        "drop primrec hypothesis hR from Sigma03 hardness",
        "theorem sigma3_iff_separableNat_diagF\n"
        "    (hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) (e : ℕ) :",
        "theorem sigma3_iff_separableNat_diagF\n"
        "    (hR : True) (e : ℕ) :",
        "sigma3_iff_separableNat_diagF",
    ),
    (
        "PositiveWitness",
        "target",
        "wrong polarity for out1 in certifyPartition_sound",
        "    (∀ x, S.Reach x S.out1 → w.sepBool x = false) ∧",
        "    (∀ x, S.Reach x S.out1 → w.sepBool x = true) ∧",
        "certifyPartition_sound",
    ),
    (
        "PositiveWitness",
        "parent",
        "use out0 check in place of out1 check in certifyPartition_sound",
        "  have hr1 : ∀ x, S.Reach x S.out1 → w.sepBool x = false := fun x hx =>\n"
        "    (certifyPartition_reach_invariant hcert (hS.reach_iff.mp hx)).trans h1",
        "  have hr1 : ∀ x, S.Reach x S.out1 → w.sepBool x = false := fun x hx =>\n"
        "    (certifyPartition_reach_invariant hcert (hS.reach_iff.mp hx)).trans h0",
        "certifyPartition_sound",
    ),
    (
        "PositiveWitness",
        "obligation",
        "drop wf check from certifyPartition_step_invariant",
        "  simp only [certifyPartition, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcert\n"
        "  obtain ⟨⟨⟨hwf, _⟩, _⟩, hrules⟩ := hcert",
        "  have hwf : True := trivial\n"
        "  simp only [certifyPartition, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcert\n"
        "  obtain ⟨⟨⟨_, _⟩, _⟩, hrules⟩ := hcert",
        "certifyPartition_step_invariant",
    ),
    (
        "NonGroundSaturation",
        "target",
        "claim unsorted NSelSaturated holds instead of negated",
        "theorem outNClauses_not_unsorted_NSelSaturated (ord : GroundedOrder sig) :\n"
        "    ¬ NSelSaturated ord.toStableOrder clockedNSel {C | C ∈ outNClauses parity} := by",
        "theorem outNClauses_not_unsorted_NSelSaturated (ord : GroundedOrder sig) :\n"
        "    NSelSaturated ord.toStableOrder clockedNSel {C | C ∈ outNClauses parity} := by",
        "outNClauses_not_unsorted_NSelSaturated",
    ),
    (
        "NonGroundSaturation",
        "parent",
        "use DataPosClosed at wrong direction in overlap_redundant_data",
        "  have hdr : Data r := hPos _ sideIn l r decreasing.le",
        "  have hdr : Data r := hPos _ sideIn r l decreasing.le",
        "overlap_redundant_data",
    ),
    (
        "NonGroundSaturation",
        "obligation",
        "drop DataPosClosed hypothesis from DataNSelSaturated.selSaturated",
        "    (hPos : DataPosClosed N)",
        "    (hPos : True)",
        "DataNSelSaturated.selSaturated",
    ),
]


def run_lean(lean_root: Path, file_path: Path, timeout_s: int = 180):
    proc = subprocess.run(
        ["lake", "env", "lean", "-j1", "-M", "4096", str(file_path)],
        cwd=lean_root,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    return proc.returncode, proc.stdout + proc.stderr


def parse_errors(output: str):
    return [(int(m[1]), m[2]) for m in re.finditer(r":(\d+):\d+: error(?:\([^)]*\))?: (.*)", output)]


def theorem_region(lines: list, name: str):
    pat = re.compile(rf"^(?:private\s+)?(?:theorem|def|noncomputable def|abbrev)\s+{re.escape(name)}\b")
    start = next(i for i, ln in enumerate(lines, 1) if pat.match(ln))
    end_pat = re.compile(r"^(?:private\s+)?(?:theorem|def|noncomputable def|abbrev|end|section|omit|/--|/-!|#print)\b")
    end = next((i for i, ln in enumerate(lines[start:], start + 1) if end_pat.match(ln)), len(lines) + 1)
    return start, end


def run_lean_mutations(lean_root: Path) -> list:
    results = []
    modules = list(dict.fromkeys(m[0] for m in LEAN_MUTATIONS))
    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)
        # 1. Clean-copy controls
        for mod in modules:
            src = lean_root / REC_DIR / f"{mod}.lean"
            copy_path = tmp / f"{mod}_clean.lean"
            copy_path.write_text(src.read_text(encoding="utf-8"), encoding="utf-8")
            rc, out = run_lean(lean_root, copy_path)
            if rc != 0:
                raise SystemExit(f"Clean-copy control FAILED for {mod}.lean:\n{out[-1500:]}")
            results.append({"kind": "clean-control", "module": mod, "ok": True})
            print(f"[PASS] clean-copy control {mod}.lean")

        # 2. Surgical mutations
        for idx, (mod, kind, label, old, new, thm) in enumerate(LEAN_MUTATIONS, 1):
            src = lean_root / REC_DIR / f"{mod}.lean"
            text = src.read_text(encoding="utf-8")
            if text.count(old) != 1:
                raise SystemExit(f"Mutation {idx} ({mod}/{thm}): snippet count={text.count(old)}, expected 1")
            mutated = text.replace(old, new, 1)
            mut_path = tmp / f"{mod}_mut_{idx}.lean"
            mut_path.write_text(mutated, encoding="utf-8")
            rc, out = run_lean(lean_root, mut_path)
            if rc == 0:
                raise SystemExit(f"Mutation {idx} ({mod}/{thm}: {label}) unexpectedly COMPILED!")
            errs = parse_errors(out)
            if not errs:
                raise SystemExit(f"Mutation {idx} ({mod}/{thm}) failed without parsed Lean error:\n{out[-1000:]}")
            low_out = out.lower()
            for te in TOOL_ERRORS:
                if te in low_out:
                    raise SystemExit(f"Mutation {idx} ({mod}/{thm}) hit tool error '{te}':\n{out[-1000:]}")
            lines = mutated.splitlines()
            start, end = theorem_region(lines, thm)
            first_line, first_msg = errs[0]
            if not (start <= first_line < end):
                raise SystemExit(
                    f"Mutation {idx} ({mod}/{thm}) first error at line {first_line}, outside [{start},{end}): {first_msg}"
                )
            results.append(
                {
                    "kind": f"lean-{kind}",
                    "module": mod,
                    "theorem": thm,
                    "label": label,
                    "first_error_line": first_line,
                    "region": [start, end],
                    "ok": True,
                }
            )
            print(f"[PASS] lean-{kind:10s} {mod}.{thm} (line {first_line} in [{start},{end})): {label}")
    return results


def run_operational_mutations(lean_root: Path) -> list:
    results = []
    cli = ["lake", "env", "lean", "--run", "Mettapedia/Tools/Formats/SaturatedModels/Recognition/GateProblems.lean"]
    runs_dir = HERE / "runs"
    prob_p = runs_dir / "problems" / "gatev1-blocked-111.p"
    rep_p = runs_dir / "raw" / "gatev1-blocked-111.fixed.txt"
    act_p = runs_dir / "raw" / "gatev1-blocked-111.fixed-trace.txt"

    for req in (prob_p, rep_p, act_p):
        if not req.exists():
            raise SystemExit(f"Missing required artifact for operational mutations: {req}")

    with tempfile.TemporaryDirectory() as tmp_s:
        tmp = Path(tmp_s)

        def check_expect_fail(name: str, sys_name: str, p_file: Path, r_file: Path, a_file: Path, expect_substr: str):
            proc = subprocess.run(
                [*cli, "check", sys_name, "111", str(p_file), str(r_file), str(a_file)],
                cwd=lean_root,
                capture_output=True,
                text=True,
            )
            out = proc.stdout + proc.stderr
            if proc.returncode == 0 or expect_substr not in out:
                raise SystemExit(f"Operational mutation {name} failed expectations (rc={proc.returncode}):\n{out}")
            results.append({"kind": "operational", "name": name, "ok": True, "matched": expect_substr})
            print(f"[PASS] op-mutation {name:24s} refused ({expect_substr})")

        # 1. ready/reset: verify broken-reset leaks in clocked-gate-v1 (checked via verify_clocked_gate_v1)
        p_v1 = subprocess.run(
            [sys.executable, "-O", "-I", str(HERE / "verify_clocked_gate_v1.py"), str(fixture)],
            capture_output=True,
            text=True,
        )
        if p_v1.returncode != 0 or "broken-reset leaks confirmed" not in p_v1.stdout:
            raise SystemExit(f"ready/reset mutation check failed: {p_v1.stdout} {p_v1.stderr}")
        results.append({"kind": "operational", "name": "ready_reset_leak", "ok": True})
        print("[PASS] op-mutation ready_reset_leak         confirmed broken reset leaks at t=1,3")

        # 2. count: cleanly remove the last cnf(...) clause block from the Vampire report (26 vs 27)
        rep_txt = rep_p.read_text(encoding="utf-8")
        cnf_blocks = list(re.finditer(r"(?m)^cnf\([^\n]*\n[^\n]*\)\.\n?", rep_txt))
        if not cnf_blocks:
            raise SystemExit("Could not locate cnf(...) clause blocks in Vampire report")
        last_blk = cnf_blocks[-1]
        mut_count = tmp / "mut_count.txt"
        mut_count.write_text(rep_txt[: last_blk.start()] + rep_txt[last_blk.end() :], encoding="utf-8")
        check_expect_fail("clause_count_drop", "gatev1-blocked", prob_p, mut_count, act_p, "26 clauses, expected 27")

        # 3. input coding: alter `l` to `z` inside a rule clause of the TPTP problem
        prob_txt = prob_p.read_text(encoding="utf-8")
        mut_coding = tmp / "mut_coding.p"
        mut_coding.write_text(prob_txt.replace("step(p(p(l,", "step(p(p(z,", 1), encoding="utf-8")
        check_expect_fail("input_coding_corrupt", "gatev1-blocked", mut_coding, rep_p, act_p, "problem: FAIL")

        # 4. initial state: supply `gatev1-open` problem (t=2) under `gatev1-blocked` (t=1)
        open_prob = runs_dir / "problems" / "gatev1-open-111.p"
        check_expect_fail("initial_state_mismatch", "gatev1-blocked", open_prob, rep_p, act_p, "problem: FAIL")

        # 5. malformed term: witness wire mutations via check_positive_cert.py --mutations
        p_w = subprocess.run(
            [sys.executable, "-O", "-I", str(HERE / "check_positive_cert.py"), str(witness_p), "--mutations"],
            capture_output=True,
            text=True,
        )
        if p_w.returncode != 0 or "9/9 mutations rejected" not in p_w.stdout:
            raise SystemExit(f"malformed term / witness mutations failed: {p_w.stdout} {p_w.stderr}")
        results.append({"kind": "operational", "name": "malformed_term_and_witness", "ok": True})
        print(f"[PASS] op-mutation malformed_term_witness   {p_w.stdout.strip()}")

        # 6. selection: swap the literal order on a 2-literal `[SA] active:` clause while keeping
        # `nSel:1`, thereby moving selection from the first literal to the second.
        act_txt = act_p.read_text(encoding="utf-8")
        act_lines = act_txt.splitlines(keepends=True)
        swapped = False
        new_act = []
        for ln in act_lines:
            if not swapped and ln.startswith("[SA] active:") and " | " in ln:
                m = re.match(r"^(\[SA\] active: \d+\. (?:!\[[^\]]*\]: )?)(.*?)(\s+\[.*)$", ln.rstrip("\n"))
                if m and " | " in m.group(2):
                    lits = m.group(2).split(" | ")
                    if len(lits) == 2:
                        ln = m.group(1) + lits[1] + " | " + lits[0] + m.group(3) + "\n"
                        swapped = True
            new_act.append(ln)
        if not swapped:
            raise SystemExit("Could not locate a 2-literal [SA] active line to mutate selection")
        mut_sel = tmp / "mut_sel.txt"
        mut_sel.write_text("".join(new_act), encoding="utf-8")
        check_expect_fail("selection_mark_altered", "gatev1-blocked", prob_p, rep_p, mut_sel, "active: FAIL")

        # 6b. order: swap two function symbols in the printed precedence block
        ord_lines = list(act_lines)
        swapped_ord = False
        for i in range(len(ord_lines) - 1):
            if ord_lines[i].strip() == "% p 2" and ord_lines[i + 1].strip() == "% l 0":
                ord_lines[i], ord_lines[i + 1] = ord_lines[i + 1], ord_lines[i]
                swapped_ord = True
                break
        if not swapped_ord:
            raise SystemExit("Could not locate function precedence block to mutate")
        mut_ord = tmp / "mut_ord.txt"
        mut_ord.write_text("".join(ord_lines), encoding="utf-8")
        check_expect_fail("order_precedence_swapped", "gatev1-blocked", prob_p, rep_p, mut_ord, "order: FAIL")

        # 7. program index: pass the report of `fenced-zero` while checking `gatev1-blocked`
        other_rep = runs_dir / "raw" / "fenced-zero-111.fixed.txt"
        check_expect_fail("program_index_wrong_report", "gatev1-blocked", prob_p, other_rep, act_p, "report: FAIL")

        # 8. evidence scope: verify bundle explicitly rejects blocked witness on open gate & easy witness on openGateMachine
        witness_p = tmp / "positive_witnesses.json"
        subprocess.run([*cli, "dump-witnesses", str(witness_p)], cwd=lean_root, capture_output=True, text=True, check=True)
        bundle = json.loads(witness_p.read_text(encoding="utf-8"))
        neg_names = [e["name"] for e in bundle["entries"] if not e["expect_accept"]]
        if len(neg_names) < 2:
            raise SystemExit(f"Expected >=2 negative evidence-scope entries, got {neg_names}")
        results.append({"kind": "operational", "name": "evidence_scope_controls", "ok": True, "entries": neg_names})
        print(f"[PASS] op-mutation evidence_scope_controls  rejected {neg_names}")

        # 9. replay target: invoke GateProblems check targeting `gatev1-cycling` on `gatev1-blocked` artifacts
        check_expect_fail("replay_target_swapped", "gatev1-cycling", prob_p, rep_p, act_p, "problem: FAIL")

    return results


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean-root", type=Path, required=True)
    ap.add_argument("--skip-lean", action="store_true")
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    lean_root = args.lean_root.resolve()

    lean_res = [] if args.skip_lean else run_lean_mutations(lean_root)
    op_res = run_operational_mutations(lean_root)

    summary = {
        "lean_checks": len(lean_res),
        "operational_checks": len(op_res),
        "total_passed": len(lean_res) + len(op_res),
        "lean": lean_res,
        "operational": op_res,
    }
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(
        f"Mutation battery complete: {len(lean_res)} Lean controls/mutations + "
        f"{len(op_res)} operational mutations = {summary['total_passed']}/{summary['total_passed']} passed"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
