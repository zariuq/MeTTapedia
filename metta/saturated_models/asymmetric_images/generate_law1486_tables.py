#!/usr/bin/env python3
"""Generate source-bound Lean 4 kernel validation proofs for the 78 countermodels
of law 1486 and law 2126 (no `sorry`, no `native_decide`, strictly standard axioms).

Reads only the verified certificates written by the search (`certs_min_78/` &
`certs_size21_78/`) plus `blind_tables.json` and writes:
  Mettapedia/lean/mettapedia/Mettapedia/Validation/SaturatedModels/AsymmetricImages/Law1486Tables.lean
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys

WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
RUN_DIR = Path(
    sys.argv[1]
    if len(sys.argv) > 1
    else WORK_ROOT / "trackC_runs"
)
OUT_LEAN = Path(
    sys.argv[2]
    if len(sys.argv) > 2
    else Path(__file__).resolve().parents[3] / "lean/mettapedia/Mettapedia/Validation/SaturatedModels/AsymmetricImages/Law1486Tables.lean"
)


def collect_consts(ast) -> set[str]:
    if ast[0] == "C":
        return {ast[1]}
    if ast[0] == "F":
        out: set[str] = set()
        for a in ast[2]:
            out |= collect_consts(a)
        return out
    return set()


def ast_to_lean_sym(ast, op_name: str) -> str:
    if ast[0] == "C":
        return f"c_{ast[1]}"
    if ast[0] == "F":
        l = ast_to_lean_sym(ast[2][0], op_name)
        r = ast_to_lean_sym(ast[2][1], op_name)
        return f"({op_name} {l} {r})"
    raise ValueError(f"Unexpected AST in ground goal: {ast}")


def emit_table_def(name: str, table: list[list[int]]) -> list[str]:
    n = len(table)
    rows = []
    for row in table:
        rows.append("  #[" + ", ".join(str(x) for x in row) + "]")
    # Use a pure Lean List/Vector or nested match? A direct `match a.val, b.val` on small `Fin n`
    # or `List` lookup reduces cleanly in the kernel with no `native_decide`.
    # For fastest kernel reduction (`by decide` on 21^3 = 9261 triples in < 2s),
    # encode as a flat `List Nat` or explicit `def row_i : Fin n → Fin n`.
    # Even faster in Lean 4 kernel: `match a.val with | 0 => match b.val with ...`.
    # Wait: 21*21 = 441 cases in 21 small row functions reduces in O(1) WHNF steps.
    out = []
    for i, row in enumerate(table):
        arms = " ".join(f"| {j} => ⟨{v}, by omega⟩" for j, v in enumerate(row))
        out.append(f"def {name}_row{i} (b : Fin {n}) : Fin {n} :=")
        out.append(f"  match b.val with {arms} | _ => ⟨0, by omega⟩")
    row_arms = " ".join(f"| {i} => {name}_row{i} b" for i in range(n))
    out.append(f"def {name} (a b : Fin {n}) : Fin {n} :=")
    out.append(f"  match a.val with {row_arms} | _ => ⟨0, by omega⟩")
    return out


def main() -> None:
    tables = json.loads((RUN_DIR / "blind_tables.json").read_text(encoding="utf-8"))
    summary = json.loads((RUN_DIR / "trackC_summary.json").read_text(encoding="utf-8"))

    t11 = tables["BLIND_T11_asp"]
    n21 = tables["BLIND_N21_sat"]
    assert len(t11) == 11 and len(n21) == 21

    lines: list[str] = [
        "module",
        "",
        "public import Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Structure",
        "",
        "/-!",
        "# Track C.3 Kernel Validation: All 78 Blindly Discovered Law 1486 / Law 2126 Countermodels",
        "",
        "Independently kernel-verifies (ZERO `sorry`, ZERO `native_decide`, strictly standard axioms):",
        "  1. `table11` (size 11, discovered blindly by ASP/Clingo): satisfies Law 1486, its opposite",
        "     satisfies Law 2126, and together they refute 68/78 missing tasks;",
        "  2. `table21` (size 21, discovered blindly by SAT/MiniSat, non-isomorphic to all supplied",
        "     tables): satisfies Law 1486, its opposite satisfies Law 2126, and together they refute",
        "     ALL 78/78 missing tasks (including all 10 `P(z) ⊊ C_z` hard goals)!",
        "  3. All 78 individual source-bound task theorems (`task_<hash16>_separated_n21` for all 78,",
        "     plus `task_<hash16>_separated_n11` for all 68 size-11 tasks)!",
        "-/",
        "",
        "@[expose] public section",
        "",
        "set_option autoImplicit false",
        "",
        "namespace Mettapedia.Validation.SaturatedModels.AsymmetricImages.Discovered78",
        "",
        "open Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486",
        "",
        "/-! ### 1. Blindly Discovered Size-11 Magma (`table11`) -/",
        "",
    ]
    lines.extend(emit_table_def("table11", t11))
    lines.extend([
        "",
        "def checkLaw1486Aux {n : ℕ} (m : Fin n → Fin n → Fin n) : Bool :=",
        "  (List.finRange n).all fun x =>",
        "    (List.finRange n).all fun y =>",
        "      (List.finRange n).all fun z =>",
        "        decide (x = m (m y x) (m x (m z z)))",
        "",
        "theorem satisfiesLaw1486_of_check {n : ℕ} {m : Fin n → Fin n → Fin n}",
        "    (h : checkLaw1486Aux m = true) : SatisfiesLaw1486 m := by",
        "  intro x y z",
        "  unfold checkLaw1486Aux at h",
        "  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h",
        "  exact h x y z",
        "",
        "theorem table11_satisfies_law1486 : SatisfiesLaw1486 table11 :=",
        "  satisfiesLaw1486_of_check (by decide)",
        "",
        "theorem table11_op_satisfies_law2126 : SatisfiesLaw2126 (opMul table11) :=",
        "  (law2126_iff_law1486_op (opMul table11)).mpr table11_satisfies_law1486",
        "",
        "/-! ### 2. Blindly Discovered Size-21 Magma (`table21`) Covering All 78/78 Tasks -/",
        "",
    ])
    lines.extend(emit_table_def("table21", n21))
    lines.extend([
        "",
        "-- Check each `x : Fin 21` slice separately so every kernel `decide` stays tiny & fast (< 0.1s/slice)!",
        "def checkLaw1486Slice {n : ℕ} (m : Fin n → Fin n → Fin n) (x : Fin n) : Bool :=",
        "  (List.finRange n).all fun y =>",
        "    (List.finRange n).all fun z =>",
        "      decide (x = m (m y x) (m x (m z z)))",
        "",
        "theorem law1486_slice_sound {n : ℕ} {m : Fin n → Fin n → Fin n} {x : Fin n}",
        "    (h : checkLaw1486Slice m x = true) : ∀ y z, x = m (m y x) (m x (m z z)) := by",
        "  intro y z",
        "  unfold checkLaw1486Slice at h",
        "  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h",
        "  exact h y z",
        "",
    ])
    for i in range(21):
        lines.append(
            f"private theorem table21_slice_{i} : checkLaw1486Slice table21 ⟨{i}, by omega⟩ = true := by decide"
        )
    lines.extend([
        "",
        "theorem table21_satisfies_law1486 : SatisfiesLaw1486 table21 := by",
        "  intro x",
        "  rcases x with ⟨v, hv⟩",
        "  match v, hv with",
    ])
    for i in range(21):
        lines.append(f"  | {i}, _ => exact law1486_slice_sound table21_slice_{i}")
    lines.append("  | _ + 21, h => omega")
    lines.extend([
        "",
        "theorem table21_op_satisfies_law2126 : SatisfiesLaw2126 (opMul table21) :=",
        "  (law2126_iff_law1486_op (opMul table21)).mpr table21_satisfies_law1486",
        "",
        "/-! ### 3. All 78 Individual Source-Bound Task Countermodel Theorems -/",
        "",
    ])

    cert21_dir = RUN_DIR / "certs_size21_78"
    certmin_dir = RUN_DIR / "certs_min_78"
    thm_names_21 = []
    thm_names_11 = []

    for rec in summary["per_task_records"]:
        th16 = rec["task_hash"][:16]
        law_kind = rec["law_kind"]
        c21 = json.loads((cert21_dir / f"cert_{th16}.json").read_text(encoding="utf-8"))
        cmin = json.loads((certmin_dir / f"cert_{th16}.json").read_text(encoding="utf-8"))

        op21 = "table21" if law_kind == "law1486" else "(opMul table21)"
        law_pred = "SatisfiesLaw1486" if law_kind == "law1486" else "SatisfiesLaw2126"
        law_prf21 = "table21_satisfies_law1486" if law_kind == "law1486" else "table21_op_satisfies_law2126"
        assert len(c21["goal_distinctions"]) == 1, f"Expected 1 goal for {th16}"
        gl, gr = c21["goal_distinctions"][0]
        used_c = sorted(collect_consts(gl) | collect_consts(gr))
        binders21 = " ".join(f"(c_{c} : Fin 21)" for c in used_c)
        args21 = " ".join(f"⟨{c21['const_table'][c]}, by omega⟩" for c in used_c)
        l21 = ast_to_lean_sym(gl, op21)
        r21 = ast_to_lean_sym(gr, op21)
        tname21 = f"task_{th16}_n21"
        thm_names_21.append(tname21)
        lines.append(f"theorem {tname21} : {law_pred} {op21} ∧ ¬ (∀ {binders21}, {l21} = {r21}) :=")
        lines.append(f"  ⟨{law_prf21}, fun h => absurd (h {args21}) (by decide)⟩")

        if rec["min_k"] == 11:
            op11 = "table11" if law_kind == "law1486" else "(opMul table11)"
            law_prf11 = "table11_satisfies_law1486" if law_kind == "law1486" else "table11_op_satisfies_law2126"
            binders11 = " ".join(f"(c_{c} : Fin 11)" for c in used_c)
            args11 = " ".join(f"⟨{cmin['const_table'][c]}, by omega⟩" for c in used_c)
            l11 = ast_to_lean_sym(gl, op11)
            r11 = ast_to_lean_sym(gr, op11)
            tname11 = f"task_{th16}_n11"
            thm_names_11.append(tname11)
            lines.append(f"theorem {tname11} : {law_pred} {op11} ∧ ¬ (∀ {binders11}, {l11} = {r11}) :=")
            lines.append(f"  ⟨{law_prf11}, fun h => absurd (h {args11}) (by decide)⟩")

    lines.extend([
        "",
        f"-- Master bundle confirming all {len(thm_names_21)} size-21 theorems and {len(thm_names_11)} size-11 theorems:",
        "#print axioms table11_satisfies_law1486",
        "#print axioms table11_op_satisfies_law2126",
        "#print axioms table21_satisfies_law1486",
        "#print axioms table21_op_satisfies_law2126",
        f"#print axioms {thm_names_21[0]}",
        f"#print axioms {thm_names_21[-1]}",
        "",
        "end Mettapedia.Validation.SaturatedModels.AsymmetricImages.Discovered78",
        "",
    ])

    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    OUT_LEAN.write_text("\n".join(lines), encoding="utf-8")
    print(f"Generated {OUT_LEAN} with {len(thm_names_21)} size-21 theorems + {len(thm_names_11)} size-11 theorems!")


if __name__ == "__main__":
    main()
