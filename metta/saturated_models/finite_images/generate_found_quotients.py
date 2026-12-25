#!/usr/bin/env python3
"""
Generate `Mettapedia/Validation/SaturatedModels/FiniteImages/FoundQuotients.lean`.

Produces individual Lean kernel quotient-factorization theorems (`decide +kernel`,
0 `native_decide`, 0 `sorry`, strictly standard axioms) for every newly discovered
unaided full-E quotient saved in `scratch/finite-images-20261222/discovered_certs/`:
  - 16 STAMP problems (including all 4 expanded signatures and both
    size-25 cohomological 2-cocycle fiber lifts `1110_1629` and `2497_1832`);
  - All unaided unseen transfer discoveries across both independent sources
    (non-magma multi-op TPTP v9.2.1 UEQ and non-STAMP ETP-4694).
  - Plus an reflected `checkFiniteImageCert` proof via `CertChecker.lean`
    demonstrating direct reflected verification on multi-arity non-magma and STAMP certs.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from research_paths import DATA, WORKSPACE
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from generate_stamp_quotients import (
    ast_key_str,
    ast_to_lean_eval,
    ast_to_lean_ground,
    ast_to_lean_term,
    ast_used_r_lemmas,
    ast_vars_ordered,
    build_ground_witnesses_terms,
    eval_ground_ast,
    lean_fin_table_nd,
)
from cert_format import verify_certificate_strict
from finite_encoding import get_task_equations

SCRATCH = DATA
CERTS_DIR = SCRATCH / "discovered_certs"
INPUTS_DIR = SCRATCH / "frozen_benchmark/producer_inputs"
TRUTH_PATH = SCRATCH / "frozen_benchmark/evaluator_truth_private.json"
VAL_DIR = (WORKSPACE / "Mettapedia/lean/mettapedia/Mettapedia/Validation/SaturatedModels/FiniteImages")


def safe_ident(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", s)


def generate_discovered() -> Path:
    VAL_DIR.mkdir(parents=True, exist_ok=True)
    truth = json.loads(TRUTH_PATH.read_text())

    # Map task_hash -> (split, display_id)
    hmeta: Dict[str, Tuple[str, str, Dict[str, Any]]] = {}
    for rec in truth["stamp_304_regression"]:
        hmeta[rec["task_hash"]] = ("STAMP", rec["original_id"], rec)
    for rec in truth["unseen_transfer_48"]:
        hmeta[rec["task_hash"]] = ("UNSEEN", rec["original_id"], rec)

    # Load all discovered full-E certs belonging to STAMP or UNSEEN (exclude planted/renamed controls here
    # so every theorem in FoundQuotients.lean is a corpus or unseen-transfer discovery)
    selected: List[Tuple[str, str, str, Dict[str, Any], Dict[str, Any]]] = []
    for cp in sorted(CERTS_DIR.glob("cert_*.json")):
        cert = json.loads(cp.read_text())
        th = cert["task_hash"]
        if th not in hmeta:
            continue
        split, oid, rec = hmeta[th]
        task = json.loads((INPUTS_DIR / f"task_{th[:16]}.json").read_text())
        ok, why = verify_certificate_strict(task, cert)
        if not ok:
            raise ValueError(f"{oid}: {why}")
        selected.append((split, oid, th, task, cert))

    selected.sort(key=lambda x: (x[0], x[1]))
    print(f"Selected {len(selected)} newly discovered quotients for individual Lean kernel proofs "
          f"(STAMP={sum(1 for x in selected if x[0]=='STAMP')}, UNSEEN={sum(1 for x in selected if x[0]=='UNSEEN')})")

    op_registry: Dict[Tuple[int, int, Tuple[int, ...]], str] = {}
    op_defs: List[str] = []

    def get_op(k: int, ar: int, flat: List[int]) -> str:
        key = (k, ar, tuple(flat))
        if key not in op_registry:
            nm = f"dop_{k}_{ar}_{len(op_registry)}"
            op_registry[key] = nm
            op_defs.append(lean_fin_table_nd(nm, k, ar, flat))
        return op_registry[key]

    law_registry: Dict[Tuple[Any, ...], str] = {}
    law_defs: List[str] = []

    def get_law(k: int, l_ast: Any, r_ast: Any, c_full: Dict[str, int], f_op_map: Dict[str, Tuple[str, int]]) -> Tuple[str, List[str]]:
        vs: List[str] = []
        ast_vars_ordered(l_ast, vs); ast_vars_ordered(r_ast, vs)
        v_to_canon = {v: f"V{i}" for i, v in enumerate(vs)}
        def canon(a: Any) -> Any:
            if a[0] == "V": return ["V", v_to_canon[a[1]]]
            if a[0] == "C": return ["C", f"CVAL_{c_full[a[1]]}"]
            return ["F", f_op_map[a[1]][0], [canon(x) for x in a[2]]]
        lkey = (k, len(vs), ast_key_str(canon(l_ast)), ast_key_str(canon(r_ast)))
        if lkey in law_registry:
            return law_registry[lkey], vs
        nm = f"dlaw_{len(law_registry)}"
        law_registry[lkey] = nm
        v_expr = {v: f"x{i}" for i, v in enumerate(vs)}
        lhs_e = ast_to_lean_eval(l_ast, c_full, f_op_map, v_expr, k)
        rhs_e = ast_to_lean_eval(r_ast, c_full, f_op_map, v_expr, k)
        binders = " ".join(f"(x{i} : Fin {k})" for i in range(len(vs)))
        if vs:
            law_defs.append(f"theorem {nm} {binders} : {lhs_e} = {rhs_e} := by\n  revert {' '.join(f'x{i}' for i in range(len(vs)))}; decide +kernel")
        else:
            law_defs.append(f"theorem {nm} : {lhs_e} = {rhs_e} := by decide +kernel")
        return nm, vs

    blocks: List[str] = []
    spot_axioms: List[str] = []
    summary_conj: List[Tuple[str, int]] = []

    for split, oid, th, task, cert in selected:
        k = cert["carrier_size"]
        sig_c = list(task["signature"]["constants"])
        sig_f = sorted((str(f), int(a)) for f, a in task["signature"]["functions"].items())
        c_full = cert["const_table"]
        # Table rows are keyed by the argument tuple, not file position.
        f_full = {fn: [row["val"] for row in sorted(cert["func_tables"][fn], key=lambda r: r["args"])]
                  for fn, _ in sig_f}
        eqs = get_task_equations(task)

        c_idx = {c: i for i, c in enumerate(sig_c)}
        f_idx = {f: i for i, (f, _) in enumerate(sig_f)}
        f_op_map = {fn: (get_op(k, ar, f_full[fn]), ar) for fn, ar in sig_f}

        ns = f"D_{split}_{safe_ident(oid)}"
        csym_decl = (
            "inductive CSym " + " ".join(f"| c{i}" for i in range(len(sig_c))) + " deriving DecidableEq"
            if sig_c else "abbrev CSym := PEmpty"
        )
        fsym_decl = (
            "inductive FSym " + " ".join(f"| f{i}" for i in range(len(sig_f))) + " deriving DecidableEq"
            if sig_f else "abbrev FSym := PEmpty"
        )
        ar_arms = " ".join(f"| FSym.f{i} => {ar}" for i, (_, ar) in enumerate(sig_f))
        c_arms = (
            "\n".join(f"    | .constant CSym.c{i}, _ => ({c_full[c]} : Fin {k})" for i, c in enumerate(sig_c))
            if sig_c else "    | .constant c, _ => c.elim"
        )
        f_arms_list = []
        for i, (fn, ar) in enumerate(sig_f):
            op_nm = f_op_map[fn][0]
            if ar == 0:
                f_arms_list.append(f"    | .function FSym.f{i}, _ => ({f_full[fn][0]} : Fin {k})")
            elif ar == 1:
                f_arms_list.append(f"    | .function FSym.f{i}, xs => {op_nm} (xs 0)")
            elif ar == 2:
                f_arms_list.append(f"    | .function FSym.f{i}, xs => {op_nm} (xs 0) (xs 1)")
            else:
                f_arms_list.append(f"    | .function FSym.f{i}, xs => {op_nm} xs")
        f_arms_str = "\n".join(f_arms_list) if f_arms_list else "    | .function f, _ => f.elim"

        eq_lean_terms: List[str] = []
        eq_proof_lines: List[str] = []
        for l_ast, r_ast in eqs:
            law_nm, vs = get_law(k, l_ast, r_ast, c_full, f_op_map)
            v_idx = {v: i for i, v in enumerate(vs)}
            lt = ast_to_lean_term(l_ast, "Sig", c_idx, f_idx, v_idx)
            rt = ast_to_lean_term(r_ast, "Sig", c_idx, f_idx, v_idx)
            eq_lean_terms.append(f"⟨{lt}, {rt}⟩")
            args_call = " ".join(f"(ρ {i})" for i in range(len(vs)))
            r_used = ast_used_r_lemmas(l_ast, r_ast, c_idx, f_idx)
            simp_pre = f"simp only [{', '.join(r_used)}]; " if r_used else ""
            eq_proof_lines.append(f"  · {simp_pre}exact {law_nm} {args_call}".rstrip())

        wits = build_ground_witnesses_terms(k, sig_c, sig_f, c_full, f_full)
        wit_arms = "\n".join(
            f"  | {d} => {ast_to_lean_ground(wits[d], 'Sig', c_idx, f_idx)}"
            for d in range(k)
        ) + f"\n  | _ => {ast_to_lean_ground(wits[0], 'Sig', c_idx, f_idx)}"

        # Support multiple goals cleanly.
        goal_defs = []
        goal_props = []
        goal_proofs = []
        for gi, (gl, gr) in enumerate(task["goal_distinctions"]):
            goal_defs.append(f"def goalL_{gi} : GroundTerm Sig := {ast_to_lean_ground(gl, 'Sig', c_idx, f_idx)}")
            goal_defs.append(f"def goalR_{gi} : GroundTerm Sig := {ast_to_lean_ground(gr, 'Sig', c_idx, f_idx)}")
            vl = eval_ground_ast(gl, k, c_full, f_full)
            vr = eval_ground_ast(gr, k, c_full, f_full)
            assert vl != vr, f"Goal {gi} not separated in {oid}: {vl} == {vr}"
            goal_props.append(f"q ⟦goalL_{gi}⟧ ≠ q ⟦goalR_{gi}⟧")
            goal_proofs.append(f"by change ({vl} : Fin {k}) ≠ ({vr} : Fin {k}); decide")

        # Realize helper lemmas so `simp only` never unfolds large `op_*` match tables.
        r_lemmas = [f"theorem r_var (ρ : ℕ → Fin {k}) (v : ℕ) : realizeTerm (σ := Sig) (Model := Fin {k}) ρ (Term.var v) = ρ v := rfl"]
        r_names = ["r_var"]
        for i, c in enumerate(sig_c):
            r_lemmas.append(f"theorem r_c{i} (ρ : ℕ → Fin {k}) : realizeTerm (σ := Sig) (Model := Fin {k}) ρ (Term.const (σ := Sig) .c{i}) = ({c_full[c]} : Fin {k}) := rfl")
            r_names.append(f"r_c{i}")
        for i, (fn, ar) in enumerate(sig_f):
            op_nm = f_op_map[fn][0]
            if ar == 0:
                r_lemmas.append(f"theorem r_f{i} (ρ : ℕ → Fin {k}) : realizeTerm (σ := Sig) (Model := Fin {k}) ρ (Term.app (σ := Sig) .f{i} ![]) = ({f_full[fn][0]} : Fin {k}) := rfl")
            elif ar == 1:
                r_lemmas.append(f"theorem r_f{i} (ρ : ℕ → Fin {k}) (a0 : Term Sig) : realizeTerm (σ := Sig) (Model := Fin {k}) ρ (Term.app (σ := Sig) .f{i} ![a0]) = {op_nm} (realizeTerm (σ := Sig) (Model := Fin {k}) ρ a0) := rfl")
            elif ar == 2:
                r_lemmas.append(f"theorem r_f{i} (ρ : ℕ → Fin {k}) (a0 a1 : Term Sig) : realizeTerm (σ := Sig) (Model := Fin {k}) ρ (Term.app (σ := Sig) .f{i} ![a0, a1]) = {op_nm} (realizeTerm (σ := Sig) (Model := Fin {k}) ρ a0) (realizeTerm (σ := Sig) (Model := Fin {k}) ρ a1) := rfl")
            else:
                avars = " ".join(f"a{j}" for j in range(ar))
                avec = ", ".join(f"a{j}" for j in range(ar))
                rvec = ", ".join(f"realizeTerm (σ := Sig) (Model := Fin {k}) ρ a{j}" for j in range(ar))
                r_lemmas.append(f"theorem r_f{i} (ρ : ℕ → Fin {k}) ({avars} : Term Sig) : realizeTerm (σ := Sig) (Model := Fin {k}) ρ (Term.app (σ := Sig) .f{i} ![{avec}]) = {op_nm} ![{rvec}] := rfl")
            r_names.append(f"r_f{i}")
        r_simp_list = ", ".join(["Equation.Valid"] + r_names)

        rcases_pat = " | ".join(["rfl"] * len(eqs))
        if not eqs:
            laws_proof = "  intro e he; simp [E] at he"
        else:
            laws_proof = (
                "  intro e he ρ\n"
                "  simp only [Set.mem_ofPred_eq, E, List.mem_cons, List.not_mem_nil, or_false] at he\n"
                f"  rcases he with {rcases_pat}\n"
                + "\n".join(eq_proof_lines)
            )

        gprop_conj = " ∧ ".join(goal_props)
        gproof_tuple = goal_proofs[0] if len(goal_proofs) == 1 else "⟨" + ", ".join(goal_proofs) + "⟩"

        blk = f"""
namespace {ns}
-- Blind discovery: task_hash={th}, method={cert['producer_method']}
{csym_decl}
{fsym_decl}

abbrev Sig : LPSignature.{{0, 0, 0, 0}} where
  constants := CSym
  vars := ℕ
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := FSym
  functionArity := fun f => match f with {ar_arms if sig_f else "| f => f.elim"}

@[instance_reducible] def Struct : (language Sig).Structure (Fin {k}) where
  funMap
{c_arms}
{f_arms_str}
  RelMap _ _ := False

local instance : (language Sig).Structure (Fin {k}) := Struct

{chr(10).join(r_lemmas)}

def E : List (Equation Sig) := [
  {(',' + chr(10) + '  ').join(eq_lean_terms)}
]

theorem laws : ∀ e ∈ ({{e | e ∈ E}} : Set (Equation Sig)), e.Valid (Fin {k}) := by
{laws_proof}

def wit (d : Fin {k}) : GroundTerm Sig :=
  match d.val with
{wit_arms}

{chr(10).join(goal_defs)}

theorem discovered_quotient :
    let q : TermModel {{e | e ∈ E}} → Fin {k} := factor laws
    Function.Surjective q ∧ {gprop_conj} := by
  refine ⟨(factor_surjective_iff laws).mpr (fun d => ⟨wit d, by fin_cases d <;> rfl⟩), ?_⟩
  exact {gproof_tuple}

end {ns}
""".strip()
        blocks.append(blk)
        summary_conj.append((ns, k))
        if oid in ("1110_1629", "2497_1832", "1279_203", "2338_3079", "2700_2035") or (split == "UNSEEN" and len(spot_axioms) < 8):
            spot_axioms.append(f"#print axioms {ns}.discovered_quotient")

    # Add a direct reflected `checkFiniteImageCert_sound` check on a multi-op non-magma cert.
    reflected_demo = """
/-! ## Section 4: Direct Reflected `checkFiniteImageCert` End-to-End Instantiation -/

def reflected_nonmagma_sample : FiniteImageCert where
  carrierSize := 2
  nConsts := 2
  funcArities := [1, 2]
  constTable := [0, 1]
  funcTables := [[1, 0], [0, 1, 1, 0]]
  equations := [
    (.app 0 [.app 0 [.var 0]], .var 0),
    (.app 1 [.var 0, .var 1], .app 1 [.var 1, .var 0]),
    (.app 1 [.var 0, .var 0], .const 0)
  ]
  goals := [(.const 0, .const 1)]
  dag := [.const 0 0, .const 1 1]

theorem reflected_nonmagma_sample_ok : checkFiniteImageCert reflected_nonmagma_sample = true := by
  simp [checkFiniteImageCert, checkTablesWF, checkDagSurjective, checkDagAux, checkEqValid,
        checkGoalSeparated, checkFTermWF, checkAllValsAux, evalFTerm, ftermVarBound, tupleIndex,
        reflected_nonmagma_sample]
  decide +kernel

theorem reflected_nonmagma_sample_quotient :
    let hwf : checkTablesWF reflected_nonmagma_sample = true := by
      have h := reflected_nonmagma_sample_ok
      simp only [checkFiniteImageCert, Bool.and_eq_true] at h
      exact h.1.1.1.1
    let S := reflected_nonmagma_sample.toStruct hwf
    let E : Set (Equation reflected_nonmagma_sample.toSig) :=
      { e | ∃ p ∈ reflected_nonmagma_sample.equations,
          e = ⟨p.1.toTerm reflected_nonmagma_sample, p.2.toTerm reflected_nonmagma_sample⟩ }
    ∃ (hvalid : ∀ e ∈ E, @Equation.Valid reflected_nonmagma_sample.toSig e (Fin reflected_nonmagma_sample.carrierSize) S),
      Function.Surjective (@factor reflected_nonmagma_sample.toSig E (Fin reflected_nonmagma_sample.carrierSize) S hvalid) ∧
      ∀ (g : FTerm × FTerm), g ∈ reflected_nonmagma_sample.goals →
        ∃ (hl : checkFTermWF reflected_nonmagma_sample.nConsts reflected_nonmagma_sample.funcArities false g.1 = true)
          (hr : checkFTermWF reflected_nonmagma_sample.nConsts reflected_nonmagma_sample.funcArities false g.2 = true),
          @factor reflected_nonmagma_sample.toSig E (Fin reflected_nonmagma_sample.carrierSize) S hvalid
            ⟦g.1.toGroundTerm reflected_nonmagma_sample hl⟧ ≠
          @factor reflected_nonmagma_sample.toSig E (Fin reflected_nonmagma_sample.carrierSize) S hvalid
            ⟦g.2.toGroundTerm reflected_nonmagma_sample hr⟧ :=
  checkFiniteImageCert_sound reflected_nonmagma_sample reflected_nonmagma_sample_ok

#print axioms reflected_nonmagma_sample_quotient
"""

    header = f"""module

public import Mettapedia.Logic.SaturatedModels.FiniteImages.CertChecker

/-!
# Individual Kernel Proofs for Newly Discovered Unaided Quotients (§5)

Pure Lean kernel reduction (`decide +kernel` and `decide`) — ZERO `native_decide`, ZERO `sorry`,
strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Covers {len(selected)} newly discovered blind full-E quotients:
  - All {sum(1 for x in selected if x[0]=='STAMP')} unaided STAMP discoveries (including all 4
    expanded signatures and both size-25 cohomological 2-cocycle fiber lifts `1110_1629`, `2497_1832`);
  - {sum(1 for x in selected if x[0]=='UNSEEN')} genuinely unseen transfer discoveries across
    independent non-magma multi-operation TPTP v9.2.1 UEQ and non-STAMP ETP-4694 benchmarks;
  - Plus a direct reflected `checkFiniteImageCert_sound` end-to-end instantiation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000

namespace Mettapedia.Validation.SaturatedModels.FiniteImages.Discovered

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Compression
open Mettapedia.Logic.SaturatedModels.FiniteImages

/-! ## Section 1: Deduplicated Operation Tables ({len(op_defs)} distinct tables) -/
"""
    body = (
        header
        + "\n\n"
        + "\n\n".join(op_defs)
        + f"\n\n/-! ## Section 2: Shared Universal Law Proofs ({len(law_defs)} distinct laws) -/\n\n"
        + "\n\n".join(law_defs)
        + f"\n\n/-! ## Section 3: {len(blocks)} Individual Newly Discovered Quotient Theorems -/\n\n"
        + "\n\n".join(blocks)
        + "\n"
        + reflected_demo
        + "\n"
        + "\n".join(spot_axioms)
        + "\n\nend Mettapedia.Validation.SaturatedModels.FiniteImages.Discovered\n"
    )
    out_path = VAL_DIR / "FoundQuotients.lean"
    out_path.write_text(body)
    print(f"Generated {out_path}: {len(blocks)} individual theorems, {len(op_defs)} op tables, {len(law_defs)} shared laws ({len(body.splitlines())} LOC)")
    return out_path


if __name__ == "__main__":
    generate_discovered()
