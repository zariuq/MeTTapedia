module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.ConstantsSource

/-! # Exact hypotheses for the checker of constant references -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Constants

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open FamilyFormation
open JudgmentsWithProofs

variable {V : Type} [DecidableEq V] {B : Frame (ParametricSource.objects signature V)}
  (C : GuardedPremises.Interpretation B) (q : Query (ParametricSource.relations signature) B)

theorem issued_iff (isIssued : q.conclusion.head.index = key) :
    FamilyFormation.Derives signature B C q ↔ q.conclusion ∈ q.hypotheses := by
  rw [derives_iff_readings rows_read]
  constructor
  · intro h
    refine h (fun p => p.conclusion.head.index = key → p.conclusion ∈ p.hypotheses)
      (fun m _ => m) ?_ isIssued
    intro r mem Γ σ θ hs _ eq
    rw [SortInstantiation.atContext_strict] at eq
    exact False.elim ((of_decide_eq_true (List.all_eq_true.mp no_issuer r mem)) eq)
  · intro m D hyp _
    exact hyp m

variable [DecidableEq B.Names]

theorem approved_iff (isIssued : q.conclusion.head.index = key) :
    (∃ proof, approves (d := signature) no_proofs q proof = true) ↔
      q.conclusion ∈ q.hypotheses := by
  obtain ⟨source⟩ := exists_interpretation B
  obtain ⟨target⟩ := exists_interpretation (checkerFrame signature no_proofs B)
  have sort : Ty H V := .con "Expr" [] expr_arity
  have declared : q.conclusion.head.index.isLeft = true := by rw [isIssued]; rfl
  exact (checkedByInferences_iff_approves no_proofs no_tests target q declared).symm.trans
    ((checkedByInferences_iff fits_page no_proofs sort source target q).trans (issued_iff source q isIssued))

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Constants
