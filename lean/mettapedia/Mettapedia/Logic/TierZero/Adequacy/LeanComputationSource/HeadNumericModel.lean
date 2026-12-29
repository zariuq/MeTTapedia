module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadInversionModel
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalDiscrimination

/-!
# Reflecting equality of natural literals after an ordinary extension

An interpretation preserving natural literals in a model containing
the large recursor suffices to discriminate every pair of literals.
It need not reflect arbitrary conversions. The source may have
only a small recursor. Its later opaque declarations lift to the
arithmetic model, after unfolding its transparent definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)

namespace HeadAction

open TypeGeneration (Generation ProofRecords Identifies)
open IndependentFamilies (Sequence)
open Revision.Core (Event result)
open ReadbackTerms (Entered)
open NatWeakHead (natTheory)
open NatLitArith (litE natE)

def NumericTarget (P : Theory → Prop) (t : Theory) :=
  ∃ (u : Theory) (φ : Expr → Expr), Interprets t u φ ∧ Reserves t u φ ∧
    u.Valid ∧ Grows natTheory u ∧ Generation u .safe ∧ ProofRecords u ∧ P u

namespace NumericTarget

variable {P : Theory → Prop} {p : AxiomPolicy} {t u : Theory} {es : List Event}
    {φ : Expr → Expr} {U i j : Nat} {Γ : List LocalDecl} {A : Expr} {Q : Name → Prop}

theorem pullback (move : Interprets t u φ) (keep : Reserves t u φ) (later : NumericTarget P u) :
    NumericTarget P t := by
  obtain ⟨_,_,second,reserved,rest⟩ := later
  exact ⟨_,_,second.compose move,reserved.compose keep,rest⟩

variable (target : NumericTarget P t)
include target

theorem extend
    (add : ∀ ⦃t n k T⦄, t.Valid → Declaration t n k T → P t → P (declare t n k T))
    (prior : SourceHistory p t) (run : Sequence p t es)
    (direct : ∀ e ∈ es, ∃ ci, e = .constant ci) : NumericTarget P (result t es) := by
  obtain ⟨u,φ,h,free,valid,nat,ok,proofs,shape⟩ := target
  have source := prior.history.valid
  obtain ⟨v,ψ,tail,reduce⟩ := prior.reduction (.identity source) source run direct
  obtain ⟨w,added,after,keep⟩ := tail.transfer source valid h free
  exact ⟨w,_,after.compose reduce.forward,keep.compose reduce.fresh,added.valid valid,
    nat.trans added.grows,added.generation valid ok,added.proofs valid proofs,
    added.extend valid shape add⟩

variable (model : InversionModel P)
include model

theorem sequence (prior : SourceHistory p t) (run : Sequence p t es)
    (direct : ∀ e ∈ es, ∃ ci, e = .constant ci) : NumericTarget P (result t es) :=
  target.extend model.extend prior run direct

theorem literals (ctx : Entered .introduced U Q t .safe Γ)
    (typed : Revision.Derives t U .safe Γ (litE i) (litE j) A) : i = j := by
  obtain ⟨u,φ,h,_,valid,nat,ok,proofs,shape⟩ := target
  have laws := (model.observe valid ok proofs shape U Q).1
  have mapped := (h.morphism U).map_derives typed
  rw [litE,litE,h.action.literal,h.action.literal] at mapped
  exact NaturalCases.any_type nat ok laws (TypeGeneration.translated (h.morphism U) ctx) mapped

theorem distinct (numbers : NumericImport.Installed t) (ctx : Entered .introduced U Q t .safe Γ) :
    ¬ Identifies t U .safe Γ natE := by
  intro single
  have basis := numbers.basis (U := U) (s := .safe) (Γ := Γ)
  exact Nat.zero_ne_one (target.literals model ctx (single (basis.numeral 0) (basis.numeral 1)))

end NumericTarget

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
