module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadHistory

/-!
# Inversion models closed under type-only extensions

To treat arbitrary ordinary continuations, an interpretation
needs only its shape laws on the reduced signature and closure
when a fresh symbol receives a type formed in that signature.
Transparent declarations are eliminated by the source reduction.
The criterion is closed under combining families of models.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace HeadAction

open TypeGeneration (Generation ProofRecords ShapeLaws SortsApart)
open IndependentFamilies (Sequence)
open Revision.Core (Event result)
open InertShapeInversion (PropStructTheory)
open NatIffInversion (LargeNatPropStructTheory)

structure InversionModel (P : Theory → Prop) : Prop where
  extend : ∀ ⦃t n k T⦄, t.Valid → Declaration t n k T → P t → P (declare t n k T)
  observe : ∀ ⦃t⦄, t.Valid → Generation t .safe → ProofRecords t → P t →
    ∀ U Q, ShapeLaws t U .safe Q ∧ SortsApart t U

def ReducesTo (P : Theory → Prop) (t : Theory) :=
  ∃ (u : Theory) (φ : Expr → Expr), Reduction t u φ ∧ u.Valid ∧ Generation u .safe ∧ P u

variable {P Q : Theory → Prop} {p : AxiomPolicy} {t u : Theory} {es : List Event}

theorem InversionModel.union (left : InversionModel P) (right : InversionModel Q) :
    InversionModel (fun t => P t ∨ Q t) where
  extend _ _ _ _ valid entry h := h.imp (left.extend valid entry) (right.extend valid entry)
  observe _ valid ok records h := h.elim
    (left.observe valid ok records) (right.observe valid ok records)

theorem InversionModel.ranked :
    InversionModel (fun t => PropStructTheory t ∨ LargeNatPropStructTheory t) where
  extend _ _ _ _ valid d := declare_model valid d.free d.closed d.instances
  observe _ _ _ proofs h := model_laws h proofs

theorem RankedImage.reduced (ranked : RankedImage t) :
    ReducesTo (fun u => PropStructTheory u ∨ LargeNatPropStructTheory u) t := by
  obtain ⟨u,φ,h,valid,shape⟩ := ranked
  exact ⟨u,φ,h,valid,shape.elim UniverseObservation.generation arithmetic_generation,shape⟩

theorem ReducesTo.current (prior : SourceHistory p t) (h : P t) : ReducesTo P t :=
  ⟨_,_,.identity prior.history.valid,prior.history.valid,prior.generation,h⟩

theorem ReducesTo.map (base : ReducesTo P t) (more : ∀ u, P u → Q u) : ReducesTo Q t := by
  obtain ⟨u,φ,h,valid,ok,shape⟩ := base
  exact ⟨u,φ,h,valid,ok,more _ shape⟩

theorem ReducesTo.sequence (base : ReducesTo P t) (model : InversionModel P)
    (prior : SourceHistory p t) (run : Sequence p t es) (direct : ∀ e ∈ es, ∃ ci, e = .constant ci) :
    ReducesTo P (result t es) := by
  obtain ⟨u,φ,h,valid,ok,shape⟩ := base
  obtain ⟨v,ψ,tail,reduce⟩ := prior.reduction h valid run direct
  exact ⟨v,ψ,reduce,tail.valid valid,tail.generation valid ok,tail.extend valid shape model.extend⟩

theorem ReducesTo.inversion (base : ReducesTo P t) (model : InversionModel P)
    (history : SourceHistory p t) (U : Nat) (Q : Name → Prop) :
    ShapeLaws t U .safe Q ∧ SortsApart t U := by
  obtain ⟨u,φ,h,valid,ok,shape⟩ := base
  have ret := h.retraction history.generation U
  obtain ⟨laws,apart⟩ := model.observe valid ok (h.proofs history.proofs) shape U Q
  exact ⟨.pullback ret history.generation laws,fun {_ _ _ _} => ret.transfer_sort_forallE_false apart⟩

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
