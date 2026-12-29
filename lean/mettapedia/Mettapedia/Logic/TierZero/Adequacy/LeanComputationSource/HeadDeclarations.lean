module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadModelExtension

/-!
# Type-only extension of a conversion model

A public signature is formed in the old theory, both as written
and at every permitted universe instance. Adding the corresponding
symbol preserves generation, the old equations and all previously
visible fields. No fresh equation is introduced.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace HeadAction

open TypeGeneration (Generation ProofRecords)
open InertShapeInversion (PropStructTheory)
open NatIffInversion (LargeNatPropStructTheory)

structure Declaration (t : Theory) (n : Name) (k : Nat) (T : Expr) : Prop where
  free : t.env.lookup n = none
  closed : T.ClosedN 0
  levels : T.LevelWF k
  domain : RevisionProducts.Formed t .safe k [] T
  instances : ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = k →
    RevisionProducts.Formed t .safe U [] (T.instL ls)

inductive Declarations (t : Theory) : Theory → Prop where
  | start : Declarations t t
  | add {u n k T} : Declarations t u → Declaration u n k T →
      Declarations t (declare u n k T)

variable {t u v : Theory} {n : Name} {k : Nat} {T : Expr}

theorem Declaration.generation (d : Declaration t n k T) (valid : t.Valid)
    (ok : Generation t .safe) : Generation (declare t n k T) .safe := by
  have more := declares d.free k T
  have next := declaration_valid valid d.free k d.closed
  refine ⟨next.hidden,⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩⟩
  · intro _ _ _ hit safe body _ _ wf size
    rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
    · cases body
    exact (ok.types.products.definition prior safe body wf size).grow more
  · intro _ law safe _ _ wf size
    obtain ⟨x,y⟩ := ok.types.products.equation (previous valid law) safe wf size
    exact ⟨x.grow more,y.grow more⟩
  · intro _ _ hit safe _ _ wf size
    rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
    · exact TypeFormation.grow (d.instances wf size) more
    exact TypeFormation.grow (ok.types.constant prior safe wf size) more
  · intro _ law safe _ _ wf size
    exact TypeFormation.grow (ok.types.rule (previous valid law) safe wf size) more
  · intro _ _ _ hit safe body _ _ wf size
    rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
    · cases body
    exact (ok.exposed.definition prior safe body wf size).grow more
  · intro _ law safe _ _ wf size
    obtain ⟨x,y⟩ := ok.exposed.rule (previous valid law) safe wf size
    exact ⟨x.grow more,y.grow more⟩

namespace Declarations

variable (ds : Declarations t u)
include ds

theorem trans (tail : Declarations u v) : Declarations t v := by
  induction tail with
  | start => exact ds
  | add _ d ih => exact .add ih d

theorem grows : Grows t u := by
  induction ds with
  | start => exact .refl _
  | add _ d ih => exact ih.trans (declares d.free _ _)

theorem valid (initial : t.Valid) : u.Valid := by
  induction ds with
  | start => exact initial
  | add _ d ih => exact declaration_valid ih d.free _ d.closed

theorem generation (initial : t.Valid) (ok : Generation t .safe) : Generation u .safe := by
  induction ds with
  | start => exact ok
  | add tail d ih => exact d.generation (tail.valid initial) ih

theorem proofs (initial : t.Valid) (old : ProofRecords t) : ProofRecords u := by
  induction ds with
  | start => exact old
  | add tail _ ih =>
    intro _ _ _ _ _ _ _ _ _ _ _ hit grant
    exact ih (declaration_record (tail.valid initial) hit .family) grant

theorem registrations : u.registered = t.registered := by
  induction ds with
  | start => rfl
  | add _ _ ih => exact ih

theorem equations (initial : t.Valid) (df : Equation) : u.equations df ↔ t.equations df := by
  refine ⟨?_,ds.grows.laws⟩
  rintro ⟨o,seen,_⟩
  rw [ds.registrations] at seen
  exact ⟨o,seen,initial.active seen⟩

theorem extend {P : Theory → Prop} (initial : t.Valid) (base : P t)
    (next : ∀ ⦃t n k T⦄, t.Valid → Declaration t n k T → P t → P (declare t n k T)) : P u := by
  induction ds with
  | start => exact base
  | add before d ih => exact next (before.valid initial) d ih

theorem ranked (initial : t.Valid) (model : PropStructTheory t ∨ LargeNatPropStructTheory t) :
    PropStructTheory u ∨ LargeNatPropStructTheory u :=
  ds.extend (P := fun s => PropStructTheory s ∨ LargeNatPropStructTheory s) initial model
    (fun ⦃_ _ _ _⦄ ok d => declare_model ok d.free d.closed d.instances)

end Declarations

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
