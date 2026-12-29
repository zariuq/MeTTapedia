module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortResults
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadSourceHistory

/-!
# Retaining the active equations through ordinary declarations

A type-only extension preserves the registration table and the
field flags. It adds no delta equations. The interpretation of the
active equality and optional natural recursors therefore continues
to give exact sort levels in the larger theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open _root_.Lean (Name)

namespace SortObservation

open ProjectionShapes (Constant)
open Revision (Theory Grows)
open NatWeakHead
open EqualityShapes (WithRec naturals)
open EqualityModel (Fragment)
open HeadAction (Declaration Declarations declare)
open TypeGeneration (Generation SortsUnique SortsApart)
open _root_.Lean (Name)

def meaning (natOn : Bool) : Constant := WithRec (if natOn then naturals else EqualityModel.empty)

structure Sparse (natOn : Bool) (t : Theory) : Prop extends Fragment t where
  natural : natOn = true → Grows natTheory t
  laws : ∀ ⦃d⦄, t.equations d →
    d = eqIotaEqn ∨ (natOn = true ∧ (d = natRecZeroEq ∨ d = natRecSuccEq))

variable {t u : Theory} {natOn : Bool} {n : Name} {k : Nat} {T : Expr}

theorem Sparse.sound (h : Sparse natOn t) : Sound (meaning natOn) t := by
  cases natOn with
  | false =>
    have only : ∀ ⦃d⦄, t.equations d → d = eqIotaEqn := fun _ law =>
      (h.laws law).resolve_right (fun impossible => Bool.false_ne_true impossible.1)
    exact equality_only (EqualityModel.plain_model h.toFragment only) only
  | true =>
    have both : ∀ ⦃d⦄, t.equations d → d = eqIotaEqn ∨ d = natRecZeroEq ∨ d = natRecSuccEq :=
      fun _ law => (h.laws law).imp_right And.right
    exact simultaneous (EqualityModel.with_naturals h.toFragment (h.natural rfl) both) both

theorem Sparse.add (valid : t.Valid) (d : Declaration t n k T) (h : Sparse natOn t) :
    Sparse natOn (declare t n k T) := by
  have more := HeadAction.declares d.free k T
  have next := HeadAction.declaration_valid valid d.free k d.closed
  refine ⟨⟨h.extendsEq.trans more,next.hidden,?_,h.noProject,h.noExpand⟩,
    fun yes => (h.natural yes).trans more,fun _ law => h.laws (HeadAction.previous valid law)⟩
  intro c ci hit
  rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
  · rfl
  exact h.noDelta prior

theorem Sparse.extend (h : Sparse natOn t) (valid : t.Valid) (ds : Declarations t u) : Sparse natOn u :=
  ds.extend valid h (fun _ _ _ _ => Sparse.add)

theorem Sparse.observations (h : Sparse natOn t) (ok : Generation t .safe)
    (U : Nat) (P : Name → Prop) : SortsUnique t U .safe P ∧ SortsApart t U :=
  ⟨h.sound.unique ok,h.sound.disjoint⟩

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
