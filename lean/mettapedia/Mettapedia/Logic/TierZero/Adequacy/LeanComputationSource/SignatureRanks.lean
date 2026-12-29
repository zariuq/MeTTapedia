module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentSignatures

/-!
# Ranking declaration types in publication order

A batch of signatures can share a rank when each type was formed
before the batch. Earlier names retain their ranks. The comparison
between old and new restricted theories uses the actual inclusion
of declarations, features and equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open ProjectionUniverses (Stable)
open InertShapeInversion (belowTheory)
open _root_.Lean (Name)

namespace IndependentSignatures

def Ranked (t : Theory) :=
  ∃ rank : Name → Nat, ∃ bound : Nat,
    (∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) ∧
    ∀ ⦃c ci U⦄ ⦃ls : List Lean4Lean.VLevel⦄, t.visible.lookup c = some ci → constAllowed .safe ci →
      (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      RevisionProducts.Formed (belowTheory t rank (rank c)) .safe U [] (ci.type.instL ls)

variable {t u : Theory} {cs : List ConstInfo}

theorem Ranked.initial : Ranked .empty :=
  ⟨fun _ => 0,0,(by intro _ _ hit; cases hit),(by intro _ _ _ _ hit; cases hit)⟩

theorem raise_rank (edition : t.revision = .v438) (more : Grows t u)
    {rank : Name → Nat} {bound : Nat}
    (small : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → rank c < bound) :
    ∃ next : Name → Nat,
      (∀ ⦃c ci⦄, u.visible.lookup c = some ci → next c < bound+1) ∧
      (∀ ⦃c ci⦄, t.visible.lookup c = some ci →
        Grows (belowTheory t rank (rank c)) (belowTheory u next (next c))) ∧
      ∀ ⦃c⦄, t.visible.lookup c = none → Grows t (belowTheory u next (next c)) := by
  let next := fun n => if (t.visible.lookup n).isSome then rank n else bound
  have keep {n ci} (hit : t.visible.lookup n = some ci) : next n = rank n := by
    simp [next,hit]
  have prior : Grows t (belowTheory u next bound) := by
    refine ⟨more.revision,more.projection,⟨?_,more.names.quotInit⟩,more.features,more.equations⟩
    intro n ci hit
    have old : t.visible.lookup n = some ci.hideProof := by
      rw [Theory.visible,edition]
      exact Env.lookup_hideProofs hit
    have lower : next n < bound := (keep old).symm ▸ small old
    change (if decide (next n < bound) then u.env.lookup n else none) = some ci
    rw [decide_eq_true lower,ite_eq_left rfl]
    exact more.names.lookup hit
  refine ⟨next,?_,?_,?_⟩
  · intro n ci _
    cases hit : t.visible.lookup n with
    | none => simp [next,hit]
    | some => rw [keep hit]; exact Nat.lt_succ_of_lt (small hit)
  · intro n ci hit
    rw [keep hit]
    exact ranked more edition (fun ⦃_ _⦄ found => Nat.le_of_eq (keep found)) _
  · intro n notYet
    have atEnd : next n = bound := by simp [next,notYet]
    rw [atEnd]
    exact prior

theorem Ranked.extend (before : Ranked t) (edition : t.revision = .v438) (more : Grows t u)
    (stable : Stable t)
    (added : ∀ ⦃n ci⦄, u.visible.lookup n = some ci → t.visible.lookup n = none →
      constAllowed .safe ci → RevisionProducts.Formed t .safe ci.uvars [] ci.type) : Ranked u := by
  obtain ⟨rank,bound,small,earlier⟩ := before
  obtain ⟨next,lower,existing,new⟩ := raise_rank edition more small
  refine ⟨next,bound+1,lower,?_⟩
  intro n ci U ls hit legal scope size
  cases old : t.visible.lookup n with
  | some item =>
    obtain rfl := Option.some.inj (hit.symm.trans (more.visible.lookup old))
    exact TypeFormation.grow (earlier old legal scope size) (existing old)
  | none =>
    obtain ⟨l,typed⟩ := added hit old legal
    have form : RevisionProducts.Formed t .safe U [] (ci.type.instL ls) :=
      ⟨l.inst ls,stable.specialize edition scope typed⟩
    exact TypeFormation.grow form (new old)

theorem Ranked.batch (before : Ranked t) (edition : t.revision = .v438)
    (more : Grows t (t.append cs)) (stable : Stable t)
    (added : ∀ ci ∈ cs, constAllowed .safe ci.hideProof →
      RevisionProducts.Formed t .safe ci.hideProof.uvars [] ci.hideProof.type) : Ranked (t.append cs) := by
  refine before.extend edition more stable ?_
  intro n ci hit absent legal
  rw [Theory.visible,show (t.append cs).revision = .v438 from edition] at hit
  change ((t.append cs).env.lookup n).map ConstInfo.hideProof = some ci at hit
  obtain ⟨c,issued,rfl⟩ := Option.map_eq_some_iff.mp hit
  rcases Env.lookup_foldl_extend (E := t.env) (added := cs) issued with ⟨member,_⟩ | prior
  · exact added c member legal
  rw [Theory.visible,edition] at absent
  cases (Env.lookup_hideProofs prior).symm.trans absent

theorem Ranked.transfer (before : Ranked t) (edition : t.revision = .v438)
    (more : Grows t u) (same : t.visible.lookup = u.visible.lookup) : Ranked u := by
  obtain ⟨r,k,small,prior⟩ := before
  refine ⟨r,k,?_,?_⟩
  · rw [← same]
    exact small
  · intro n ci U ls hit legal scope size
    rw [← same] at hit
    exact TypeFormation.grow (prior hit legal scope size)
      (ranked more edition (fun ⦃_ _⦄ _ => Nat.le_refl _) _)

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
