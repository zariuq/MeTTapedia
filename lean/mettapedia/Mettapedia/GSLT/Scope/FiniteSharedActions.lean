module

public import Mettapedia.GSLT.Scope.SharedActions
public import Mettapedia.Logic.StableIteration
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod

/-!
# Deciding whether local programs admit a shared implementation

Close pairs of witnessed states under actual edges, symmetry,
transitivity and simultaneous moves. Each strict iteration consumes
one of at most n² pairs. This is a bound on rounds, not on total work.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.SharedActions

open Mettapedia.Logic.StableIteration

variable {I A : Type} (S : ViewSystem.{0,0,0} I)
  (step : A → Point S → Option (Point S))

section Table

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (S.View i)]
  [∀ i, DecidableEq (S.View i)] [∀ i j, Fintype (S.Edge i j)] [Fintype A]

def grow (t : Finset (Point S × Point S)) :=
  Finset.univ.filter fun xy : Point S × Point S =>
    decide (xy ∈ t) || decide (xy.1 = xy.2) ||
    decide (∃ e : S.Edge xy.1.1 xy.2.1, S.translate e xy.1.2 = xy.2.2) ||
    decide ((xy.2,xy.1) ∈ t) ||
    decide (∃ z : Point S, (xy.1,z) ∈ t ∧ (z,xy.2) ∈ t) ||
    decide (∃ a : A, ∃ u v : Point S, (u,v) ∈ t ∧ step a u = some xy.1 ∧ step a v = some xy.2)

def table : Finset (Point S × Point S) :=
  (grow S step)^[Fintype.card (Point S × Point S)] ∅

theorem mem_grow (t : Finset (Point S × Point S)) (x y : Point S) :
    (x,y) ∈ grow S step t ↔
      (x,y) ∈ t ∨ x = y ∨
      (∃ e : S.Edge x.1 y.1, S.translate e x.2 = y.2) ∨ (y,x) ∈ t ∨
      (∃ z, (x,z) ∈ t ∧ (z,y) ∈ t) ∨
      ∃ a u v, (u,v) ∈ t ∧ step a u = some x ∧ step a v = some y := by
  simp [grow, or_assoc]

theorem fixed : grow S step (table S step) = table S step := by
  have asc : ∀ t, t ≤ grow S step t := by
    rintro t ⟨x,y⟩ h
    exact (mem_grow S step _ _ _).mpr (.inl h)
  exact finset_fixed (ascends_of_inflationary asc ∅) Finset.univ
    (fun _ => Finset.subset_univ _)

theorem sound {x y : Point S} (e : (x,y) ∈ table S step) : Forced S step x y := by
  unfold table at e
  generalize Fintype.card (Point S × Point S) = n at e
  induction n generalizing x y with
  | zero => simp at e
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_grow] at e
    rcases e with prev | rfl | ⟨edge,h⟩ | rev | ⟨_,l,r⟩ | ⟨a,u,v,h,l,r⟩
    · exact ih prev
    · exact .travel ⟨.nil _,rfl⟩
    · exact .travel ⟨.forward edge (.nil _),h⟩
    · exact .symm (ih rev)
    · exact .trans (ih l) (ih r)
    · exact .move a (ih h) l r

theorem linked {i j : I} (p : S.Walk i j) (x : S.View i) :
    (⟨i,x⟩,⟨j,S.transport p x⟩) ∈ table S step := by
  induction p with
  | nil => rw [← fixed, mem_grow]; exact .inr (.inl rfl)
  | @forward i j k e rest ih =>
    rw [← fixed, mem_grow]
    refine .inr (.inr (.inr (.inr (.inl ⟨⟨j,S.translate e x⟩, ?_, ih _⟩))))
    rw [← fixed, mem_grow]
    exact .inr (.inr (.inl ⟨e,rfl⟩))
  | @backward i j k e rest ih =>
    rw [← fixed, mem_grow]
    refine .inr (.inr (.inr (.inr (.inl ⟨⟨j,(S.translate e).symm x⟩, ?_, ih _⟩))))
    rw [← fixed, mem_grow]
    refine .inr (.inr (.inr (.inl ?_)))
    rw [← fixed, mem_grow]
    exact .inr (.inr (.inl ⟨e, (S.translate e).apply_symm_apply x⟩))

theorem complete {x y : Point S} (e : Forced S step x y) : (x,y) ∈ table S step := by
  induction e with
  | @travel x y h =>
    obtain ⟨p,h⟩ := h
    have mem := linked S step p x.2
    rw [h] at mem
    exact mem
  | symm _ ih =>
    rw [← fixed, mem_grow]
    exact .inr (.inr (.inr (.inl ih)))
  | trans _ _ l r =>
    rw [← fixed, mem_grow]
    exact .inr (.inr (.inr (.inr (.inl ⟨_,l,r⟩))))
  | move a _ l r ih =>
    rw [← fixed, mem_grow]
    exact .inr (.inr (.inr (.inr (.inr ⟨a,_,_,ih,l,r⟩))))

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] (ask : Q → Point S → Y)

/-- Inspect the forced pairs for disagreements including locality and
visible availability. The output is also a finite class table on success. -/
def accepts : Bool :=
  let t := table S step
  (decide (∀ x y, (x,y) ∈ t → ∀ q, ask q x = ask q y)) &&
  (decide (∀ x y, (x,y) ∈ t → ∀ a, (step a x).isSome = (step a y).isSome)) &&
  (decide (∀ i (x y : S.View i), (⟨i,x⟩,⟨i,y⟩) ∈ t → x = y))

theorem accepts_iff :
    accepts S step ask = true ↔ ∃ T : Type, Nonempty (Realization S ask step T) := by
  rw [exists_iff]
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨answers, moves⟩, separate⟩
    exact ⟨fun h => answers _ _ (complete S step h), fun h => moves _ _ (complete S step h),
      fun i x y h => separate i x y (complete S step h)⟩
  · intro ok
    exact ⟨⟨fun _ _ h => ok.answers (sound S step h),
      fun _ _ h => ok.enabled (sound S step h)⟩,
      fun i x y h => ok.localExact i x y (sound S step h)⟩

end Table

namespace Laboratory

instance (i : Bool) : Fintype (lab.View i) := inferInstanceAs (Fintype Bool)
instance (i : Bool) : DecidableEq (lab.View i) := inferInstanceAs (DecidableEq Bool)
instance (i j : Bool) : Fintype (lab.Edge i j) :=
  inferInstanceAs (Fintype (PLift (i ≠ j)))

def blocked (a : Bool) (x : Point lab) : Option (Point lab) :=
  if x.1 = a then some x else none

theorem granted : accepts lab toggle report = true :=
  (accepts_iff ..).mpr ⟨_,⟨implementation⟩⟩

theorem incorrect : accepts lab misroute report = false :=
  Bool.eq_false_iff.mpr fun h => hidden_step.2.2 (exists_iff.mp ((accepts_iff ..).mp h))

theorem withheld : accepts lab blocked report = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  have linked : Related lab (point false false) (point true false) :=
    ⟨.forward ⟨Bool.false_ne_true⟩ (.nil _),rfl⟩
  have ok := exists_iff.mp ((accepts_iff ..).mp allowed)
  exact Bool.false_ne_true (ok.enabled (.travel linked) false).symm

end Laboratory

end Mettapedia.GSLT.Scope.SharedActions
