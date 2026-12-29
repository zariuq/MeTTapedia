module

public import Mettapedia.Logic.ASP.WellFounded
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Negation over families of answers

A negative question asks whether *any* member of a family has a proof.
One presentation tests every member at every use. The other gives the
family a single name, justified by a positive rule for each member.
Families may overlap or be empty. Keys and answers may have different
types, and several questions may name the same family.

The translation preserves both well-founded bounds and gives a bijection
on stable models. No acyclicity hypothesis is needed. A decisive negative
observation requires the entire family to be outside the upper bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ASP.AnswerFamilies

open AFT AFT.Approx

universe u v
variable {A : Type u} {K : Type v}

/-- Restriction to the answer atoms. -/
def answers (X : Set (A ⊕ K)) : Set A := {a | Sum.inl a ∈ X}

/-- A key has support if at least one incident answer is present. -/
def extend (R : List (K × A)) : Set A ↪o Set (A ⊕ K) where
  toFun S := {x | match x with
    | .inl a => a ∈ S
    | .inr k => ∃ a, (k, a) ∈ R ∧ a ∈ S}
  inj' := by
    intro S T h
    exact congrArg answers h
  map_rel_iff' := by
    intro S T
    constructor
    · exact fun sub a ha => sub (a := .inl a) ha
    · intro sub x hx
      cases x with
      | inl a => exact sub hx
      | inr k =>
        obtain ⟨a, edge, present⟩ := hx
        exact ⟨a, edge, sub present⟩

variable (R : List (K × A))

@[simp] theorem answers_extend (X : Set A) : answers (extend R X) = X := rfl
@[simp] theorem mem_answer (X : Set A) (a : A) : Sum.inl a ∈ extend R X ↔ a ∈ X := Iff.rfl
@[simp] theorem mem_key (X : Set A) (k : K) :
    Sum.inr k ∈ extend R X ↔ ∃ a, (k, a) ∈ R ∧ a ∈ X := Iff.rfl

variable (key : A → K) (P : Program A)

/-- Each incidence justifies a positive summary. -/
def shared : Program (A ⊕ K) :=
  P.map (fun r => ⟨.inl r.head, r.pos.map Sum.inl, r.neg.map (Sum.inr ∘ key)⟩) ++
  R.map (fun e => ⟨.inr e.1, [.inl e.2], []⟩)

theorem key_step (I N : Set (A ⊕ K)) (k : K) :
    Sum.inr k ∈ (shared R key P).step I N ↔ ∃ a, (k, a) ∈ R ∧ Sum.inl a ∈ I := by
  constructor
  · rintro ⟨r, hr, head, body⟩
    rcases List.mem_append.mp hr with original | edge
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp original
      cases head
    · obtain ⟨⟨k', a⟩, ha, rfl⟩ := List.mem_map.mp edge
      obtain rfl : k' = k := Sum.inr.inj head
      exact ⟨a, ha, body.1 _ (by simp)⟩
  · rintro ⟨a, ha, present⟩
    refine ⟨⟨.inr k, [.inl a], []⟩,
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(k, a), ha, rfl⟩)), rfl, ?_⟩
    simpa [Rule.Holds] using present

/-- Every reduct recovers the key values, even from a guess assigning
the auxiliaries inconsistently with their defining rules. -/
theorem glOp_range (N : Set (A ⊕ K)) :
    (shared R key P).glOp N ∈ Set.range (extend R) := by
  let Q := shared R key P
  refine ⟨answers (Q.glOp N), ?_⟩
  ext x
  cases x with
  | inl a => exact Iff.rfl
  | inr k =>
    rw [mem_key]
    exact ((key_step R key P (Q.glOp N) N k).symm.trans
      (by rw [show shared R key P = Q from rfl, Q.glOp_fixed]))

section Expanded
variable [DecidableEq K]

/-- Inline each question as a conjunction of negative tests. -/
def expanded : Program A := P.map fun r =>
  ⟨r.head, r.pos, r.neg.flatMap fun q => (R.filter fun e => e.1 == key q).map Prod.snd⟩

theorem answer_step (I : Set (A ⊕ K)) (N : Set A) :
    answers ((shared R key P).step I (extend R N)) = (expanded R key P).step (answers I) N := by
  ext a
  simp [answers, Program.step, shared, expanded, Rule.Holds, or_and_right,
    List.mem_flatMap, Prod.exists, Function.comp_def]
  grind

/-- The extra positive consequences do not change least support, even
in a component that refers back to its own absence. -/
theorem glOp_extend (N : Set A) :
    (shared R key P).glOp (extend R N) = extend R ((expanded R key P).glOp N) := by
  let Q := shared R key P
  let S := expanded R key P
  have eq := answer_step R key P
  change Q.glOp (extend R N) = extend R (S.glOp N)
  apply le_antisymm
  · apply OrderHom.lfp_le
    rw [Program.reductOp_apply]
    have old := eq (extend R (S.glOp N)) N
    rw [answers_extend, show expanded R key P = S from rfl, S.glOp_fixed] at old
    intro x hx
    cases x with
    | inl a => exact old.subset hx
    | inr k => exact (key_step R key P _ _ k).mp hx
  · have old := eq (Q.glOp (extend R N)) N
    rw [show shared R key P = Q from rfl, Q.glOp_fixed] at old
    have sub : S.glOp N ⊆ answers (Q.glOp (extend R N)) :=
      OrderHom.lfp_le_fixed _ old.symm
    obtain ⟨M, hM⟩ := glOp_range R key P (extend R N)
    change extend R M = Q.glOp (extend R N) at hM
    rw [← hM, answers_extend] at sub
    rw [← hM]
    exact (extend R).monotone sub

theorem wellFounded_shared :
    (shared R key P).wellFoundedModel =
      mk (extend R (expanded R key P).wellFoundedModel.lower)
         (extend R (expanded R key P).wellFoundedModel.upper) :=
  Program.wellFoundedModel_extension _ _ _ (glOp_extend R key P) (glOp_range R key P)

theorem stable_shared_iff (M : Set (A ⊕ K)) :
    (shared R key P).Stable M ↔
      ∃ S, (expanded R key P).Stable S ∧ extend R S = M := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := glOp_range R key P M
    have eq := hS.trans h.symm
    refine ⟨S, (extend R).injective ?_, eq⟩
    rw [← glOp_extend, eq]
    exact h
  · rintro ⟨S, h, rfl⟩
    rw [Program.Stable, glOp_extend, ← h]

theorem absent_iff (k : K) :
    Sum.inr k ∉ (shared R key P).wellFoundedModel.upper ↔
      ∀ a, (k, a) ∈ R → a ∉ (expanded R key P).wellFoundedModel.upper := by
  simp [wellFounded_shared]

theorem present_iff (k : K) :
    Sum.inr k ∈ (shared R key P).wellFoundedModel.lower ↔
      ∃ a, (k, a) ∈ R ∧ a ∈ (expanded R key P).wellFoundedModel.lower := by
  simp [wellFounded_shared]

/-- Asking whether this key has a witness is settled precisely when
its summary atom is decided. The completions considered here are all
sets between the bounds, without any further consistency constraints. -/
theorem decided_iff (k : K) :
    (expanded R key P).wellFoundedModel.Determines (fun X => ∃ a ∈ X, (k, a) ∈ R) ↔
      Sum.inr k ∈ (shared R key P).wellFoundedModel.lower ∨
      Sum.inr k ∉ (shared R key P).wellFoundedModel.upper := by
  rw [determines_presence_iff (expanded R key P).wellFoundedModel_consistent,
    present_iff R key P, absent_iff R key P]
  simp only [not_exists, not_and]
  grind

end Expanded

section Preference

/-! A group can have an answer in every completion while different
completions choose different answers. The order can compare values,
reversed values, or occurrences in a fixed enumeration. -/

variable [LinearOrder A] {p : Approx (Set A)} (valid : p.Consistent)

include valid in
/-- A candidate wins in at least one completion exactly when it is
possible and no certain candidate precedes it. -/
theorem possible_least_iff (a : A) :
    (∃ X, p ≤ exact X ∧ IsLeast X a) ↔ a ∈ p.upper ∧ a ∈ lowerBounds p.lower := by
  constructor
  · rintro ⟨X, h, ha, least⟩
    obtain ⟨lo, hi⟩ := le_exact_iff.mp h
    exact ⟨hi ha, fun _ hy => least (lo hy)⟩
  · rintro ⟨can, least⟩
    refine ⟨insert a p.lower, le_exact_iff.mpr ⟨Set.subset_insert _ _, ?_⟩,
      Set.mem_insert _ _, ?_⟩
    · exact Set.insert_subset can valid
    · rintro b (rfl | hb)
      · exact le_rfl
      · exact least hb

include valid in
/-- A particular winner is certain precisely when its own support
is certain and even the possible alternatives cannot beat it. -/
theorem certain_least_iff (a : A) :
    (∀ X, p ≤ exact X → IsLeast X a) ↔ a ∈ p.lower ∧ a ∈ lowerBounds p.upper := by
  constructor
  · intro h
    exact ⟨(h _ (le_exact_iff.mpr ⟨le_rfl, valid⟩)).1,
      (h _ (le_exact_iff.mpr ⟨valid, le_rfl⟩)).2⟩
  · rintro ⟨must, least⟩ X h
    obtain ⟨lo, hi⟩ := le_exact_iff.mp h
    exact ⟨lo must, fun _ hy => least (hi hy)⟩

/-- In a finite group the guard can refer to earlier *selected* answers.
No hidden copy of the input relation is needed by a residual program. -/
theorem least_iff_no_earlier_winner {X : Set A} (finite : X.Finite) (a : A) :
    IsLeast X a ↔ a ∈ X ∧ ¬ ∃ b < a, IsLeast X b := by
  constructor
  · rintro ⟨ha, least⟩
    exact ⟨ha, fun ⟨_, lt, win⟩ => (not_lt_of_ge (least win.1)) lt⟩
  · rintro ⟨ha, no⟩
    obtain ⟨b, hb, least⟩ := Set.exists_min_image X id finite ⟨a, ha⟩
    have win : IsLeast X b := ⟨hb, fun x hx => least x hx⟩
    exact (le_antisymm (win.2 ha) (le_of_not_gt fun lt => no ⟨b, lt, win⟩)) ▸ win

end Preference
end Mettapedia.Logic.ASP.AnswerFamilies
