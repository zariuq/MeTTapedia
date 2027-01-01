module

public import Mettapedia.Languages.MeTTa.GradedWhere
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableTyping

/-!
# Locality of a graded read

Each occurrence in the selected rows can give many bindings. Grade each
binding and pass it to the result template. Adding rows contributes the
sum of their readings when evaluation on old rows stays fixed. There are
three different observations here. A new copy can change the coefficient
of a key without introducing a key, and a zero coefficient can still cost
a visit to the row.

No equality of costs for scanning the entire space is implied. Work below
counts visits in the requested posting list only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights

open WeightedAnswerAlgebra (Ans)
open GradedWhere (gmatch plain)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Reachable (Bucket Outside)
open ProfiledRuleReads (RuleForms)

variable {K X B Y : Type*} [Semiring K]

section Coefficients

variable (P A : List X) (q : X → Ans K B) (grade : B → K) (deliver : B → Ans K Y)

/-- Dispatch order is forgotten here. Multiplicity survives in the
coefficient algebra to the extent its addition can distinguish copies. -/
noncomputable def answers (rows : List X) (matchRow : X → Ans K B)
    (value : B → K) (template : B → Ans K Y) : Ans K Y :=
  gmatch (plain (rows : Multiset X)) matchRow value template

@[simp] theorem answers_nil : answers [] q grade deliver = 0 := by
  change gmatch (plain (0 : Multiset X)) q grade deliver = _
  simp [gmatch]

theorem answers_cons (x : X) :
    answers (x :: P) q grade deliver =
      gmatch (Ans.pure x) q grade deliver + answers P q grade deliver := by
  change gmatch (plain (x ::ₘ (P : Multiset X))) q grade deliver = _
  rw [GradedWhere.plain_cons, GradedWhere.gmatch_add_store]
  rfl

theorem add_rows :
    answers (P ++ A) q grade deliver = answers P q grade deliver + answers A q grade deliver := by
  induction P with
  | nil => simp
  | cons x P ih => rw [List.cons_append, answers_cons, answers_cons, ih, add_assoc]

/-- At each key the old coefficient must absorb the added coefficient.
This criterion also applies to idempotent and signed readings. -/
theorem stable_iff :
    answers (P ++ A) q grade deliver = answers P q grade deliver ↔
      ∀ y, answers P q grade deliver y + answers A q grade deliver y =
        answers P q grade deliver y := by
  rw [add_rows]
  exact ⟨fun h y => DFunLike.congr_fun h y, fun h => Finsupp.ext h⟩

theorem stable_iff_zero [IsLeftCancelAdd K] :
    answers (P ++ A) q grade deliver = answers P q grade deliver ↔
      answers A q grade deliver = 0 := by
  rw [add_rows]
  exact ⟨fun h => add_left_cancel (h.trans (add_zero _).symm), fun h => by rw [h, add_zero]⟩

variable [PartialOrder K] [CanonicallyOrderedAdd K]

/-- The order on the coefficients rules out cancelling contributions.
No assumption on products of nonzero grades is needed for this law. -/
theorem zero_iff :
    answers A q grade deliver = 0 ↔
      ∀ x ∈ A, gmatch (Ans.pure x) q grade deliver = 0 := by
  induction A with
  | nil => simp
  | cons x A ih => rw [answers_cons, Finsupp.add_eq_zero_iff, ih, List.forall_mem_cons]

theorem stable_iff_each [IsLeftCancelAdd K] :
    answers (P ++ A) q grade deliver = answers P q grade deliver ↔
      ∀ x ∈ A, gmatch (Ans.pure x) q grade deliver = 0 := by
  rw [stable_iff_zero, zero_iff]

theorem support_iff :
    (answers (P ++ A) q grade deliver).support = (answers P q grade deliver).support ↔
      (answers A q grade deliver).support ⊆ (answers P q grade deliver).support := by
  classical
  have union (a b : Ans K Y) : (a + b).support = a.support ∪ b.support :=
    le_antisymm Finsupp.support_add <| Finset.union_subset
      (Finsupp.support_mono (fun y => show a y ≤ a y + b y from le_self_add))
      (Finsupp.support_mono (fun y => show b y ≤ a y + b y from le_add_self))
  rw [add_rows, union, Finset.union_eq_left]

end Coefficients

section Dependencies

/-- Only outcomes of bindings produced by old rows need be preserved.
The new match, grade and template may depend on the added data elsewhere. -/
theorem add_with_dependencies {P A : List X} {q q' : X → Ans K B} {d d' : B → K}
    {k k' : B → Ans K Y} (matching : ∀ x ∈ P, q' x = q x)
    (action : ∀ x ∈ P, ∀ b ∈ (q x).support, d' b • k' b = d b • k b) :
    answers (P ++ A) q' d' k' = answers P q d k + answers A q' d' k' := by
  rw [add_rows]
  apply congrArg (· + answers A q' d' k')
  induction P with
  | nil => simp
  | cons x P ih =>
    rw [answers_cons, answers_cons, GradedWhere.gmatch_pure, GradedWhere.gmatch_pure,
      matching x List.mem_cons_self, ih (fun a ha => matching a (List.mem_cons_of_mem _ ha))
        (fun a ha => action a (List.mem_cons_of_mem _ ha))]
    apply congrArg (· + answers P q d k)
    simp only [Ans.bind, Finsupp.sum]
    exact Finset.sum_congr rfl fun b hb =>
      congrArg ((q x b) • ·) (action x List.mem_cons_self b hb)

/-- A filter selects the relevant occurrences, before evaluation of their
side conditions. This gives both the weighted-only and mixed readings. -/
noncomputable def atBucket (key : Bucket) (rows : List Atom) (q : Atom → Ans K B)
    (grade : B → K) (deliver : B → Ans K Y) : Ans K Y :=
  answers (rows.filter key.accepts) q grade deliver

theorem add_bucket (key : Bucket) (P A : List Atom) (q : Atom → Ans K B)
    (grade : B → K) (deliver : B → Ans K Y) :
    atBucket key (P ++ A) q grade deliver =
      atBucket key P q grade deliver + atBucket key A q grade deliver := by
  unfold atBucket
  rw [List.filter_append, add_rows]

theorem outside_preserves {P A : List Atom} {key : Bucket} {q q' : Atom → Ans K B}
    {d d' : B → K} {k k' : B → Ans K Y} (safe : Outside P A (.rows key))
    (matching : ∀ x ∈ P, key.accepts x = true → q' x = q x)
    (action : ∀ x ∈ P, key.accepts x = true →
      ∀ b ∈ (q x).support, d' b • k' b = d b • k b) :
    atBucket key (P ++ A) q' d' k' = atBucket key P q d k := by
  unfold atBucket
  rw [List.filter_append, add_with_dependencies (q := q) (d := d) (k := k)]
  · have empty : A.filter key.accepts = [] := by
      simpa [List.filter_eq_nil_iff, Outside] using safe
    rw [empty, answers_nil, add_zero]
  · exact fun x hx => (List.mem_filter.mp hx).elim (matching x)
  · exact fun x hx => (List.mem_filter.mp hx).elim (action x)

/-- Count one visit per selected row, including a rejected or zero-graded
row. Other cost models need their own price for each observation. -/
theorem same_answer_and_visits_iff (key : Bucket) (P A : List Atom) (q : Atom → Ans K B)
    (grade : B → K) (deliver : B → Ans K Y) :
    (atBucket key (P ++ A) q grade deliver = atBucket key P q grade deliver ∧
      ((P ++ A).filter key.accepts).length = (P.filter key.accepts).length) ↔
      Outside P A (.rows key) := by
  rw [Reachable.posting_length_iff]
  exact ⟨And.right, fun safe => ⟨by unfold atBucket; rw [(Reachable.filter_same ..).mpr safe],
    safe⟩⟩

end Dependencies

end Mettapedia.Languages.MeTTa.SpaceTheory.ReachableWeights
