module

public import Mettapedia.Logic.WorldModel.ConditionalCounts
public import Mathlib.Topology.Constructions

/-!
# Counting alternatives through finite views of a world

A test can ask a fixed finite set of questions and use any predicate
of their replies. Equality of all resulting counts determines precisely
the multiset of nonempty closures of the rows. The reply sorts can vary
by question. No decidable membership in a row is assumed.

Testing a single conjunction of ground replies is weaker than allowing
all predicates on finitely many replies. The distinction matters in
applying this result to a particular solver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.ConditionalCounts

open Classical

variable {W : Type*} [TopologicalSpace W]

theorem hits_closure (xs : Multiset (Set W)) {law : Set W} (h : IsOpen law) :
    hits (xs.map closure) law = hits xs law := by
  induction xs using Multiset.induction_on with
  | empty => rfl
  | cons s xs ih =>
    rw [Multiset.map_cons, hits, Multiset.countP_cons, hits, Multiset.countP_cons]
    simp only [closure_inter_open_nonempty_iff h]
    exact congrArg (· + _) ih

/-- Only one open query per support, plus the total, is required to
distinguish two proposed families of closed supports. -/
theorem open_tests_iff (xs ys : Multiset (Set W)) :
    (∀ law, IsOpen law → hits xs law = hits ys law) ↔
      possible (xs.map closure) = possible (ys.map closure) := by
  rw [← hits_iff]
  constructor
  · intro test
    apply (hits_iff _ _).mpr
    apply separate
    · rw [hits_closure _ isOpen_univ, hits_closure _ isOpen_univ]
      exact test _ isOpen_univ
    · intro s hs
      rw [← Multiset.map_add] at hs
      obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hs
      have openTest : IsOpen (closure t)ᶜ := isClosed_closure.isOpen_compl
      rw [hits_closure _ openTest, hits_closure _ openTest]
      exact test _ openTest
  · intro same law h
    rw [← hits_closure xs h, ← hits_closure ys h]
    exact same law

variable {Q : Type*} {R : Q → Type*}

def FinitelyRead (law : Set (∀ q, R q)) : Prop :=
  ∃ keys : Finset Q, ∀ x y, (∀ q ∈ keys, x q = y q) → (x ∈ law ↔ y ∈ law)

theorem FinitelyRead.union {u v : Set (∀ q, R q)} (left : FinitelyRead u)
    (right : FinitelyRead v) : FinitelyRead (u ∪ v) := by
  obtain ⟨i, l⟩ := left
  obtain ⟨j, r⟩ := right
  refine ⟨i ∪ j, fun x y h => or_congr (l x y ?_) (r x y ?_)⟩
  · exact fun q mem => h q (Finset.mem_union_left _ mem)
  · exact fun q mem => h q (Finset.mem_union_right _ mem)

variable [∀ q, TopologicalSpace (R q)] [∀ q, DiscreteTopology (R q)]

theorem FinitelyRead.open_set {u : Set (∀ q, R q)} (test : FinitelyRead u) : IsOpen u := by
  obtain ⟨keys, law⟩ := test
  apply isOpen_pi_iff.mpr
  intro w hw
  refine ⟨keys, fun q => {w q}, fun _ _ => ⟨isOpen_discrete _,rfl⟩, ?_⟩
  intro v hv
  exact (law v w (fun q mem => hv q mem)).mpr hw

omit [∀ q, DiscreteTopology (R q)] in
/-- For a fixed finite comparison, replace each positive witness by a
finite neighbourhood contained in the open test. Their union works
simultaneously for all the rows, even if the rows are infinite. -/
theorem finite_witnesses (xs : Multiset (Set (∀ q, R q))) {u : Set (∀ q, R q)}
    (op : IsOpen u) :
    ∃ v, FinitelyRead v ∧ v ⊆ u ∧
      ∀ s ∈ xs, (s ∩ u).Nonempty → (s ∩ v).Nonempty := by
  induction xs using Multiset.induction_on with
  | empty => exact ⟨∅, ⟨∅,fun _ _ _ => Iff.rfl⟩, Set.empty_subset _, by simp⟩
  | cons s xs ih =>
    obtain ⟨v,fv,vu,cover⟩ := ih
    by_cases hit : (s ∩ u).Nonempty
    · obtain ⟨w, hw, hu⟩ := hit
      obtain ⟨keys, fields, has, sub⟩ := isOpen_pi_iff.mp op w hu
      let piece := (keys : Set Q).pi fields
      have finite : FinitelyRead piece := by
        refine ⟨keys, ?_⟩
        intro a b eq
        exact ⟨fun h q mem => eq q mem ▸ h q mem, fun h q mem => (eq q mem).symm ▸ h q mem⟩
      refine ⟨piece ∪ v, finite.union fv, Set.union_subset sub vu, ?_⟩
      intro t ht meets
      rcases Multiset.mem_cons.mp ht with rfl | old
      · exact ⟨w,hw,Or.inl (fun q mem => (has q mem).2)⟩
      · obtain ⟨a,atT,atV⟩ := cover _ old meets
        exact ⟨a,atT,Or.inr atV⟩
    · refine ⟨v,fv,vu,?_⟩
      intro t ht meets
      rcases Multiset.mem_cons.mp ht with rfl | old
      · exact (hit meets).elim
      · exact cover _ old meets

theorem finite_tests_iff (xs ys : Multiset (Set (∀ q, R q))) :
    (∀ law, FinitelyRead law → hits xs law = hits ys law) ↔
      possible (xs.map closure) = possible (ys.map closure) := by
  rw [← open_tests_iff]
  constructor
  · intro test u op
    obtain ⟨v,fv,sub,cover⟩ := finite_witnesses (xs + ys) op
    have same (zs) (part : zs ≤ xs + ys) : hits zs u = hits zs v := by
      apply Multiset.countP_congr rfl
      intro s hs
      exact propext ⟨cover _ (Multiset.mem_of_le part hs),
        fun h => h.mono (Set.inter_subset_inter_right _ sub)⟩
    rw [same xs (Multiset.le_add_right _ _), same ys (Multiset.le_add_left _ _)]
    exact test _ fv
  · exact fun h u test => h u test.open_set

end Mettapedia.Logic.WorldModel.ConditionalCounts
