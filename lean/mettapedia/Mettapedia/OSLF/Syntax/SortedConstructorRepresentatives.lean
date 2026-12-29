module

public import Mettapedia.OSLF.Syntax.SortedConstructorThresholds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Existence and size of sorted representative families

Per-fibre existence works even if the set of sorts is infinite. For a
sort with finitely many observation states, taking the union of the
buckets gives a finite set of actual terms of that sort. Its cardinality
is at most k times the number of states. A separate bounded construction
uses only enabled constructor instances on a finite signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.SortedConstructors.Sampling

universe u v w

variable {S : Signature.{u,v}} {A : Algebra.{u,v,w} S} {k j : ℕ}

variable {T : Table A} {s : S.Srt} {p q : Term S s}

theorem choose_up_to {X : Type*} (P : X → Prop) (k : ℕ) :
    ∃ ws : Finset X, (∀ x ∈ ws, P x) ∧ ws.card ≤ k ∧
      (ws.card = k ∨ ∀ x, P x → x ∈ ws) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp,le_rfl,.inl rfl⟩
  | succ k ih =>
    obtain ⟨ws,good,small,all⟩ := ih
    by_cases enough : ∀ x, P x → x ∈ ws
    · exact ⟨ws,good,small.trans (Nat.le_succ k),.inr enough⟩
    have size := all.resolve_right enough
    push Not at enough
    obtain ⟨x,h,absent⟩ := enough
    have exactSize : (insert x ws).card = k+1 := by rw [Finset.card_insert_of_notMem absent,size]
    refine ⟨insert x ws,?_,exactSize.le,.inl exactSize⟩
    intro y member
    rcases Finset.mem_insert.mp member with rfl|prior
    · exact h
    · exact good y prior

theorem exists_table (A : Algebra.{u,v,w} S) (k : ℕ) :
    ∃ T : Table A, Valid T ∧ Bounded T k ∧ Closed T k := by
  choose T valid bounded full using fun i : Key A =>
    choose_up_to (fun t : Term S i.1 => A.evaluate t = i.2) k
  refine ⟨T,valid,bounded,?_⟩
  intro c args _
  rcases full (key A (.node c args)) with eq|hit
  · exact .inr eq.ge
  · exact .inl (hit _ rfl)

section FiniteSort

variable [Fintype (A.Carrier s)]

noncomputable def sample (T : Table A) (s : S.Srt) [Fintype (A.Carrier s)] :
    Finset (Term S s) := by
  classical
  exact Finset.univ.biUnion fun a => T ⟨s,a⟩

theorem Valid.mem_sample (valid : Valid T) : p ∈ sample T s ↔ Kept T p := by
  classical
  simp only [sample,Finset.mem_biUnion,Finset.mem_univ,true_and]
  exact ⟨fun ⟨_,h⟩ => valid.kept h,fun h => ⟨_,h⟩⟩

theorem sample_bound (bounded : Bounded T k) :
    (sample T s).card ≤ Fintype.card (A.Carrier s) * k := by
  classical
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => bounded _)

theorem Valid.sample_count (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    {P : Term S s → Prop} (stable : Invariant A P) (limit : j ≤ k) [DecidablePred P] :
    AtLeast j P ↔ j ≤ ((sample T s).filter P).card := by
  rw [valid.threshold_iff closed positive stable limit]
  constructor
  · rintro ⟨ws,enough,good⟩
    refine enough.trans (Finset.card_le_card ?_)
    exact fun x h => Finset.mem_filter.mpr
      ⟨valid.mem_sample.mpr (good x h).1,(good x h).2⟩
  · intro enough
    refine ⟨_,enough,?_⟩
    intro t h
    obtain ⟨member,ok⟩ := Finset.mem_filter.mp h
    exact ⟨valid.mem_sample.mp member,ok⟩

end FiniteSort

end Mettapedia.OSLF.SortedConstructors.Sampling

