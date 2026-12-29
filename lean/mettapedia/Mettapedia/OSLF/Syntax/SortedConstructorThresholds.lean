module

public import Mettapedia.OSLF.Syntax.SortedConstructorSampling

/-!
# Exact truth and bounded counts for state-invariant predicates

Distinctness is equality of terms. Several witnesses in the same state
therefore count separately. The closure condition is also necessary: an
omitted term in an unsaturated bucket is detected by asking for one more
witness of that particular state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.SortedConstructors.Sampling

universe u v w

variable {S : Signature.{u,v}} {A : Algebra.{u,v,w} S} {k j : ℕ}

variable {T : Table A} {s : S.Srt} {p q : Term S s}

/-- A test can see the value of the term in the observation algebra. -/
def Invariant (A : Algebra.{u,v,w} S) {s : S.Srt} (P : Term S s → Prop) : Prop :=
  ∀ x y, A.evaluate x = A.evaluate y → (P x ↔ P y)

def AtLeast {X : Type*} (j : ℕ) (P : X → Prop) : Prop :=
  ∃ ws : Finset X, j ≤ ws.card ∧ ∀ w ∈ ws, P w

variable {P : Term S s → Prop}

theorem Invariant.factors :
    Invariant A P ↔ ∃ accept : A.Carrier s → Prop, ∀ t, P t ↔ accept (A.evaluate t) := by
  constructor
  · intro h
    refine ⟨fun state => ∃ t, A.evaluate t = state ∧ P t,?_⟩
    exact fun t => ⟨fun ht => ⟨t,rfl,ht⟩,fun ⟨w,e,hw⟩ => (h _ _ e).mp hw⟩
  · rintro ⟨accept,test⟩ x y e
    rw [test,test,e]

theorem Invariant.neg (stable : Invariant A P) : Invariant A (fun x => ¬ P x) :=
  fun x y h => not_congr (stable x y h)

theorem Valid.exists_iff (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    (stable : Invariant A P) :
    (∃ t, P t) ↔ ∃ t, Kept T t ∧ P t := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨x,kept,eq⟩ := valid.peer positive (valid.cover closed positive p)
    exact ⟨x,kept,(stable _ _ eq).mpr h⟩
  · exact fun ⟨p,_,h⟩ => ⟨p,h⟩

theorem Valid.forall_iff (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    (stable : Invariant A P) :
    (∀ t, P t) ↔ ∀ t, Kept T t → P t := by
  refine ⟨fun h t _ => h t,fun h p => ?_⟩
  obtain ⟨x,kept,eq⟩ := valid.peer positive (valid.cover closed positive p)
  exact (stable _ _ eq).mp (h x kept)

theorem Valid.inhabited_iff (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    (s : S.Srt) : Nonempty (Term S s) ↔ ∃ b : A.Carrier s, (T ⟨s,b⟩).Nonempty := by
  constructor
  · rintro ⟨t⟩
    obtain ⟨x,kept,_⟩ := valid.peer positive (valid.cover closed positive t)
    exact ⟨_,x,kept⟩
  · exact fun ⟨_,x,_⟩ => ⟨x⟩

theorem Valid.threshold_iff (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    (stable : Invariant A P) (limit : j ≤ k) :
    AtLeast j P ↔ AtLeast j (fun t => Kept T t ∧ P t) := by
  classical
  constructor
  · rintro ⟨ws,enough,good⟩
    by_cases included : ∀ t ∈ ws, Kept T t
    · exact ⟨ws,enough,fun t m => ⟨included t m,good t m⟩⟩
    push Not at included
    obtain ⟨t,m,missing⟩ := included
    have full := (valid.cover closed positive t).resolve_left missing
    exact ⟨T (key A t),limit.trans full,fun x h =>
      ⟨valid.kept h,(stable x t (valid _ _ h)).mpr (good t m)⟩⟩
  · exact fun ⟨ws,enough,good⟩ => ⟨ws,enough,fun t m => (good t m).2⟩

theorem bucket_threshold (valid : Valid T) {b : A.Carrier s} :
    AtLeast j (fun t => Kept T t ∧ A.evaluate t = b) ↔ j ≤ (T ⟨s,b⟩).card := by
  constructor
  · rintro ⟨ws,enough,good⟩
    refine enough.trans (Finset.card_le_card ?_)
    intro t h
    obtain ⟨kept,rfl⟩ := good t h
    exact kept
  · exact fun h => ⟨_,h,fun t m => ⟨valid.kept m,valid _ _ m⟩⟩

/-- A sharp criterion. Both directions count distinct syntax, including
several different terms that map to one state. -/
theorem closed_iff_thresholds (valid : Valid T) (positive : 0 < k) :
    Closed T k ↔ ∀ s, ∀ P : Term S s → Prop, Invariant A P → ∀ j ≤ k,
      (AtLeast j P ↔ AtLeast j (fun t => Kept T t ∧ P t)) := by
  classical
  refine ⟨fun h _ _ stable _ bound => valid.threshold_iff h positive stable bound,?_⟩
  intro exactCounts
  apply (closed_iff valid positive).mpr
  intro s t
  by_cases kept : Kept T t
  · exact .inl kept
  right
  by_contra small
  have limit : (T (key A t)).card + 1 ≤ k := Nat.lt_of_not_ge small
  let P (x : Term S s) := A.evaluate x = A.evaluate t
  have stable : Invariant A P := fun x y e => by unfold P; rw [e]
  have witnesses : AtLeast ((T (key A t)).card + 1) P := by
    refine ⟨insert t (T (key A t)),?_,?_⟩
    · exact le_of_eq (Finset.card_insert_of_notMem kept).symm
    · intro x m
      rcases Finset.mem_insert.mp m with rfl|h
      · rfl
      · exact valid _ _ h
  have tooMany := (bucket_threshold (b := A.evaluate t) valid).mp
    ((exactCounts s P stable _ limit).mp witnesses)
  exact Nat.not_succ_le_self _ tooMany

/-- Every bucket has the exact count clipped at k. This makes no
finiteness assumption on the actual fibre. -/
theorem clipped (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    (bounded : Bounded T k) {b : A.Carrier s} :
    j ≤ (T ⟨s,b⟩).card ↔ j ≤ k ∧ AtLeast j (fun t => A.evaluate t = b) := by
  have stable : Invariant A (fun t => A.evaluate t = b) :=
    fun x y e => by dsimp only; rw [e]
  refine ⟨fun h => ⟨h.trans (bounded _),?_⟩,?_⟩
  · exact (valid.threshold_iff closed positive stable (h.trans (bounded _))).mpr
      ((bucket_threshold valid).mpr h)
  · rintro ⟨limit,h⟩
    exact (bucket_threshold valid).mp ((valid.threshold_iff closed positive stable limit).mp h)

end Mettapedia.OSLF.SortedConstructors.Sampling

