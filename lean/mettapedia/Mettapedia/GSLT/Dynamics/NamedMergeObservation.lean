module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset

/-!
# Additive observations under named, idempotent imports

Records have stable identifiers. The observer sees a sum, and may
request any sequence of imports from a fixed family of finite batches.
This is union by identifier, not append of independent occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.NamedMergeObservation

variable {ι A V : Type*} [DecidableEq ι] [AddCancelCommMonoid V]
    (weight : ι → V) (batch : A → Finset ι)

def score (S : Finset ι) := ∑ x ∈ S, weight x

def after : List A → Finset ι → Finset ι
  | [], S => S
  | a::as, S => after as (S ∪ batch a)

def agree (S T : Finset ι) :=
  ∀ actions, score weight (after batch actions S) = score weight (after batch actions T)

variable {S T : Finset ι}

theorem union (actions : List A) (S : Finset ι) :
    after batch actions S = S ∪ after batch actions ∅ := by
  induction actions generalizing S with
  | nil => simp [after]
  | cons a xs ih =>
    rw [after,after,ih,ih (∅ ∪ _)]
    simp [Finset.union_assoc]

theorem residual :
    agree weight batch S T ↔
      ∀ as, score weight (S \ after batch as ∅) = score weight (T \ after batch as ∅) := by
  have split (U B : Finset ι) :
      score weight (U ∪ B) = score weight (U \ B) + score weight B := by
    have d := Finset.sum_sdiff (f := weight) (Finset.subset_union_right (s₁ := U) (s₂ := B))
    have same : (U ∪ B) \ B = U \ B := by ext; simp
    rw [same] at d
    exact d.symm
  unfold agree
  exact forall_congr' fun as => by
    rw [union,union batch as T,split,split,add_left_inj]

theorem restrictions (a : A) (h : agree weight batch S T) :
    agree weight batch (S \ batch a) (T \ batch a) ∧
    agree weight batch (S ∩ batch a) (T ∩ batch a) := by
  have out : agree weight batch (S \ batch a) (T \ batch a) := by
    rw [residual] at *
    intro as
    have more := h (a::as)
    rw [after,union] at more
    have cut (U : Finset ι) : U \ (∅ ∪ batch a ∪ after batch as ∅) =
        (U \ batch a) \ after batch as ∅ := by ext; simp; tauto
    rwa [cut,cut] at more
  refine ⟨out,?_⟩
  rw [residual] at h out ⊢
  intro as
  have sum (U : Finset ι) :
      score weight ((U \ batch a) \ after batch as ∅) +
      score weight ((U ∩ batch a) \ after batch as ∅) = score weight (U \ after batch as ∅) := by
    have inc : (U ∩ batch a) \ after batch as ∅ ⊆ U \ after batch as ∅ :=
      fun x hx => by simp only [Finset.mem_sdiff,Finset.mem_inter] at hx ⊢; exact ⟨hx.1.1,hx.2⟩
    have d := Finset.sum_sdiff (f := weight) inc
    have eq : (U \ after batch as ∅) \ ((U ∩ batch a) \ after batch as ∅) =
        (U \ batch a) \ after batch as ∅ := by ext; simp; tauto
    rwa [eq] at d
  have same := (sum S).trans ((h as).trans (sum T).symm)
  rw [out as] at same
  exact add_left_cancel same

def signature (x : ι) := {a | x ∈ batch a}

open scoped Classical

noncomputable def memory (S : Finset ι) (pattern : Set A) :=
  score weight (S.filter fun x => signature batch x = pattern)

def matchesOn (pattern : Set A) (L : Finset A) (x : ι) :=
  ∀ a ∈ L, x ∈ batch a ↔ a ∈ pattern

private theorem localize (h : agree weight batch S T) (pattern : Set A) (L : Finset A) :
    agree weight batch (S.filter (matchesOn batch pattern L)) (T.filter (matchesOn batch pattern L)) := by
  induction L using Finset.induction_on with
  | empty => unfold matchesOn; simpa using h
  | @insert a L _ ih =>
    by_cases ok : a ∈ pattern
    · have eq (U : Finset ι) : U.filter (matchesOn batch pattern (insert a L)) =
          U.filter (matchesOn batch pattern L) ∩ batch a := by
        ext p
        simp [matchesOn,ok]
        tauto
      rw [eq,eq]
      exact (restrictions weight batch a ih).2
    have eq (U : Finset ι) : U.filter (matchesOn batch pattern (insert a L)) =
        U.filter (matchesOn batch pattern L) \ batch a := by
      ext p
      simp [matchesOn,ok]
      tauto
    rw [eq,eq]
    exact (restrictions weight batch a ih).1

private theorem isolate (pattern : Set A) (U : Finset ι) :
    ∃ L, ∀ x ∈ U, matchesOn batch pattern L x ↔ signature batch x = pattern := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert x U _ ih =>
    obtain ⟨L,works⟩ := ih
    have always (y : ι) (eq : signature batch y = pattern) (M : Finset A) :
        matchesOn batch pattern M y :=
      fun a _ => Set.ext_iff.mp eq a
    by_cases ok : signature batch x = pattern
    · refine ⟨L,fun y mem => ?_⟩
      rcases Finset.mem_insert.mp mem with rfl|prior
      · exact iff_of_true (always _ ok L) ok
      exact works _ prior
    obtain ⟨a,dist⟩ : ∃ a, ¬ (x ∈ batch a ↔ a ∈ pattern) := by
      by_contra! h
      exact ok (Set.ext h)
    refine ⟨insert a L,fun y mem => ⟨?_,fun eq => always _ eq _⟩⟩
    intro same
    rcases Finset.mem_insert.mp mem with rfl|prior
    · exact (dist (same _ (Finset.mem_insert_self ..))).elim
    exact (works _ prior).mp fun b hb => same b (Finset.mem_insert_of_mem hb)

theorem necessary (h : agree weight batch S T) :
    memory weight batch S = memory weight batch T := by
  funext p
  obtain ⟨L,works⟩ := isolate batch p (S ∪ T)
  have eq (U : Finset ι) (inc : U ⊆ S ∪ T) :
      U.filter (matchesOn batch p L) = U.filter (fun x => signature batch x = p) :=
    Finset.filter_congr fun x hx => works x (inc hx)
  have a := localize weight batch h p L []
  rw [after,after,eq S Finset.subset_union_left,eq T Finset.subset_union_right] at a
  exact a

theorem update (S : Finset ι) (a : A) (p : Set A) :
    memory weight batch (S ∪ batch a) p =
      if a ∈ p then memory weight batch (batch a) p else memory weight batch S p := by
  unfold memory
  suffices (S ∪ batch a).filter (fun x => signature batch x = p) =
      (if a ∈ p then batch a else S).filter (fun x => signature batch x = p) by
    rw [this]
    split <;> rfl
  ext x
  by_cases eq : signature batch x = p
  · have loc : x ∈ batch a ↔ a ∈ p := Set.ext_iff.mp eq a
    split <;> simp_all
  simp [eq]

theorem current (eq : memory weight batch S = memory weight batch T) :
    score weight S = score weight T := by
  let keys := (S ∪ T).image (signature batch)
  have fold (U : Finset ι) (inc : U ⊆ S ∪ T) :
      ∑ p ∈ keys, memory weight batch U p = score weight U :=
    Finset.sum_fiberwise_of_maps_to
      (g := signature batch) (fun _ hx => Finset.mem_image_of_mem _ (inc hx)) weight
  rw [← fold S Finset.subset_union_left,← fold T Finset.subset_union_right,eq]

theorem exact_iff :
    agree weight batch S T ↔ memory weight batch S = memory weight batch T := by
  refine ⟨necessary weight batch,?_⟩
  intro eq actions
  induction actions generalizing S T with
  | nil => exact current weight batch eq
  | cons a xs ih =>
    rw [after,after]
    apply ih
    funext p
    rw [update,update,eq]

/-- Separating import sites and nonzero contributions force retention
of all the names. The contributions need not distinguish one another. -/
theorem full (sep : Function.Injective (signature batch)) (visible : ∀ x, weight x ≠ 0) :
    agree weight batch S T ↔ S = T := by
  suffices ∀ U V, agree weight batch U V → U ⊆ V by
    refine ⟨fun h => Finset.Subset.antisymm (this _ _ h)
      (this _ _ (fun as => (h as).symm)),?_⟩
    rintro rfl _
    rfl
  intro U V eq x hx
  by_contra absent
  have cmp := congrFun (necessary weight batch eq) (signature batch x)
  have reduce (W : Finset ι) :
      W.filter (fun y => signature batch y = signature batch x) =
        if x ∈ W then ({x} : Finset ι) else ∅ := by
    ext y
    by_cases h : y = x
    · subst y
      split <;> simp_all
    split <;> simp [sep.eq_iff,h]
  unfold memory at cmp
  rw [reduce,reduce,ite_eq_left hx,ite_eq_right absent] at cmp
  exact visible x (by simpa [score] using cmp)

/-- Two independently summarized operands pose a different question.
Being able to merge *any* other ledger forces singleton tests, whatever
the permitted fixed import family was. -/
theorem independent {B : Type*} (record : Finset ι → B)
    (read : ∀ U V, record U = record V → score weight U = score weight V)
    (merge : ∀ U V W, record U = record V → record (U ∪ W) = record (V ∪ W))
    (visible : ∀ x, weight x ≠ 0) : Function.Injective record := by
  let singleton := fun i : ι => ({i} : Finset ι)
  have sep : Function.Injective (signature singleton) := by
    intro x y eq
    have e := (Set.ext_iff.mp eq x).mp (show x ∈ signature singleton x from by
      simp [signature,singleton])
    exact (Finset.mem_singleton.mp e).symm
  intro U V eq
  apply (full weight singleton sep visible).mp
  intro as
  have h : record (after singleton as U) = record (after singleton as V) := by
    rw [union,union singleton as V]
    exact merge _ _ _ eq
  exact read _ _ h

namespace Controls

def first : Finset (Fin 4) := {0,3}
def second : Finset (Fin 4) := {1,2}
def test : Bool → Finset (Fin 4)
  | false => {0,1}
  | true => {0,2}

def unitWeight (_ : Fin 4) := 1

theorem once (a : Bool) :
    score unitWeight first = score unitWeight second ∧
    score unitWeight (after test [a] first) = score unitWeight (after test [a] second) := by
  cases a <;> decide

theorem twice : ¬ agree unitWeight test first second :=
  fun h => (by decide : score unitWeight (after test [false,true] first) ≠
    score unitWeight (after test [false,true] second)) (h _)

end Controls

end Mettapedia.GSLT.Dynamics.NamedMergeObservation
