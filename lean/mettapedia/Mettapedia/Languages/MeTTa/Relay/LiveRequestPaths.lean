module

public import Mettapedia.Languages.MeTTa.Relay.RequestOutcomes

/-!
# Specializing requests to the available inventory

A test of continuations need only be sound when it returns true.
Two eligible replies can share a child exactly at the observation
that retains its program and remaining inventory. The resulting
set of successful outcomes is complete at the examined inventory;
a later firing still requires the retained row's own resources.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome.Live

open Handler Mettapedia.GSLT.Causality.ResourceInteraction
variable {Q A X : Type} {R : Q → Type} (menu : Menu R) (use : Use R X)
variable [DecidableEq X]

def later (M : Multiset X) : Request X → Option (Multiset X)
  | .look x => if x ∈ M then some M else none
  | .spend x => if x ∈ M then some (M.erase x) else none

theorem later_iff (M N : Multiset X) (x : Request X) :
    later M x = some N ↔ Request.Step x M N := by
  constructor
  · intro h
    cases x with
    | look x =>
      rw [later] at h
      split at h
      · cases h; exact .look _ _ (by assumption)
      · contradiction
    | spend x =>
      rw [later] at h
      split at h
      · rename_i mem
        cases h
        have eq := Multiset.cons_erase mem
        rw [← Multiset.singleton_add] at eq
        simpa only [eq] using Request.Step.spend x (M.erase x)
      · contradiction
  · intro h
    cases h with
    | look _ _ mem => simp [later,mem]
    | spend x M => simp [later]

/-- Comparison is on exposed programs. In particular no equality
decision on all mathematical functions is assumed. -/
abbrev Compare (R : Q → Type) (A : Type) := Program Q R A → Program Q R A → Bool

def Honest (same : Compare R A) := ∀ p r, same p r = true → p = r

abbrev Jobs (R : Q → Type) (q : Q) (X : Type) := List (R q × Multiset X)

variable (same : Compare R A) {q : Q} (k : R q → Program Q R A)

def insert (M : Multiset X) (jobs : Jobs R q X) (v : R q) : Jobs R q X :=
  match later M (use q v) with
  | none => jobs
  | some U =>
    if jobs.any (fun j => same (k j.1) (k v) && decide (j.2 = U)) then jobs
    else (v,U)::jobs

def children (M : Multiset X) : Jobs R q X :=
  (menu q).foldl (insert use same k M) []

theorem supported (M : Multiset X) (v : R q) (U : Multiset X)
    (h : (v,U) ∈ children menu use same k M) :
    v ∈ menu q ∧ Request.Step (use q v) M U := by
  have invariant (ys : List (R q)) (jobs : Jobs R q X)
      (here : (v,U) ∈ ys.foldl (insert use same k M) jobs) :
      (v,U) ∈ jobs ∨ v ∈ ys ∧ later M (use q v) = some U := by
    induction ys generalizing jobs with
    | nil => exact .inl here
    | cons r rs ih =>
      rcases ih _ here with prior | more
      · unfold insert at prior
        split at prior
        · exact .inl prior
        · rename_i rest hit
          split at prior
          · exact .inl prior
          · rcases List.mem_cons.mp prior with eq|before
            · cases eq; exact .inr ⟨List.mem_cons_self,hit⟩
            · exact .inl before
      · exact .inr ⟨List.mem_cons_of_mem _ more.1,more.2⟩
  rcases invariant _ [] h with missing|ok
  · contradiction
  · exact ⟨ok.1,(later_iff ..).mp ok.2⟩

theorem kept (M : Multiset X) (jobs : Jobs R q X) (xs : List (R q)) :
    jobs ⊆ xs.foldl (insert use same k M) jobs := by
  induction xs generalizing jobs with
  | nil => exact List.Subset.refl _
  | cons v xs ih =>
    apply List.Subset.trans _ (ih _)
    unfold insert
    split
    · exact List.Subset.refl _
    · split
      · exact List.Subset.refl _
      · exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem enough (honest : Honest same) (M U : Multiset X) (v : R q)
    (eligible : v ∈ menu q) (uses : Request.Step (use q v) M U) :
    ∃ r, (r,U) ∈ children menu use same k M ∧ k r = k v := by
  obtain ⟨before,after,eq⟩ := List.append_of_mem eligible
  unfold children
  rw [eq,List.foldl_append,List.foldl_cons]
  let jobs := before.foldl (insert use same k M) []
  have part : ∃ r, (r,U) ∈ insert use same k M jobs v ∧ k r = k v := by
    unfold insert
    rw [(later_iff ..).mpr uses]
    dsimp only
    split
    · rename_i hit
      obtain ⟨⟨r,N⟩,mem,check⟩ := List.any_eq_true.mp hit
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨yes,rfl⟩ := check
      exact ⟨r,mem,honest _ _ yes⟩
    · exact ⟨v,List.mem_cons_self,rfl⟩
  obtain ⟨r,mem,h⟩ := part
  exact ⟨r,kept _ _ _ _ _ _ mem,h⟩

variable [DecidableEq A]

def specialize : Program Q R A → Multiset X → List (WaveDemand.Offer X A)
  | .ret a,_ => [(WaveDemand.empty,a)]
  | .fail,_ => []
  | .choose p r,M => WaveDemand.minimize (specialize p M ++ specialize r M)
  | .ask _ k,M => WaveDemand.minimize ((children menu use same k M).flatMap fun j =>
     (specialize (k j.1) j.2).map (prepend (use _ j.1)))

/-- The selected program can be run at a different inventory; if it
succeeds it still describes a legal path. It may now omit an answer.
No correctness assumption on the sharing test is needed here. -/
theorem sound (p : Program Q R A) (M U : Multiset X) (a : A) (N : Multiset X) :
    visible (specialize menu use same p M) U a N →
      ∃ ts, Journey menu use p U (ts,a) N := by
  induction p generalizing M U with
  | ret x => exact (correct menu use (.ret x) U a N).mp
  | fail => exact (correct menu use .fail U a N).mp
  | choose p r ip ir =>
    rw [specialize,minimize_iff,append_iff]
    rintro (l|r)
    · obtain ⟨ts,d⟩ := ip _ _ l
      exact ⟨ts,.left d⟩
    · obtain ⟨ts,d⟩ := ir _ _ r
      exact ⟨ts,.right d⟩
  | ask q k ih =>
    rw [specialize,minimize_iff,union_iff]
    rintro ⟨⟨r,V⟩,mem,hit⟩
    obtain ⟨W,step,d⟩ := (prepend_iff ..).mp hit
    obtain ⟨ts,run⟩ := ih r V W d
    exact ⟨_,.ask r (supported _ _ _ _ _ _ _ mem).1 step run⟩

theorem complete (honest : Honest same) (p : Program Q R A)
    (M : Multiset X) (a : A) (N : Multiset X) :
    visible (specialize menu use same p M) M a N ↔
      ∃ ts, Journey menu use p M (ts,a) N := by
  refine ⟨sound _ _ _ _ _ _ _ _,?_⟩
  induction p generalizing M with
  | ret x => exact (correct menu use (.ret x) M a N).mpr
  | fail => exact (correct menu use .fail M a N).mpr
  | choose p r ip ir =>
    rw [specialize,minimize_iff,append_iff]
    rintro ⟨ts,j⟩
    cases j with
    | left d => exact .inl (ip M ⟨ts,d⟩)
    | right d => exact .inr (ir M ⟨ts,d⟩)
  | ask q k ih =>
    rw [specialize,minimize_iff,union_iff]
    rintro ⟨ts,j⟩
    cases j with
    | @ask _ _ _ V u _ r listed step run =>
      obtain ⟨v,mem,eq⟩ := enough menu use same k honest M V r listed step
      have actual := (supported _ _ _ _ _ _ _ mem).2
      refine ⟨(v,V),mem,(prepend_iff ..).mpr ⟨V,actual,ih v V ⟨u.1,?_⟩⟩⟩
      rw [eq]
      exact run

end Mettapedia.Languages.MeTTa.Relay.RequestPaths.Outcome.Live
