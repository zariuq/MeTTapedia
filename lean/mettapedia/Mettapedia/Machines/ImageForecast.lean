module

public import Mettapedia.Machines.ImageCuts

/-!
# Comparing images with an unknown continuation

The initial information is a finite language of possible requests.
Each request narrows the possible suffixes. The live set at a prefix
is the union of the keys that could be needed by any remaining suffix.
The entire language may be compiled into one finite control graph.
The current control state and the live comparison table are distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

namespace Forecast
variable {K : Type} [DecidableEq K] {book : List (List K)} {p q : K} {left right : List K}

def advance (candidates : List (List K)) (p : K) :=
  candidates.filterMap fun xs =>
    match xs with
    | [] => none
    | k :: rest => if k = p then some rest else none

@[simp] theorem next : right ∈ advance book p ↔ p :: right ∈ book := by
  induction book with
  | nil => simp [advance]
  | cons xs decisions ih =>
    unfold advance at *
    cases xs with
    | nil => simpa using ih
    | cons k rest =>
      by_cases h : k = p
      · simp [h,ih]
      · simp [h,Ne.symm h,ih]

theorem after : right ∈ left.foldl advance book ↔ left ++ right ∈ book := by
  induction left generalizing book with
  | nil => simp
  | cons p tail ih => rw [List.foldl_cons,ih,next,List.cons_append]

variable (charge : K → Bool)

def required (past : Finset K) (book : List (List K)) :=
  Reuse.live charge past book.flatten

/-- Membership needs only one possible future occurrence. -/
theorem required_iff {past : Finset K} :
    q ∈ required charge past book ↔ q ∈ past ∧ charge q ∧ ∃ more ∈ book, q ∈ more := by
  simp only [required,Reuse.mem_live,List.mem_flatten]
  tauto

theorem update (past : Finset K) (book : List (List K)) (p : K) :
    required charge (insert p (required charge past book)) (advance book p) =
      required charge (insert p past) (advance book p) := by
  ext q
  simp only [required_iff,Finset.mem_insert,next]
  constructor
  · rintro ⟨hit,some,future⟩
    exact ⟨hit.imp_right And.left,some,future⟩
  · rintro ⟨hit,some,future⟩
    refine ⟨hit.imp_right fun old => ⟨old,some,?_⟩,some,future⟩
    obtain ⟨more,seen,needed⟩ := future
    exact ⟨p :: more,seen,List.mem_cons_of_mem _ needed⟩

def Fits (cap : Nat) (past : Finset K) (book : List (List K)) :=
  ∀ prior : List K,
    (required charge (past ∪ prior.toFinset) (prior.foldl advance book)).card ≤ cap

variable {charge} {cap : Nat} {past : Finset K}

theorem Fits.current (size : Fits charge cap past book) :
    (required charge past book).card ≤ cap := by
  simpa using size []

theorem Fits.step (size : Fits charge cap past book) (p : K) :
    Fits charge cap (insert p past) (advance book p) := by
  intro prior
  simpa [Finset.insert_union,Finset.union_insert] using size (p :: prior)

end Forecast

namespace Machine
open Forecast

variable {V T L State : Type} [DecidableEq V] {M : Machine T V L}
  {h : History V State} {cap : Nat} {book : List (List (V × V))} {charge : V × V → Bool}

def Covers (M : Machine T V L) (book : List (List (V × V))) :=
  ∀ qs ∈ book, ∃ work, M.Requests ∅ work qs

/-- A single policy starting at a single state must work on every
member, with no advance notice of which member will be presented. -/
def Uniform (M : Machine T V L) (charge : V × V → Bool)
    (book : List (List (V × V))) (h : History V State) :=
  ∀ qs ∈ book, ∀ work, M.Requests ∅ work qs →
    ∃ ys spent, M.Cost h h.start work ys spent ∧ (ys.filter charge).Nodup

theorem necessary (possible : M.Covers book) (silent : M.FreeLeaves charge)
    (key : h.Exact) (size : h.Capacity cap) (all : M.Uniform charge book h) :
    Fits charge cap ∅ book := by
  intro prior
  apply History.Capacity.bounds size (s := prior.foldl (M.tick h) h.start)
  intro p needed
  obtain ⟨used,paid,rest,found,later⟩ := (required_iff _).mp needed
  have admissible := after.mp found
  obtain ⟨work,plan⟩ := possible _ admissible
  obtain ⟨ys,spent,run,once⟩ := all _ admissible work plan
  exact plan.across key size silent run once (by simp) (fun q early => (h.empty q early).elim)
    prior rest rfl p ((Reuse.mem_live _).mpr ⟨⟨used,later⟩,paid⟩)

end Machine
end Mettapedia.Machines.ImageAgreement
