module

public import Mettapedia.Machines.ImageCapacity

/-!
# Shared prefixes of requests for image comparisons

A policy sees the current comparison and any children it generates.
It does not see the rest of the caller's work list. Equal request
prefixes therefore put the policy in the same state, even across
different starting work lists. A key needed by any possible suffix
must still be held at that point if all suffixes are to be optimal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Machine

open Reuse

variable {V T L State : Type} {M : Machine T V L} {h : History V State}
  {s : State} {work xs qs : List (V × V)} {n cap : Nat}

/-- The state update on a request depends only on the current state
and the request. The default for an impossible expansion is immaterial
on a successful comparison. -/
def tick (M : Machine T V L) (h : History V State) (s : State) (p : V × V) :=
  h.record s p ((M.schedule h s p).getD [])

variable [DecidableEq V] {past : Finset (V × V)} {charge : V × V → Bool}

private theorem from_before {p : V × V} {tail : List (V × V)}
    (earlier : ∀ a ∈ h.entries s, a ∈ past) :
    ∀ q ∈ h.entries (h.record s p tail), q ∈ insert p past := by
  intro q stored
  rcases h.kept stored with rfl | old
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (earlier q old)

private theorem next_keys {p : V × V}
    (once : ((p :: xs).filter charge).Nodup)
    (fresh : ∀ q ∈ (p :: xs).filter charge, q ∉ past) :
    (xs.filter charge).Nodup ∧ ∀ q ∈ xs.filter charge, q ∉ insert p past := by
  have absent : p ∉ xs.filter charge := by
    intro inc
    have paid := (List.mem_filter.mp inc).2
    simp [paid,inc] at once
  refine ⟨by cases test : charge p <;> simpa [test,absent] using once, ?_⟩
  intro q member prev
  rcases Finset.mem_insert.mp prev with rfl | known
  · exact absent member
  obtain ⟨inc,paid⟩ := List.mem_filter.mp member
  exact fresh q (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ inc,paid⟩) known

theorem Requests.across (key : h.Exact) (space : h.Capacity cap) (silent : M.FreeLeaves charge)
    (plan : M.Requests past work qs) (run : M.Cost h s work xs n)
    (once : (xs.filter charge).Nodup) (fresh : ∀ p ∈ xs.filter charge, p ∉ past)
    (earlier : ∀ p ∈ h.entries s, p ∈ past)
    (left right : List (V × V)) (parts : qs = left ++ right) :
    ∀ p ∈ live charge (past ∪ left.toFinset) right, p ∈ h.entries (left.foldl (M.tick h) s) := by
  induction left generalizing qs s n xs past work with
  | nil =>
    subst qs
    simpa using (Requests.lower key space silent plan run once fresh earlier).1
  | cons p left ih =>
    subst qs
    rw [List.foldl_cons,List.toFinset_cons,Finset.union_insert,← Finset.insert_union]
    cases run with
    | empty => cases plan
    | @hit s q old tail ys steps found rest =>
      have seen : q ∈ past := key old q ⟨s,found⟩ ▸ earlier old (h.found found)
      cases plan with
      | hit _ more =>
        rw [tick,schedule,found]
        apply ih _ rest (by exact once) _ (from_before earlier) rfl
        · rwa [Finset.insert_eq_of_mem seen]
        · rwa [Finset.insert_eq_of_mem seen]
      | first no => exact (no seen).elim
    | @visit s q tail children ys steps miss step rest =>
      have facts := next_keys once fresh
      cases plan with
      | hit seen more =>
        have free : charge p = false :=
          Bool.eq_false_iff.mpr fun paid => fresh p (List.mem_filter.mpr ⟨List.mem_cons_self,paid⟩) seen
        obtain rfl := silent p free children step
        rw [tick,schedule,miss]
        simp only [step,Option.getD_some]
        exact ih (by rwa [Finset.insert_eq_of_mem seen]) rest facts.1 facts.2 (from_before earlier) rfl
      | first _ expected more =>
        obtain rfl := Option.some.inj (step.symm.trans expected)
        rw [tick,schedule,miss]
        simp only [step,Option.getD_some]
        exact ih more rest facts.1 facts.2 (from_before earlier) rfl

end Mettapedia.Machines.ImageAgreement.Machine
