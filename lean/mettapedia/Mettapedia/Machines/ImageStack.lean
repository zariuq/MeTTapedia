module

public import Mettapedia.Machines.ImageMinimum

/-!
# Stack space at minimum comparison work

The scheduling loop tests the length of the list after each pop.
At minimum work the entire sequence of these lengths is forced. An
uncached leaf may be reopened, but it contributes no new work items.
The cache space bound and this stack space bound are independent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Machine

open Reuse

variable {V T L State : Type} [DecidableEq V] {M : Machine T V L} {h : History V State}
  {past : Finset (V × V)} {s : State} {work xs qs : List (V × V)} {space n : Nat}

/-- Maximum stack length after a transition, following the first-visit
schedule. The starting list has already been supplied by the caller. -/
def peak (M : Machine T V L) (past : Finset (V × V)) (pending : Nat) :
    List (V × V) → Nat
  | [] => 0
  | p :: rest =>
    let after := (if p ∈ past then 0 else M.edges p) + (pending - 1)
    max after (peak M (insert p past) after rest)

namespace Cost

private theorem next_set {p : V × V} {q : V × V} {tail : List (V × V)}
    (earlier : ∀ a ∈ h.entries s, a ∈ past)
    (there : q ∈ h.entries (h.record s p tail)) : q ∈ insert p past := by
  rcases h.kept there with rfl | old
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (earlier q old)

/-- Read the schedule from an arbitrary exact policy attaining minimum
work. The policy need not keep any leaves. All stack allowances are
covered by the same schedule. -/
theorem profile (key : h.Exact) (run : M.Cost h s work xs n)
    (once : (xs.filter (charged M.edges)).Nodup)
    (newKeys : ∀ k ∈ xs.filter (charged M.edges), k ∉ past)
    (earlier : ∀ p ∈ h.entries s, p ∈ past) :
    ∃ qs, M.Requests past work qs ∧ n = qs.length ∧
      (∀ a, (a ∈ past ∨ a ∈ xs) ↔ (a ∈ past ∨ a ∈ qs)) ∧
      ∀ room, M.walk h room n s work = true ↔ M.peak past work.length qs ≤ room := by
  induction run generalizing past with
  | empty => exact ⟨[], .empty _, rfl, by simp, by simp [walk,peak]⟩
  | @hit s p old work xs n found run ih =>
    have seen : p ∈ past := key old p ⟨s,found⟩ ▸ earlier old (h.found found)
    obtain ⟨rest,plan,eq,same,exec⟩ := ih once newKeys (by
      intro q stored
      have inside := next_set earlier stored
      rwa [Finset.insert_eq_of_mem seen] at inside)
    refine ⟨p :: rest, .hit seen plan, by simp [eq], ?_, ?_⟩
    · intro a
      rw [same,List.mem_cons]
      by_cases sameKey : a = p
      · simp [sameKey,seen]
      · simp [sameKey]
    · intro room
      simp only [walk,schedule,found,List.length_nil,List.nil_append,peak,ite_eq_left seen,
        List.length_cons,Nat.add_sub_cancel,Nat.zero_add,Finset.insert_eq_of_mem seen,max_le_iff]
      split
      · rename_i enough
        simpa [enough] using exec room
      · simp [*]
  | @visit s p work children xs n miss step run ih =>
    have absent : p ∉ xs.filter (charged M.edges) := by
      intro inside
      have paid := (List.mem_filter.mp inside).2
      simp [paid,inside] at once
    obtain ⟨rest,plan,eq,same,exec⟩ := ih (past := insert p past)
      (by cases test : charged M.edges p <;> simpa [test,absent] using once) (by
        intro q later prev
        rcases Finset.mem_insert.mp prev with rfl | known
        · exact absent later
        obtain ⟨inc,paid⟩ := List.mem_filter.mp later
        exact newKeys q (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ inc,paid⟩) known)
        (fun _ stored => next_set earlier stored)
    have schedule : M.Requests past (p :: work) (p :: rest) ∧
        (if p ∈ past then 0 else M.edges p) = children.length := by
      by_cases known : p ∈ past
      · have free : charged M.edges p = false :=
          Bool.eq_false_iff.mpr fun paid => newKeys p (List.mem_filter.mpr ⟨List.mem_cons_self,paid⟩) known
        obtain rfl := M.free_at_leaves p free children step
        rw [Finset.insert_eq_of_mem known, List.nil_append] at plan
        exact ⟨.hit known plan,by simp [known]⟩
      exact ⟨.first known step plan, by simp [known,edges,step]⟩
    refine ⟨p :: rest, schedule.1, by simp [eq], ?_, ?_⟩
    · intro q
      simpa only [Finset.mem_insert,List.mem_cons,or_assoc,or_left_comm,or_comm] using same q
    · intro room
      have used := exec room
      rw [List.length_append] at used
      simp only [walk,Machine.schedule,miss,step,peak,schedule.2,
        List.length_cons,Nat.add_sub_cancel,max_le_iff]
      split
      · rename_i enough
        simpa [enough] using used
      · simp [*]

end Cost
end Mettapedia.Machines.ImageAgreement.Machine
