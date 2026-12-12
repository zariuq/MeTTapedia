module

public import Mettapedia.GSLT.Compilation.DemandReachability

/-! # Breadth-first expansion of newly discovered object rows

A positive reachability query at a fixed clause fuel has a fixed ordered
successor list for each state. Every state that reached an earlier round
has already contributed all its successors. Expanding just the new states
produces the same list, including its order of first discovery. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DemandFrontier
variable {X : Type} [DecidableEq X]

private theorem distinct_eraseDups (xs : List X) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,distinct_eraseDups _⟩
    simp [List.mem_eraseDups]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem normalize {xs : List X} (unique : xs.Nodup) : xs.eraseDups = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    rw [List.eraseDups_cons]
    have unchanged : (rest.filter fun v => !(v == x)) = rest := by
      apply List.filter_eq_self.mpr
      intro v member
      have distinct : v ≠ x := fun eq => absent (eq ▸ member)
      simp [distinct]
    rw [unchanged,ih tail]

/-- Search only the pending frontier. Each newly discovered state appears
in its first parent's position, even if several parents discover it at once. -/
def visit (next : X → List X) : Nat → List X → List X → List X
  | 0, closed, pending => closed ++ pending
  | _+1, closed, [] => closed
  | n+1, closed, x :: xs =>
    let seen := closed ++ (x :: xs)
    let fresh := ((x :: xs).flatMap next).removeAll seen
    visit next n seen fresh.eraseDups

def layer (next : X → List X) (seen : List X) := (seen ++ seen.flatMap next).eraseDups

private theorem round_eq (next : X → List X) (closed pending : List X) (unique : (closed ++ pending).Nodup)
    (expanded : ∀ x ∈ closed, ∀ y ∈ next x, y ∈ closed ++ pending) :
    layer next (closed ++ pending) =
      (closed ++ pending) ++ ((pending.flatMap next).removeAll (closed ++ pending)).eraseDups := by
  have inside : ((closed.flatMap next).removeAll (closed ++ pending)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y h
    obtain ⟨found,absent⟩ := List.mem_filter.mp h
    obtain ⟨x,prior,child⟩ := List.mem_flatMap.mp found
    have mem := expanded x prior y child
    simp [mem] at absent
  unfold layer
  rw [List.eraseDups_append,normalize unique,List.flatMap_append]
  simp only [List.removeAll,List.filter_append] at inside ⊢
  rw [inside,List.nil_append]

private theorem visit_eq (next : X → List X) (n : Nat) (closed pending : List X) (unique : (closed ++ pending).Nodup)
    (expanded : ∀ x ∈ closed, ∀ y ∈ next x, y ∈ closed ++ pending) :
    visit next n closed pending = (layer next)^[n] (closed ++ pending) := by
  induction n generalizing closed pending with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have update := round_eq next closed pending unique expanded
    cases pending with
    | nil =>
      have fixed : layer next closed = closed := by simpa using update
      simp only [visit,List.append_nil,fixed]
      exact (Function.iterate_fixed fixed n).symm
    | cons x xs =>
      let seen := closed ++ x :: xs
      let fresh := (((x :: xs).flatMap next).removeAll seen).eraseDups
      change visit next n seen fresh = _
      rw [update]
      apply ih
      · change layer next seen = seen ++ fresh at update
        rw [←update]
        exact distinct_eraseDups _
      · intro a member b child
        by_cases present : b ∈ seen
        · exact List.mem_append_left _ present
        · rcases List.mem_append.mp member with before | here
          · exact (present (expanded _ before _ child)).elim
          · apply List.mem_append_right
            simpa [fresh,List.mem_eraseDups,List.removeAll,present] using
              (List.mem_flatMap.mpr ⟨a,here,child⟩ : b ∈ (x :: xs).flatMap next)

def run (next : X → List X) (start : X) (depth : Nat) := visit next depth [] [start]

theorem run_eq (next : X → List X) (start : X) (depth : Nat) :
    run next start depth = (layer next)^[depth] [start] :=
  visit_eq next depth [] [start] (by simp) (by simp)

open DemandSaturation (AnswerSource)
open Uniform.DemandTransformation (Clause)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)

def explore {R : Relations} (source : AnswerSource R) (program : List Clause) (moves : List Nat)
    (fuel : Nat) (start : Expr) (depth : Nat) : List Expr :=
  run (fun row => DemandRunner.successors source program moves row fuel) start depth

/-- The compiler can execute the frontier queue at every use of the original
reachability semantics. The equality is of ordered lists for every budget. -/
@[csimp] theorem explore_eq : @DemandReachability.explore = @explore := by
  funext R source program moves fuel start depth
  unfold explore
  rw [run_eq]
  induction depth with
  | zero => rfl
  | succ depth ih => rw [Function.iterate_succ_apply',← ih]; rfl

end Mettapedia.GSLT.Compilation.DemandFrontier
