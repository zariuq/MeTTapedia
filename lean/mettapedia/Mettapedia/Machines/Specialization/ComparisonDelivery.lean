module

public import Mettapedia.Machines.Specialization.CallDelivery

/-!
# Branching on a delivered comparison

A bounded lookup follows singleton result definitions. A comparison can
also get stuck, so only a delivered truth value selects an arm. The
calculation covers a producer in a fresh binding or in the condition
position itself. A rigid key does not certify the number of returns.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.ComparisonDelivery

open Mettapedia.Languages.MeTTa.PeTTa.CheckedCardinality
open Mettapedia.GSLT.Dynamics.ContextualQuery (Key)
open CallObservation CallDelivery

variable {N E T F B S : Type}

/-- Check only the chain of calls demanded by the consumer. -/
def follow (rules : N → List (Origin N)) : Nat → Origin N → Bool
  | 0, _ => false
  | _ + 1, .rigid => true
  | n + 1, .invoke f =>
    match rules f with
    | [body] => follow rules n body
    | _ => false
  | _ + 1, _ => false

variable {rules : N → List (Origin N)} {root : Origin N} {steps : Nat}

theorem finite_return (ok : follow rules steps root = true)
    {k : Option (Key T)} (produced : Returns rules root k) : ∃ v, k = some v := by
  induction steps generalizing root with
  | zero => simp [follow] at ok
  | succ n ih =>
    cases produced with
    | rigid v => exact ⟨v, rfl⟩
    | «variable» | left | right => simp [follow] at ok
    | @invoke f body key member inner =>
      rw [follow] at ok
      split at ok
      · rename_i rhs single
        rw [single, List.mem_singleton] at member
        subst body
        exact ih ok inner
      · contradiction

/-- A direct choice retains the actual packet environment. A stuck
comparison is handed to the caller, even in a two-arm conditional. -/
def branch (yes no : B) (p : Packet E T) : Option (E × B) :=
  match p.2 with
  | some (.truth v) => some (p.1, if v then yes else no)
  | _ => none

theorem reached_branch (ok : follow rules steps root = true)
    {p : Packet E T} (received : Returns rules root p.2)
    (yes no : B) (unifyOpen : E → Option (E × B)) :
    branch yes no p = reference unifyOpen [(true, yes), (false, no)] p := by
  obtain ⟨v, hv⟩ := finite_return ok received
  simp only [branch, reference, hv]
  cases v with
  | truth b => cases b <;> rfl
  | stuck => rfl

theorem delivered_prefix (ok : follow rules steps root = true)
    {body : Expr (Packet E T) F} (deriv : Origins rules body root)
    (world : F → List (Packet E T)) (run : RunObservation S (Packet E T))
    (seen : run.answerOccurrences <+: evaluate world body)
    (yes no : B) (unifyOpen : E → Option (E × B)) :
    consume (branch yes no) run =
      consume (reference unifyOpen [(true, yes), (false, no)]) run := by
  unfold consume
  congr 1
  apply List.map_congr_left
  rintro ⟨p, path⟩ h
  have observed : p ∈ run.answerOccurrences :=
    List.mem_map.mpr ⟨(p, path), h, rfl⟩
  rw [reached_branch ok (p := p) (origins_sound deriv world p (seen.subset observed))
    yes no unifyOpen]

/-- Passing through a fresh lexical slot reads its own producer once.
The continuation owns the handling of an absent selection. In particular
it can preserve a stuck call or a type diagnostic. -/
theorem lexical (ok : follow rules steps root = true)
    {body : Expr (Packet E T) F} (deriv : Origins rules body root)
    (world : F → List (Packet E T)) (yes no : B)
    (unifyOpen : E → Option (E × B))
    (next : Packet E T → Option (E × B) → Expr (Packet E T) F) :
    evaluate world (.sequence body (fun p => next p (branch yes no p))) =
    evaluate world (.sequence body (fun p =>
      next p (reference unifyOpen [(true, yes), (false, no)] p))) := by
  simp only [evaluate]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p h
  rw [reached_branch ok (p := p) (origins_sound deriv world p h) yes no unifyOpen]

open ReadOnlyQuery (Program run Agrees run_eq_of_agrees)

/-- Materialize only the definitions inspected by the bounded traversal.
The complete lookup result is a dependency even if the lookup fails. -/
def inspect : Nat → Origin N → Program N (List (Origin N)) Bool
  | 0, _ => .pure false
  | _ + 1, .rigid => .pure true
  | n + 1, .invoke f => .read f fun alternatives =>
    match alternatives with
    | [body] => inspect n body
    | _ => .pure false
  | _ + 1, _ => .pure false

theorem inspect_correct (env : N → List (Origin N)) (depth : Nat) (source : Origin N) :
    (run env (inspect depth source)).answer = follow env depth source ∧
    (run env (inspect depth source)).reads.length ≤ depth := by
  induction depth generalizing source with
  | zero => simp [run, inspect, follow]
  | succ n ih =>
    cases source with
    | invoke f =>
      cases h : env f with
      | nil => simp [inspect, run, follow, h]
      | cons a rest =>
        cases rest with
        | nil => simpa [inspect, run, follow, h] using ih a
        | cons => simp [inspect, run, follow, h]
    | _ => simp [inspect, run, follow]

/-- Reuse the comparison observer, then run the current producer. Neither
the number of packets nor the bindings of any previous invocation occur
in the validation condition. -/
theorem lexical_after_edit (old : N → List (Origin N))
    (ok : (run old (inspect steps root)).answer = true)
    (valid : Agrees rules (run old (inspect steps root)).reads)
    {body : Expr (Packet E T) F} (deriv : Origins rules body root)
    (world : F → List (Packet E T)) (yes no : B)
    (unifyOpen : E → Option (E × B))
    (next : Packet E T → Option (E × B) → Expr (Packet E T) F) :
    evaluate world (.sequence body (fun p => next p (branch yes no p))) =
    evaluate world (.sequence body (fun p =>
      next p (reference unifyOpen [(true, yes), (false, no)] p))) := by
  have kept : follow rules steps root = true := by
    rw [← (inspect_correct rules steps root).1, run_eq_of_agrees old rules _ valid, ok]
  exact lexical kept deriv world yes no unifyOpen next

theorem missing_lookup_matters :
    let before : Nat → List (Origin Nat) := fun _ => []
    let after : Nat → List (Origin Nat) := fun _ => [.rigid]
    let saved := run before (inspect 2 (.invoke 0))
    ¬ Agrees after saved.reads ∧ saved.answer ≠ follow after 2 (.invoke 0) := by
  refine ⟨fun h => ?_, by decide⟩
  have changed := h (0, []) (by simp [inspect, run])
  contradiction

theorem unrelated_definition :
    let old : Nat → List (Origin Nat) := fun _ => [.rigid]
    let current : Nat → List (Origin Nat) := fun f => if f = 1 then [.variable] else [.rigid]
    let saved := run old (inspect 2 (.invoke 0))
    Agrees current saved.reads ∧ saved.answer = true := by
  simp [Agrees, run, inspect]

theorem empty_is_not_a_value (w : F → List (Packet E T)) (p : Packet E T) :
    evaluate w (.sequence .failure (fun _ => .ret p)) ≠
      evaluate w (.sequence (.ret p) (fun _ => .ret p)) := by
  simp [evaluate]

theorem alternate_return :
    let before : Nat → List (Origin Nat) := fun _ => [.rigid]
    let after : Nat → List (Origin Nat) := fun _ => [.rigid, .variable]
    follow before 2 (.invoke 0) = true ∧ follow after 2 (.invoke 0) = false ∧
    Returns after (.invoke 0) (none : Option (Key Nat)) := by
  exact ⟨by decide, by decide, .invoke (body := .variable) (by simp) (.variable _)⟩

theorem stuck_is_not_false (e : E) (t : T) (yes no : B) :
    branch yes no (e, some (.stuck t)) ≠ some (e, no) := by
  simp [branch]

end Mettapedia.Machines.Specialization.ComparisonDelivery
