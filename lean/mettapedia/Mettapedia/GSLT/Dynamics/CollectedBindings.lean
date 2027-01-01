module

public import Mettapedia.GSLT.Dynamics.NestedCollection

/-!
# When a match may publish just its values

Names below are binding identities after scope resolution. A caller
observes a value and any outside names it can still ask for. No private
assignment can change that observation once a value is materialized.
The converse already holds for two possible binding values.

Counting occurrences in the whole clause and the inner collection is a
sufficient static test. The counts must both be available. A limit on a
traversal is not a count. Aliases, constraints, effects and reads through
an escaped handle must be included among the external observations before
using this result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.Collapse.Bindings

variable {N X V : Type} [DecidableEq N]

/-- A row has been resolved. It adds bindings only for the names in its
pattern. Outside those names the caller keeps its environment. -/
def bind (fields : List N) (caller row : N → V) (x : N) : V :=
  if x ∈ fields then row x else caller x

def look (reads : List N) (env : N → V) : List V := reads.map env

theorem private_iff (fields reads : List N) :
    (∀ caller row : N → Bool, look reads (bind fields caller row) = look reads caller) ↔
      ∀ x ∈ reads, x ∉ fields := by
  constructor
  · intro same x asked localName
    have force := List.map_inj_left.mp (same (fun _ => false) (fun _ => true)) x asked
    simp [bind, localName] at force
  · intro no caller row
    exact List.map_congr_left (fun x hx => ite_eq_right (no x hx))

/-- The selected observer sees repeated answers and their bindings, in
the order in which the source made them available. -/
def observe (reads : List N) (xs : List (Obs X (N → V))) : List (X × List V) :=
  collapseWith (Collect (X × List V) Unit)
    (xs.map fun o => ⟨(o.answer, look reads o.receipt), o.multiplicity, ()⟩)

theorem forget_private (fields reads : List N) (caller : N → V)
    (no : ∀ x ∈ reads, x ∉ fields) (xs : List (Obs X (N → V))) :
    observe reads (Publication.mapReceipts (bind fields caller) xs) =
      observe reads (Publication.mapReceipts (fun _ => caller) xs) := by
  unfold observe Publication.mapReceipts
  rw [List.map_map,List.map_map]
  apply congrArg
  apply List.map_congr_left
  intro o _
  have restriction : look reads (bind fields caller o.receipt) = look reads caller :=
    List.map_congr_left fun x hx => ite_eq_right (no x hx)
  simp only [Function.comp_apply,restriction]

/-- A partial occurrence counter can stop on an unhandled constructor,
a stack limit, or a work limit. Only exact completed counts are used. -/
def isolated (total here : Option ℕ) : Bool :=
  match total, here with
  | some n, some m => n == m
  | _, _ => false

def checkedCount (limit : ℕ) (x : N) (names : List N) : Option ℕ :=
  if names.length ≤ limit then some (names.count x) else none

theorem isolated_iff (limit : ℕ) (x : N) (before inside after : List N) :
    isolated (checkedCount limit x (before ++ inside ++ after))
      (checkedCount limit x inside) = true ↔
    (before ++ inside ++ after).length ≤ limit ∧ x ∉ before ++ after := by
  simp only [checkedCount,List.length_append, List.mem_append]
  split_ifs
  · simp only [isolated, beq_iff_eq, List.count_append, not_or, ← List.count_eq_zero]
    omega
  · omega
  · exact iff_of_false (by simp [isolated]) (fun h => by have := h.1; omega)
  · exact iff_of_false (by simp [isolated]) (fun h => by have := h.1; omega)

/-- Permission on every named field suffices. No completed counts for
other names are needed. The prefix includes arguments of the equation. -/
theorem projection (limit : ℕ) (before inside after fields : List N)
    (ok : ∀ x ∈ fields, isolated (checkedCount limit x (before ++ inside ++ after))
      (checkedCount limit x inside) = true)
    (caller : N → V) (xs : List (Obs X (N → V))) :
    observe (before ++ after) (Publication.mapReceipts (bind fields caller) xs) =
      observe (before ++ after) (Publication.mapReceipts (fun _ => caller) xs) := by
  apply forget_private
  exact fun x read field => ((isolated_iff _ _ _ _ _).mp (ok x field)).2 read

/-- Both traversals can exceed the limit while an outside use survives.
Comparing two identical failure codes would lose that binding. -/
theorem cutoff_collision (n : ℕ) :
    let inner := List.replicate (n+1) true
    let all := inner ++ [true]
    checkedCount n true all = checkedCount n true inner ∧
    isolated (checkedCount n true all) (checkedCount n true inner) = false ∧
    look [true] (bind [true] (fun _ => false) (fun _ => true)) ≠
      look [true] (fun _ => false) := by
  simp [checkedCount,isolated,look,bind]
  omega

end Mettapedia.GSLT.Dynamics.Collapse.Bindings
