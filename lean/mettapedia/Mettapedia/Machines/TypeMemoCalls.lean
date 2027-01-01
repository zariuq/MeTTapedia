module

public import Mettapedia.Machines.TypeMemo

/-!
# Adaptive checking with optional interning

Policies can depend on previous successes or a prediction of future
demand. A query may select later arguments, return an error or take
a different branch after an error. For a finite tree of such calls,
the observation is unchanged for every policy. A policy which never
interns an unrequested value bounds closure creation by the number
of value demands along the actual path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TypeMemo

open ReadOnlyQuery

variable {K T V E A : Type}

abbrev Routine (K T V E A : Type) := Program (Query K) (Reply E T V) A
abbrev Retain (K T V : Type) := Table K T V → Query K → Bool

structure Outcome (K T V A : Type) where
  result : A
  table : Table K T V
  closes : Nat
  searches : Nat

def needs (calls : Reads (Query K) (Reply E T V)) : Nat :=
  (calls.filter (fun kv => kv.1.value)).length

variable [DecidableEq K]

def execute (a : Procedure K T V E) (keep : Retain K T V) (cache : Table K T V) :
    Routine K T V E A → Outcome K T V A
  | .pure v => ⟨v,cache,0,0⟩
  | .read q next =>
    let step := resolve a cache q (keep cache q)
    let rest := execute a keep step.table (next step.reply)
    ⟨rest.result, rest.table, step.closes + rest.closes, step.searches + rest.searches⟩

variable {a : Procedure K T V E} {cache : Table K T V} {keep : Retain K T V}

theorem one_search (a : Procedure K T V E) (cache : Table K T V) (q : Query K) (save : Bool) :
    let r := resolve a cache q save
    r.closes ≤ r.searches ∧ r.searches ≤ 1 := by
  simp only [resolve]
  split
  · exact ⟨le_rfl, Nat.zero_le _⟩
  · split
    · exact ⟨Nat.zero_le _, le_rfl⟩
    · split
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨Nat.zero_le _, le_rfl⟩

theorem execute_spec (keep : Retain K T V) (p : Routine K T V E A) (initial : Valid a cache) :
    let r := execute a keep cache p
    r.result = (run (answer a) p).answer ∧ Valid a r.table ∧
      r.closes ≤ r.searches ∧ r.searches ≤ (run (answer a) p).reads.length := by
  induction p generalizing cache with
  | pure => exact ⟨rfl, initial, le_rfl, le_rfl⟩
  | read q next ih =>
    obtain ⟨reply, stored, _⟩ := resolve_spec initial q (keep cache q)
    obtain ⟨calls, once⟩ := one_search a cache q (keep cache q)
    obtain ⟨right, after, fewer, cost⟩ := ih (answer a q) stored
    simp only [execute, run, reply, List.length_cons]
    exact ⟨right, after, Nat.add_le_add calls fewer,
      (Nat.add_le_add once cost).trans (le_of_eq (Nat.add_comm ..))⟩

theorem limit_closures (p : Routine K T V E A) (initial : Valid a cache)
    (selective : ∀ t q, q.value = false → keep t q = false) :
    (execute a keep cache p).closes ≤ needs (run (answer a) p).reads := by
  induction p generalizing cache with
  | pure => exact le_rfl
  | read q next ih =>
    obtain ⟨reply, stored, _⟩ := resolve_spec initial q (keep cache q)
    have later := ih (answer a q) stored
    obtain ⟨calls, once⟩ := one_search a cache q (keep cache q)
    simp only [execute, run, reply]
    cases want : q.value with
    | false =>
      rw [selective _ _ want, type_only _ _ _ want, Nat.zero_add]
      rw [selective _ _ want] at later
      simpa only [needs, List.filter_cons, want, Bool.false_eq_true, ite_false] using later
    | true =>
      simp only [needs, List.filter_cons, want, ite_true, List.length_cons]
      exact (Nat.add_le_add (calls.trans once) later).trans (le_of_eq (Nat.add_comm ..))

theorem independent (p : Routine K T V E A) {other : Table K T V}
    (initial : Valid a cache) (second : Valid a other) (left right : Retain K T V) :
    (execute a left cache p).result = (execute a right other p).result :=
  (execute_spec left p initial).1.trans (execute_spec right p second).1.symm

end Mettapedia.Machines.TypeMemo
