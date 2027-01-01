module

public import Mettapedia.Machines.TypeMemoDemand

/-!
# Interleaving questions to the type table

A validated term and its type can arrive in either order. The client
may branch on errors and retry. A policy can evict the answer for
the current key at any call. The work bound counts the two different
requests to the service, including on failure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TypeMemo.Demand

open ReadOnlyQuery (Program run)

variable {K T V E A : Type}

abbrev Routine (K T E A : Type) := Program (K × Ask) (Except E (Option T)) A
abbrev Cache (K T : Type) := K → Row T
abbrev Policy (K T : Type) := Cache K T → K → Ask → Bool

structure Result (K T A : Type) where
  answer : A
  cache : Cache K T
  checks : Nat
  types : Nat

def Valid (a : Procedure K T V E) (table : Cache K T) : Prop :=
  ∀ k, Good a k (table k)

def reply (a : Procedure K T V E) (q : K × Ask) := reference a q.1 q.2

variable {a : Procedure K T V E} {cache : Cache K T} {test : K → Except E (Option T)}

/-- Validation alone incurs no type request. A cached type is
enough only when no unfulfilled check remains. -/
theorem charges (a : Procedure K T V E) (test : K → Except E (Option T))
    (k : K) (q : Ask) (row : Row T) :
    let r := resolve a test k q row
    r.checks = (q.check && !row.verified).toNat ∧
    r.types = (q.want && !row.known.isSome).toNat := by
  rcases row with ⟨verified, known⟩
  cases verified <;> cases known <;> cases q <;>
    simp only [resolve, enough, missing, Ask.check, Ask.want, Option.isSome_none,
      Option.isSome_some, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true] <;>
    first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩

variable [DecidableEq K]

def execute (a : Procedure K T V E) (test : K → Except E (Option T)) (keep : Policy K T)
    (table : Cache K T) : Routine K T E A → Result K T A
  | .pure x => ⟨x, table, 0, 0⟩
  | .read q next =>
    let step := resolve a test q.1 q.2 (table q.1)
    let row := if keep table q.1 q.2 then step.row else empty
    let tail := execute a test keep (Function.update table q.1 row) (next step.answer)
    ⟨tail.answer, tail.cache, step.checks + tail.checks, step.types + tail.types⟩

variable {keep : Policy K T}

theorem update_valid (valid : Valid a cache) (k : K) {row : Row T} (good : Good a k row) :
    Valid a (Function.update cache k row) := by
  intro j
  by_cases same : j = k
  · subst j; simpa using good
  · simpa [same] using valid j

def count (ask : Ask → Bool) (qs : List ((K × Ask) × Except E (Option T))) : Nat :=
  (qs.filter fun q => ask q.1.2).length

theorem execute_spec (client : Routine K T E A) (valid : Valid a cache)
    (correct : ∀ k, test k = reference a k .validate) :
    let r := execute a test keep cache client
    let observed := run (reply a) client
    r.answer = observed.answer ∧ Valid a r.cache ∧
    r.checks ≤ count Ask.check observed.reads ∧ r.types ≤ count Ask.want observed.reads := by
  induction client generalizing cache with
  | pure => exact ⟨rfl, valid, le_rfl, le_rfl⟩
  | read q next ih =>
    let step := resolve a test q.1 q.2 (cache q.1)
    let row := if keep cache q.1 q.2 then step.row else empty
    obtain ⟨agrees, good⟩ := resolve_spec q.2 (valid q.1) (correct q.1)
    have stored : Good a q.1 row := by
      unfold row
      split
      · exact good
      · exact empty_good _ _
    obtain ⟨ans, result, checks, types⟩ := ih (reply a q) (update_valid valid q.1 stored)
    obtain ⟨check, synth⟩ := charges a test q.1 q.2 (cache q.1)
    rw [execute]
    simp only [agrees, reply, run] at ans result checks types ⊢
    dsimp only [row, step] at ans result checks types
    refine ⟨ans, result, ?_, ?_⟩
    · rw [check]
      cases tag : q.2.check <;> cases h : (cache q.1).verified <;>
        simp only [count, List.filter_cons, tag, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons, Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
          Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_comm] at checks ⊢ <;> omega
    · rw [synth]
      cases tag : q.2.want <;> cases h : (cache q.1).known.isSome <;>
        simp only [count, List.filter_cons, tag, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons, Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
          Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_comm] at types ⊢ <;> omega

end Mettapedia.Machines.TypeMemo.Demand
