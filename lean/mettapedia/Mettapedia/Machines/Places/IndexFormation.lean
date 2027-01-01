module

public import Mettapedia.Machines.Places.SortDemand

/-!
# A bound argument at a delayed domain

A variable at index i has the sort from its declaration lifted across
i + 1 binders. Exact comparison of this place with the pending domain
can avoid both constructions. The caller retains the full check when
it has additional duties, lacks a representation or runs out of work.
The costed operation here is the one-unit visit to an index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees ImageAgreement

variable {N State : Type}

def weakened (i : Nat) (raw : Tree N) : Binders.View (Tree N) :=
  ⟨.lift (i+1), 0, raw⟩

def domain (args : List (Tree N)) (t : Tree N) : Binders.View (Tree N) :=
  ⟨.apply args, 0, t⟩

/-- An empty outer option is interruption. A completed check returns
the comparison and its updated allowance. -/
def ordinary (call : Apply N Nat) (same : Tree N → Tree N → Bool)
    (Γ : List (Tree N)) (i : Nat) (expected : Tree N) (units : Nat) : Option (Bool × Nat) := do
  let (target, available) ← compute call 0 units expected
  match available with
  | 0 => none
  | remaining+1 =>
    match Γ[i]? with
    | none => some (false, remaining)
    | some raw =>
      let (actual, rest) ← compute call 0 remaining (Term.lift 0 (i+1) raw)
      some (same actual target, rest)

theorem ordinary_quiet {Γ : List (Tree N)} {i : Nat} {raw t : Tree N} {args : List (Tree N)}
    (call : Apply N Nat) (same : Tree N → Tree N → Bool)
    (bound : Γ[i]? = some raw) (quietType : hasCall raw = false)
    (openType : quiet args 0 t = true) (n : Nat) :
    ordinary call same Γ i (fill args 0 t) (n+1) =
      some (same (form (Term.lift 0 (i+1) raw)) (form (fill args 0 t)), n) := by
  have expect := (uniform_iff _ _ _ (n+1)).mp openType call
  have actual := (both_keys call 0 n (Term.lift 0 (i+1) raw)
    (by rw [lift_calls, quietType])).1
  simp [ordinary, expect, bound, actual]

variable [DecidableEq N] (cache : History (Binders.View (Tree N)) State)
  (safe : cache.hits ⊆ Images.machine.earlyRegion)

def direct (limit : Nat) (Γ : List (Tree N)) (i : Nat) (args : List (Tree N))
    (t : Tree N) (units : Nat) : Option Nat :=
  match units, Γ[i]? with
  | remaining+1, some raw =>
    if quiet args 0 t && Images.machine.attempt cache limit limit (weakened i raw) (domain args t)
    then some remaining else none
  | _, _ => none

include safe in
theorem admitted {Γ : List (Tree N)} {i limit n k : Nat} {t : Tree N} {args : List (Tree N)}
    (ok : direct cache limit Γ i args t n = some k) :
    n = k + 1 ∧ quiet args 0 t = true ∧
      ∃ raw, Γ[i]? = some raw ∧ Term.lift 0 (i+1) raw = fill args 0 t := by
  unfold direct at ok
  split at ok
  · rename_i remaining raw bound
    split at ok
    · rename_i enabled
      cases ok
      obtain ⟨pureBody, hit⟩ := Bool.and_eq_true _ _ |>.mp enabled
      exact ⟨rfl, pureBody, raw, bound, Images.machine.attempt_sound cache safe hit⟩
    · contradiction
  · contradiction

include safe in
/-- The arithmetic threshold on the number of stored fields belongs to
a particular implementation. The semantic rule has no such threshold. -/
theorem direct_iff (Γ : List (Tree N)) (i : Nat) (args : List (Tree N))
    (t : Tree N) (n : Nat) :
    (∃ limit, direct cache limit Γ i args t (n+1) = some n) ↔
      quiet args 0 t = true ∧
        ∃ raw, Γ[i]? = some raw ∧ Term.lift 0 (i+1) raw = fill args 0 t := by
  constructor
  · rintro ⟨_, ok⟩
    exact (admitted cache safe ok).2
  · rintro ⟨clean, raw, bound, equal⟩
    obtain ⟨limit, success⟩ :=
      (Images.machine.some_budget_iff cache safe (weakened i raw) (domain args t)).mpr equal
    exact ⟨limit, by simp [direct, bound, clean, success]⟩

include safe in
theorem units_exact (call : Apply N Nat) (same : Tree N → Tree N → Bool)
    (reflexive : ∀ t, same t t = true) {limit n k : Nat}
    {Γ : List (Tree N)} {i : Nat} {args : List (Tree N)} {t : Tree N}
    (ok : direct cache limit Γ i args t n = some k) :
    ordinary call same Γ i (fill args 0 t) n = some (true, k) ∧ n = k + 1 := by
  obtain ⟨cost, enabled, raw, bound, eq⟩ := admitted cache safe ok
  have known : hasCall raw = false := by
    rw [← lift_calls 0 (i+1), eq]
    exact (quiet_iff _ _ _).mp enabled
  rw [cost, ordinary_quiet call same bound known enabled, eq, reflexive]
  exact ⟨rfl, rfl⟩

end Mettapedia.Machines.SortSpelling.Index
