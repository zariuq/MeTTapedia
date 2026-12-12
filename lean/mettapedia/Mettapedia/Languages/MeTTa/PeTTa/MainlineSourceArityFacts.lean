module

public import Mettapedia.Logic.Prolog.SourceRuntime

/-!
# The fact-backed PeTTa arity registry

The translator's registered arities include the final result position.
Read just the visible facts which can answer the queried head. A rule
or an open declaration at that head is outside this fact view, not a
negative arity lookup. A different grounded head cannot affect the read.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceArityFacts

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.SourceSignature (atom integer predicate)

inductive Issue where
  | notAnArityFact (occurrence : Nat)
  deriving DecidableEq

def acceptedCount (value : SourceSignature.Term) (body : SourceSignature.Goal) (neck : ClauseNeck) : Option Nat :=
  match value, body, neck with
  | .const (.integer count), .succeed, .ordinary =>
    if 0 < count then some (count.toNat - 1) else none
  | _, _, _ => none

def inspect (name : String) (occurrence : Nat) (clause : SourceSignature.Clause) : Except Issue (Option Nat) :=
  if clause.head.symbol.name = "arity" then
    match List.ofFn clause.head.args with
    | [.var _, _] => .error (.notAnArityFact occurrence)
    | [.const (.atom head), count] =>
      if head = name then
        match acceptedCount count clause.body clause.neck with
        | some value => .ok (some value)
        | none => .error (.notAnArityFact occurrence)
      else .ok none
    | _ => .ok none
  else .ok none

def collect (name : String) : List (Nat × SourceSignature.Clause) → Except Issue (List Nat)
  | [] => .ok []
  | (occurrence, clause) :: later => do
    let arity ← inspect name occurrence clause
    let rest ← collect name later
    pure (arity.elim rest (· :: rest))

theorem accepted_fact_keeps_its_input_arity (name : String) (occurrence count : Nat) :
    inspect name occurrence ⟨predicate "arity" [atom name, integer (Int.ofNat (count + 1))], .succeed, .ordinary, none⟩ =
      .ok (some count) := by
  simp [inspect, SourceSignature.predicate, atom, integer, acceptedCount]

private theorem accepted_count_shape (amount : SourceSignature.Term) (body : SourceSignature.Goal) (neck : ClauseNeck)
    (count : Nat) (parsed : acceptedCount amount body neck = some count) :
    amount = integer (Int.ofNat (count + 1)) ∧ body = .succeed ∧ neck = .ordinary := by
  unfold acceptedCount at parsed
  split at parsed
  · rename_i source
    split at parsed
    · rename_i positive
      have exactCount : source = Int.ofNat (count + 1) := by
        have inputs := Option.some.inj parsed
        have integerView : Int.ofNat source.toNat = source := Int.toNat_of_nonneg (Int.le_of_lt positive)
        have nonzero : 1 ≤ source.toNat := by
          have h : Int.ofNat 0 < Int.ofNat source.toNat := by rw [integerView]; exact positive
          exact Int.ofNat_lt.mp h
        have countView := congrArg (· + 1) inputs
        rw [Nat.sub_add_cancel nonzero] at countView
        exact integerView.symm.trans (congrArg Int.ofNat countView)
      exact ⟨congrArg integer exactCount, rfl, rfl⟩
    · cases parsed
  · cases parsed

theorem inspected_arity_is_an_exact_source_fact (name : String) (occurrence : Nat) (clause : SourceSignature.Clause)
    (count : Nat) (parsed : inspect name occurrence clause = .ok (some count)) :
    clause.head.symbol.name = "arity" ∧ List.ofFn clause.head.args = [atom name, integer (Int.ofNat (count + 1))] ∧
      clause.body = .succeed ∧ clause.neck = .ordinary := by
  unfold inspect at parsed
  split at parsed
  · rename_i matchingPredicate
    split at parsed
    · cases parsed
    · rename_i head amount fields
      split at parsed
      · rename_i sameHead
        split at parsed
        · rename_i found read
          cases parsed
          obtain ⟨amountShape, bodyShape, neckShape⟩ := accepted_count_shape amount clause.body clause.neck count read
          exact ⟨matchingPredicate, by simpa only [sameHead, amountShape, atom] using fields, bodyShape, neckShape⟩
        · cases parsed
      · cases parsed
    · cases parsed
  · cases parsed

theorem completed_read_has_exact_fact_members (name : String) (entries : List (Nat × SourceSignature.Clause))
    {out : List Nat} (collected : collect name entries = .ok out) (count : Nat) :
    count ∈ out ↔ ∃ entry ∈ entries, inspect name entry.1 entry.2 = .ok (some count) := by
  induction entries generalizing out with
  | nil =>
    simp only [collect, Except.ok.injEq] at collected
    subst out
    simp
  | cons entry later ih =>
    obtain ⟨occurrence, clause⟩ := entry
    cases first : inspect name occurrence clause with
    | error _ => simp [collect, first, Bind.bind, Except.bind] at collected
    | ok found =>
      cases tail : collect name later with
      | error _ => simp [collect, first, tail, Bind.bind, Except.bind] at collected
      | ok rest =>
        simp only [collect, first, tail, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at collected
        subst out
        cases found with
        | none => simp [first, ih tail]
        | some value => simp [first, ih tail, eq_comm]

def read (world : RuntimeControl.World Sigma) (name : String) : Except Issue (List Nat) :=
  collect name world.database.visibleClauses

theorem read_uses_the_visible_occurrences (world : RuntimeControl.World Sigma) (name : String)
    {out : List Nat} (collected : read world name = .ok out) (count : Nat) :
    count ∈ out ↔ ∃ entry ∈ world.database.visibleClauses, inspect name entry.1 entry.2 = .ok (some count) :=
  completed_read_has_exact_fact_members name _ collected count

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceArityFacts
