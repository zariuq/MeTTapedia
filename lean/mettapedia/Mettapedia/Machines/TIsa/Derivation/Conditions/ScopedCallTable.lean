module

public import Mettapedia.Logic.LP.VariantMatching
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows

/-!
# Scoped variant keys for computed conditions

Apply captured ground bindings first. Then reuse the existing simultaneous variant witness
on the whole open argument and result batch. Scope, the function, and ground terms are
rigid, including name constants. Freshening a cached *open answer* is a separate operation;
the finite answer table's ground rows need no such freshening.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedCallTable

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open FirstOrderTerms (Bindings lookup)

variable {σ : LPSignature} {Scope F : Type}

structure Request (σ : LPSignature) (Scope F : Type) where
  scope : Scope
  function : F
  batch : List (Term σ)

/-- Captures substitute ground values, leaving unbound variables available for renaming. -/
def bindKnown [DecidableEq σ.vars] (bindings : Bindings σ) : Subst σ := fun name =>
  match lookup bindings name with
  | some ground => ground.toTerm
  | none => .var name

def Request.ofCondition [DecidableEq σ.vars] (scope : Scope) (c : Condition F (Term σ))
    (bindings : Bindings σ) : Request σ Scope F :=
  ⟨scope, c.name, (c.arguments ++ [c.value]).map (bindKnown bindings).applyTerm⟩

section Executable

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq Scope] [DecidableEq F]

def match? (first second : Request σ Scope F) : Option (List (σ.vars × σ.vars)) :=
  if first.scope = second.scope ∧ first.function = second.function then
    VariantMatching.solve first.batch second.batch
  else none

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq Scope] [DecidableEq F] in
def Same (first second : Request σ Scope F) : Prop :=
  first.scope = second.scope ∧ first.function = second.function ∧
    VariantMatching.VariantBatch first.batch second.batch

theorem match_iff (first second : Request σ Scope F) :
    (∃ vars, match? first second = some vars) ↔ Same first second := by
  by_cases rigid : first.scope = second.scope ∧ first.function = second.function
  · simp only [match?, rigid, if_true, Same, true_and]
    constructor
    · rintro ⟨pairs, accepted⟩
      exact ⟨VariantMatching.lookup pairs, (VariantMatching.solve_sound _ _ _ accepted).2⟩
    · exact VariantMatching.solve_complete _ _
  · constructor
    · simp [match?, rigid]
    · intro same
      exact False.elim (rigid ⟨same.1, same.2.1⟩)

structure Entry (σ : LPSignature) (Scope F : Type) (n : Nat) where
  call : Request σ Scope F
  answers : List (Fin n)

/-- The indices delivered to the existing count table come from a compatible scoped call. A
miss is not an empty table answer. Entry order is separate from answer occurrence order. -/
def select {n : Nat} (entries : List (Entry σ Scope F n)) (query : Request σ Scope F) : Option (List (Fin n)) :=
  entries.findSome? fun e => (match? e.call query).map (fun _ => e.answers)

theorem selected_from_variant {n : Nat} (entries : List (Entry σ Scope F n)) (query : Request σ Scope F)
    {keys : List (Fin n)} (found : select entries query = some keys) :
    ∃ entry ∈ entries, Same entry.call query ∧ entry.answers = keys := by
  induction entries with
  | nil => cases found
  | cons e rest ih =>
    cases accepted : match? e.call query with
    | none =>
      have later : select rest query = some keys := by simpa [select, accepted] using found
      obtain ⟨entry, member, same, values⟩ := ih later
      exact ⟨entry, List.mem_cons_of_mem _ member, same, values⟩
    | some vars =>
      have values : e.answers = keys := by simpa [select, accepted] using found
      exact ⟨e, List.mem_cons_self .., (match_iff _ _).mp ⟨vars, accepted⟩, values⟩

end Executable

namespace Examples

open RuleSyntax.Presentation.Schematic (rowSig)
open NamesOnTheStep (Expr)
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

def call (arg tail answer : Nat) : Condition Nat RTm := ⟨.var answer, 17, [.var arg, .var tail]⟩

def base : Request rowSig Nat Nat := Request.ofCondition 5 (call 0 1 2) [(0, Rows.toGround (.sym 11))]

def otherNames : Request rowSig Nat Nat := Request.ofCondition 5 (call 6 7 8) [(6, Rows.toGround (.sym 11))]

def otherCapture : Request rowSig Nat Nat := Request.ofCondition 5 (call 6 7 8) [(6, Rows.toGround (.sym 12))]

theorem shares_the_same_ground_capture : (match? base otherNames).isSome = true := by decide +kernel

theorem different_captured_value_refused : match? base otherCapture = none := by decide +kernel

theorem different_snapshot_refused : match? base { otherNames with scope := 6 } = none := by decide +kernel

theorem repeated_variable_not_two_independent_variables :
    match? (Request.ofCondition 5 (call 0 0 2) []) (Request.ofCondition 5 (call 6 7 8) []) = none := by
  decide +kernel

end Examples

end Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedCallTable
