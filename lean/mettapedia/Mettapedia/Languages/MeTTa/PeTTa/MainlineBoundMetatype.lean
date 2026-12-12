module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenTypeGuard

/-!
# Mode-sensitive PeTTa metatype requests

The requested term meets each clause's head before the clause's test and
cut. In particular a registered symbol infers `Grounded` in a fresh query,
but can pass a bound `Symbol` test by reaching a different clause.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype

open Mettapedia.Logic.LP
open IntrinsicTypeFacts (signature TypeTerm named)
open JointSchemeContracts (Equations)
open MainlineOpenTypeGuard (Bindings Query)

inductive Clause where
  | unbound
  | number
  | string
  | boolean (literal : Bool)
  | registered
  | expression
  | symbol
  deriving DecidableEq

def order : List Clause :=
  [.unbound, .number, .string, .boolean true, .boolean false, .registered, .expression, .symbol]

def Clause.kind : Clause → TypeTerm
  | .unbound => named "Variable"
  | .expression => named "Expression"
  | .symbol => named "Symbol"
  | _ => named "Grounded"

def Clause.head (clause : Clause) (value expected : TypeTerm) : Equations signature :=
  match clause with
  | .boolean literal => [(value, .const (.boolean literal)), (expected, clause.kind)]
  | _ => [(expected, clause.kind)]

def Clause.test (registered : String → Bool) : Clause → TypeTerm → Bool
  | .unbound, .var _ => true
  | .number, .const (.number _) => true
  | .string, .const (.string _) => true
  | .boolean _, _ => true
  | .registered, .const (.symbol name) => registered name
  | .expression, .app _ _ => true
  | .symbol, .const (.symbol _) | .symbol, .const (.boolean _) => true
  | _, _ => false

def attempt (registered : String → Bool) (value expected : TypeTerm) (clause : Clause) : Option Bindings := do
  let matched ← unifyTotalStructural (clause.head value expected)
  if clause.test registered (matched.applyTerm value) then some matched else none

/-- Success requires a most general head match, followed by the actual
test in that reached frame. An arbitrary specialized head instance is not
enough to make a failed test pass. -/
theorem attempt_sound {registered : String → Bool} {value expected : TypeTerm} {clause : Clause}
    {bindings : Bindings} (accepted : attempt registered value expected clause = some bindings) :
    Unifies bindings (clause.head value expected) ∧ clause.test registered (bindings.applyTerm value) = true ∧
      ∀ later, Unifies later (clause.head value expected) → bindings.moreGeneral later := by
  simp only [attempt, unifyTotalStructural_eq_unifyTotal (σ := signature)] at accepted
  cases solved : unifyTotal (clause.head value expected) with
  | none => simp [solved] at accepted
  | some matched =>
    by_cases passed : clause.test registered (matched.applyTerm value) = true
    · simp only [solved, bind, Option.bind, ite_eq_left passed, Option.some.injEq] at accepted
      subst bindings
      exact ⟨unifyTotal_sound _ _ solved, passed, unifyTotal_mgu _ _ solved⟩
    · simp [solved, passed] at accepted

def select (registered : String → Bool) (value expected : TypeTerm) : List Clause → Option (Clause × Bindings)
  | [] => none
  | clause :: rest =>
    match attempt registered value expected clause with
    | none => select registered value expected rest
    | some bindings => some (clause, bindings)

theorem first_clause {registered : String → Bool} {value expected : TypeTerm} {clauses : List Clause}
    {clause : Clause} {bindings : Bindings} (accepted : select registered value expected clauses = some (clause, bindings)) :
    ∃ before after, clauses = before ++ clause :: after ∧
      (∀ skipped ∈ before, attempt registered value expected skipped = none) ∧
      attempt registered value expected clause = some bindings := by
  induction clauses with
  | nil => simp [select] at accepted
  | cons first rest ih =>
    cases firstReply : attempt registered value expected first with
    | some theta =>
      have same : (first, theta) = (clause, bindings) := by simpa [select, firstReply] using accepted
      cases same
      exact ⟨[], rest, rfl, fun _ absent => (List.not_mem_nil absent).elim, firstReply⟩
    | none =>
      obtain ⟨before, after, restEq, absent, good⟩ := ih (by simpa only [select, firstReply] using accepted)
      refine ⟨first :: before, after, congrArg (List.cons first) restEq, ?_, good⟩
      intro skipped present
      rcases List.mem_cons.mp present with rfl | earlier
      · exact firstReply
      · exact absent skipped earlier

def query {World Fault : Type} (registered : World → String → Bool) : Query World Fault :=
  fun world _ value expected =>
    match select (registered world) value expected order with
    | none => .done
    | some (_, bindings) => .answer bindings .done

end Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
