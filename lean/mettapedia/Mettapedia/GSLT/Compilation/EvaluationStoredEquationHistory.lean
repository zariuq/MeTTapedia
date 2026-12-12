module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationLiveness
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrenceRetention

/-!
# Retaining the declaration of a stored equation application

Ordinary commit checks which declaration and operand designate the
reached firing. An observer retaining the original equation use asks
one more question: did that declaration survive the intervening edits?
An equal insertion can pass ordinary commit without passing this check.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication OccurrenceRetention

variable {O : Type} [DecidableEq O]

/-- This check is for declaration provenance. It does not claim that
the selected operand or a caller's continuation survived. -/
def commitRetained? (m : Machine) (snap : Snapshot O m.language)
    {origin current : Store O} (subject : O) (whole : Pattern) (r : Receipt O)
    (_issued : r ∈ issue m snap origin subject whole)
    {edits : List (Write O)} {editGrant : Write O → Bool}
    (_history : Batch editGrant origin edits current) (grant : Write O → Bool) :
    Option (Store O) :=
  if retained r.source edits then commit? m snap current subject whole r grant else none

theorem commit_retained_at_prefix (m : Machine) (snap : Snapshot O m.language)
    {origin current out : Store O} (subject : O) (whole : Pattern) (r : Receipt O)
    (issued : r ∈ issue m snap origin subject whole)
    {edits : List (Write O)} {editGrant : Write O → Bool}
    (history : Batch editGrant origin edits current) (grant : Write O → Bool)
    (success : commitRetained? m snap subject whole r issued history grant = some out) :
    commit? m snap current subject whole r grant = some out ∧
      ∀ (done rest : List (Write O)) (s : Store O), edits = done++rest →
        Batch editGrant origin done s → (s.read r.source).isSome := by
  obtain ⟨_,_,_,_,_,_,live,_⟩ := issued_liveness m snap origin subject whole issued
  have initial : (origin.read r.source).isSome := by
    simp [Receipt.source,Store.read,live,part?]
  unfold commitRetained? at success
  split at success
  · rename_i keep
    refine ⟨success,fun done rest s cut ran => ?_⟩
    rw [cut] at keep
    rw [retained_prefix ran r.source keep]
    exact initial
  · cases success

end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
