module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordGuest
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordReadings
public import Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck

/-! # Finite tables for every beta and scope request

Within substitution or lifting the structural subject decreases, even when
the cutoff increases under a binder. Number operations descend on their
first argument. A call to a lower phase may start with a larger input.
This rank applies to the actual emitted demand clauses.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.ScopeTermination
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.ComputedConditions (Relations)
open Uniform.DemandTransformation Uniform.ScopeClauses
open Hosting.Premises.DescentCheck (descentCheck finiteTables_of_check)
open Hosting.Premises.Tabling (FiniteTables)

/-- Beta, instantiation, lifting and arithmetic are separate recursion phases.
The two list traversals share the phase of their object traversal. -/
def phase : Nat → Nat
  | 0 => 3
  | 32 | 33 => 2
  | 30 | 31 => 1
  | _ => 0

def relations := [Guest.relation,atMostRelation,addRelation,liftRelation,liftListRelation,instantiateRelation,instantiateListRelation]

/-- At the arithmetic phase the left child is the recursive counter. For
lifting and instantiation the right child is the object or argument list. -/
def path (rel : Nat) := [decide (phase rel ≠ 0)]

theorem certified (s : Bool) : descentCheck (fun _ => none) phase path relations []
    (Guest.program (SestoftAgreement.names s)) [Guest.relation] [] = true := by
  cases s <;> decide_cbv

theorem finite_tables (s : Bool) (R : Relations) (valued : ∀ name args, {v | R name args v}.Finite) (x : Expr) :
    FiniteTables R (Guest.program (SestoftAgreement.names s)) [Guest.relation] [] x :=
  finiteTables_of_check valued (by intro i h _; cases h) (certified s) x

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.ScopeTermination
