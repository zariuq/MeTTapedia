import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.SuperpositionChoices
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionBranchExamples

open Mettapedia.GSLT.Core.GivenClauseLoop Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition SearchExamples

/-- After eight seeds and their rule the probe has eight heavy old
clauses and eight lighter new ones. Either lane has work for at
least the next eight selections. -/
def choices (clock : ℕ → Fin 2) : String :=
  String.ofList ((List.range 8).map (fun i => if clock (9 + i) = 0 then 'A' else 'W'))

#eval choices (Clock.Balance.clock 2 3)
#eval choices Clock.Controls.blocked

private def showAnswers (policy : Scheduled.Policy C)
    (clauses : List C) (n : ℕ) :=
  (List.range n).map fun i =>
    match answer policy clauses i with
    | .commit => "refutation"
    | .suspended => "pending"
    | .refuted => "no-refutation"

#eval showAnswers balanced problem 4
#eval showAnswers blocked problem 4
-- The first two inputs have no refutation. Their union has one.
#eval showAnswers balanced [LiftingControls.pxx] 2
#eval showAnswers balanced [LiftingControls.pbNeB] 2
#eval showAnswers balanced input 4
-- The actual generated firing, including substitution and parent order.
#eval (candidates LiftingControls.b).map fun z => decide (tells z LiftingControls.b)

-- UnitSuperposition.p under the stated first-order predicate encoding.
open UnitExample
#eval first.map (fun z => decide (z.recipe.μ 0 = LiftingControls.a ∧ z.recipe.child = rewritten))
#eval showAnswers balanced [equation,fact,goal] 6

-- Solve F(a) = a, then ask for F(b).
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage Elaboration

private def report (order : Bool) (budget : ℕ) :=
  (SuperpositionChoices.replies order budget).map fun t =>
    if t = sym "a" then "a" else if t = sym "b" then "b" else "other"

#eval [report true 1, report false 1, report true 2, report false 2]
