import Mettapedia.GSLT.Compilation.FiniteInference.Quantum
import Mettapedia.GSLT.Compilation.FiniteInference.Revision
import Mathlib.Data.Fin.VecNotation

open Mettapedia.GSLT.Compilation.FiniteInference
open Mettapedia.Algebra.RationalComplexAmplitude (fromPair)
open Mettapedia.ProbabilityTheory.StochasticInference

private def operationName : Operation → String
  | .add => "Add"
  | .sub => "Sub"
  | .mul => "Mul"
  | .div => "Div"
  | .min => "Min"
  | .max => "Max"

private def instructionTerm : Instruction ℚ → String
  | .push q => s!"(InferenceLiteral {q.num} {q.den})"
  | .apply operation => s!"(InferenceApply {operationName operation})"

private def consTerms (terms : List String) : String :=
  terms.foldr (fun term rest => s!"(InferenceCons {term} {rest})") "InferenceNil"

private def programTerm (program : List (Instruction ℚ)) : String :=
  consTerms (program.map instructionTerm)

private def rationalResult (q : ℚ) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}r{q.den}"

private def scalarCase (name : String) (expression : Scalar ℚ) : String × String × String :=
  (name, s!"(gslt:inference:run {programTerm (Instruction.compile expression)})",
    match expression.value with
    | some q => s!"(InferenceValue {rationalResult q})"
    | none => "InferenceUndefined")

private def rotation : Fin 2 → Fin 2 → Mettapedia.Algebra.RationalComplexAmplitude.Amplitude :=
  ![![fromPair (3/5, 0), fromPair (-4/5, 0)], ![fromPair (4/5, 0), fromPair (3/5, 0)]]

private def railSwap : Fin 2 → Fin 2 → Mettapedia.Algebra.RationalComplexAmplitude.Amplitude :=
  ![![0, 1], ![1, 0]]

private def firstRail : Fin 2 → Fin 2 → Mettapedia.Algebra.RationalComplexAmplitude.Amplitude :=
  ![![1, 0], ![0, 0]]

private def symmetricState : Fin 2 → Fin 2 → Mettapedia.Algebra.RationalComplexAmplitude.Amplitude :=
  fun _ _ => fromPair (1/2, 0)

private def arithmeticCases : List (String × String × String) := [
  scalarCase "prediction" (predict ![1/2, 1/2] ![![3/4, 1/4], ![1/2, 1/2]] (0 : Fin 2)),
  scalarCase "conditioning" (posterior ![1/2, 1/4, 1/4] {0, 1} (0 : Fin 3)),
  scalarCase "impossible-evidence" (posterior ![1/2, 1/4, 1/4] ∅ (0 : Fin 3)),
  scalarCase "credal-lower" (extremum .min ![.literal (1/3), .literal (2/3), .literal (1/2)]),
  scalarCase "credal-upper" (extremum .max ![.literal (1/3), .literal (2/3), .literal (1/2)]),
  scalarCase "partial-conflict"
    (combineMass (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ![{0}] ![1/2, 1/2] ![1] {0}),
  scalarCase "total-conflict"
    (combineMass (![{0}] : Fin 1 → Finset (Fin 2)) ![{1}] ![1] ![1] {0}),
  scalarCase "rail-swap" (ComplexExpression.measure (linearStep railSwap
    ![fromPair (3/5, 0), fromPair (4/5, 0)] 0)),
  scalarCase "rotation-positive-phase" (ComplexExpression.measure (linearStep rotation
    ![fromPair (3/5, 0), fromPair (4/5, 0)] 0)),
  scalarCase "rotation-negative-phase" (ComplexExpression.measure (linearStep rotation
    ![fromPair (3/5, 0), fromPair (-4/5, 0)] 0)),
  scalarCase "rotation-dark-rail" (ComplexExpression.measure (linearStep rotation
    ![fromPair (3/5, 0), fromPair (-4/5, 0)] 1)),
  scalarCase "projective-event-mass" (projectionMass firstRail symmetricState),
  scalarCase "projective-post-state" (conditionalProjection firstRail symmetricState 0 0).real]

private def entryTerm (entry : EvidenceEntry String Revision.Counts) : String :=
  s!"(Evidence {entry.id} (Counts {entry.payload.1} {entry.payload.2}) {entry.active})"

private def ledgerTerm (entries : Revision.Entries String) : String :=
  consTerms (entries.map entryTerm)

private def requestTerm : Revision.Request String → String
  | .observe id payload => s!"(Observe {id} (Counts {payload.1} {payload.2}))"
  | .setActive id on => s!"(SetActive {id} {if on then "True" else "False"})"

private def resultTerm : Revision.Result String → String
  | .recorded entries => s!"(InferenceRecorded {ledgerTerm entries})"
  | .replay entries => s!"(InferenceReplay {ledgerTerm entries})"
  | .changed entries => s!"(InferenceChanged {ledgerTerm entries})"
  | .conflict id => s!"(InferenceConflict {id})"
  | .unknown id => s!"(InferenceUnknown {id})"

private def revisionCase (name : String) (entries : Revision.Entries String)
    (request : Revision.Request String) : String × String × String :=
  (name, s!"(gslt:inference:revise {ledgerTerm entries} {requestTerm request})",
    resultTerm (Revision.execute entries request))

private def revisionCases : List (String × String × String) :=
  let stored : Revision.Entries String := [⟨"alpha", (1, 0), true⟩, ⟨"beta", (2, 1), true⟩]
  let inactive : Revision.Entries String := [⟨"alpha", (1, 0), false⟩, ⟨"beta", (2, 1), true⟩]
  let counted := Revision.count inactive
  [revisionCase "evidence-record" stored (.observe "gamma" (1, 2)),
   revisionCase "evidence-replay" stored (.observe "alpha" (1, 0)),
   revisionCase "evidence-conflict" stored (.observe "alpha" (0, 1)),
   revisionCase "evidence-withdraw" stored (.setActive "alpha" false),
   revisionCase "withdrawn-replay" inactive (.observe "alpha" (1, 0)),
   revisionCase "unknown-source" stored (.setActive "gamma" false),
   ("count-after-withdrawal",
     s!"(case (gslt:inference:revise {ledgerTerm stored} (SetActive alpha False))
       (((InferenceChanged $next) (gslt:inference:counts $next))))",
     s!"(Counts {counted.1} {counted.2})")]

def main : IO Unit := do
  IO.println "!(import! &self \"lib/gslt_finite_inference.metta\")"
  let malformed : String × String × String :=
    ("stack-underflow", "(gslt:inference:run (InferenceCons (InferenceApply Add) InferenceNil))",
      "InferenceMalformed")
  for (name, expression, expected) in arithmeticCases ++ revisionCases ++ [malformed] do
    IO.println s!"; expected (InferenceCheck {name} {expected})"
    IO.println s!"!(InferenceCheck {name} {expression})"
