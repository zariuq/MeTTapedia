module

public import Mettapedia.Machines.MixedExecution.WorkOnStacks
public import Mettapedia.Machines.MixedExecution.WithMemories
public import Mettapedia.Machines.MixedExecution.OwnData
public import Mettapedia.Machines.MixedExecution.Controls
public import Mettapedia.Machines.MixedExecution.StartedAgain
public import Mettapedia.Machines.MixedExecution.Collections
public import Mettapedia.Machines.MixedExecution.OneVariable
public import Mettapedia.Machines.MixedExecution.KeptComputations
public import Mettapedia.Machines.MixedExecution.LetExamples
public import Mettapedia.Machines.MixedExecution.EarlierComparison
public import Mettapedia.Machines.MixedExecution.InStages
public import Mettapedia.Machines.MixedExecution.InStagesControls
public import Mettapedia.Machines.MixedExecution.ValuesInCode
public import Mettapedia.Machines.MixedExecution.ValuesInCodeControls
public import Mettapedia.Machines.MixedExecution.ListForms
public import Mettapedia.Machines.MixedExecution.ListFormsControls

/-!
# Goals that are handed over, one at a time

A fast machine runs a program with several answers and does natively what it knows. Everything else it hands
over, as **one goal**: the general evaluator answers it, the fast machine goes on with each answer, and comes
back for the next one. Nothing else of the program has to be given up. This folder is the theory of it, for
programs with alternatives, cuts, `once`, collections, effects, errors and endless runs, at any depth of calls.

## In which order to read

1. `Goals`: programs, and what is still to be done, as a tree. `StandsFor`: when one piece of work stands for
   another, with a count of steps, and that this may be used inside every program.
2. **`AnyChoice`**: if the native way of each goal, with the goals inside it handed over, stands for the
   general way, then it makes no difference which goals are handed over. `OwnData`: what the two evaluators
   have to agree on, the values that the caller sees, and nothing else. `Controls`: evaluators that do not
   agree, and why the steps are counted.
3. `TwoStacks`, `OnStacks`, **`WorkOnStacks`**: the alternatives lie on two stacks, one for each machine, with
   borders that say how high the other one was. Nobody can tell this from the general evaluator alone.
   **`WithMemories`**: nor if every place remembers what it has decided, although the run changes the program.
4. `Interchangeable`, `StartedAgain`: when work may be thrown away and begun again: if it has shown nothing and
   given no answer. `Collections`: what a collection gets. `OneVariable`: a variable that both sides hold stays
   one variable, whichever way terms cross. `KeptComputations`: when a stack may stand for computations that a
   program keeps, and when not.
5. `LetPatterns`, `DirectMatch`, `LetExamples`: calls in the pattern of a `let`. Pattern and value meet as they
   are written, and then their calls run. `EarlierComparison`: when a comparison may be made earlier.
6. `Grouping`: only the order of alternatives matters, and when the goals after some work may be exchanged for others.
   **`InStages`**: an application that is written in stages, `(((f a) b) c)`, may be done at once if the operands give
   their answers while `f` still has too few. `InStagesControls`: a program for each condition.
7. **`ValuesInCode`**: a piece of code that a program evaluates, with values for some of its variables. They may stay
   values if each of them gives itself when its place is reached. What this means can be seen by walking through
   the value once. `ValuesInCodeControls`: a small language, and a program for each condition.
8. **`ListForms`**: to run some code for each element of a list, and to collect the results or to hand an accumulator
   on, may be done by a loop or by a recursion. `ListFormsControls`: a program for each condition.

## Other parts of the theory

* What a goal costs that is handed over, and what it costs to refuse a whole program because of one goal:
  `Machines.TierDeoptimization`, `Machines.AdmissionRewriting.LocalDeclines`, `Machines.CalleeAdmission`,
  `Machines.CalleeRefusalScope`. They describe a run as a list of steps, without going back.
* How long attempts may be that are given up: `Machines.AttemptsOnCredit`.
* Transfers in the middle of a goal, between a compiled and an interpreted form of the same equations:
  `GSLT.LanguageDef.MixedTierExecution`.
* Which name an answer shows for a variable: `Machines.AnswerRecipes.TierBoundary`.
* Decisions that a machine remembers at each call, while the run changes what was read:
  `Machines.VersionedValidation.WholeRuns`.
* When the variables of a branch can be cells: `Machines.VariableCells`.
-/
