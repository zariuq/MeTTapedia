module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
import all Init.Data.Repr

/-!
# Proofs of the inferences about programs that run

The inferences of `LeanComputation.module` about programs that run and about their values, those about the disproof of
a false statement, of which nothing is claimed, and the last ones, which put the parts of the kernel together.

Each entry has the name of an inference and its proof, as `CodedDerivations.ProofTexts` says it. The proofs are the
output of a search. Nothing depends on how they were found: the kernel of Lean checks every step
(`runProofs_right`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

/-- The proofs of the inferences about programs that run, each with the place of its inference. -/
noncomputable def runProofs : List (Nat × Reasoning.Proof) := read_proofs% ["
RunsArguments: (DefRuns (App 4= (10 1 2 3 4) 5= (11 1 2 3 4 x0) (App 4= (9 1 2 3) 5= (pi (10 1 2 3 x0) (11 1 2 3 x1
 x0)) (App 4= (8 1 2) 5= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) (App 4= (7 1) 5= (pi (8 1 x0) (pi (9 1
 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) (App 4= 6 5= (pi (7 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2
 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 3 (#4 (ExpectsArgument (ExpectsArgument (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument #2)))))))) (first (proper 1 6) (FactSuitableHere 1= (pi (7 x0) (pi (8 x1 x0)
 (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) 3= (Argument 2 (Argument 3 (Argument 4 (Argument 5
 13)))) (first #0 (cases 3 (#6 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument
 #1))))) (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument
 #2))))))))) (cases 3 #4))) (first (proper 2 (7 1)) (FactSuitableHere 1= (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1
 x0) (11 1 x3 x2 x1 x0)))) 3= (Argument 3 (Argument 4 (Argument 5 13))) (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1
 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 3 (#6 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))) (cases 3 #4))) (first (proper 3 (8 1 2))
 (FactSuitableHere 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) 3= (Argument 4 (Argument 5 13))
 (FactSuitableRest 0= (7 1) 1= (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0))))
 (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0)))))
 (first #0 (cases 3 (#6 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1)))))
 (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))))
 (cases 3 #4))) (first (proper 4 (9 1 2 3)) (FactSuitableHere 1= (pi (10 1 2 3 x0) (11 1 2 3 x1 x0)) 3= (Argument 5
 13) (FactSuitableRest 0= (8 1 2) 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) (FactSuitableRest 0= (7 1)
 1= (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8
 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 3 (#6 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))))) (cases 3 #4))) (first (proper 5 (10 1 2 3
 4)) (FactSuitableHere 1= (11 1 2 3 4 x0) 3= 13 (FactSuitableRest 0= (9 1 2 3) 1= (pi (10 1 2 3 x0) (11 1 2 3 x1 x0))
 (FactSuitableRest 0= (8 1 2) 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) (FactSuitableRest 0= (7 1) 1=
 (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1
 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 3 (#6 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2))))))))))))) (cases 3 #4))) (first (does (app (app
 (app (app 0 1) 2) 3) 4) (pi (10 1 2 3 4) (11 1 2 3 4 x0)) (Take (12 1 2 3 4 x0))) (first (does (app (app (app 0 1) 2)
 3) (pi (9 1 2 3) (pi (10 1 2 3 x0) (11 1 2 3 x1 x0))) (Take (Take (12 1 2 3 x1 x0)))) (first (does (app (app 0 1) 2)
 (pi (8 1 2) (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0)))) (Take (Take (Take (12 1 2 x2 x1 x0))))) (first
 (does (app 0 1) (pi (7 1) (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0))))) (Take (Take (Take
 (Take (12 1 x3 x2 x1 x0)))))) (first (does 0 (pi 6 (pi (7 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11
 x4 x3 x2 x1 x0)))))) (Take (Take (Take (Take (Take (12 x4 x3 x2 x1 x0))))))) (first #0 (cases 3 (#5 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))) (cases 3 (#4 1= 6 (FactSuitableHere 1= (pi (7
 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) 3= (Argument 2 (Argument 3 (Argument
 4 (Argument 5 13)))) (first #0 (cases 5 (#8 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument
 (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument
 (FactCalledArgument #2))))))))) RestHere))) (cases 3 (#4 1= (7 1) (FactSuitableHere 1= (pi (8 1 x0) (pi (9 1 x1 x0)
 (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) 3= (Argument 3 (Argument 4 (Argument 5 13))) (FactSuitableRest 0= 6 1= (pi
 (7 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 5 (#8
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))) RestHere))) (cases 3 (#4
 1= (8 1 2) (FactSuitableHere 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) 3= (Argument 4 (Argument 5 13))
 (FactSuitableRest 0= (7 1) 1= (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0))))
 (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0)))))
 (first #0 (cases 5 (#8 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1)))))
 (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))))
 RestHere))) (cases 3 (#4 1= (9 1 2 3) (FactSuitableHere 1= (pi (10 1 2 3 x0) (11 1 2 3 x1 x0)) 3= (Argument 5 13)
 (FactSuitableRest 0= (8 1 2) 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) (FactSuitableRest 0= (7 1) 1=
 (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1
 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 5 (#8 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))))) RestHere))) (cases 3 (#4 1= (10 1 2 3 4)
 (FactSuitableHere 1= (11 1 2 3 4 x0) 3= 13 (FactSuitableRest 0= (9 1 2 3) 1= (pi (10 1 2 3 x0) (11 1 2 3 x1 x0))
 (FactSuitableRest 0= (8 1 2) 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) (FactSuitableRest 0= (7 1) 1=
 (pi (8 1 x0) (pi (9 1 x1 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1
 x0) (pi (9 x2 x1 x0) (pi (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 5 (#8 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2))))))))))))) RestHere))) (FactSuitableRest 0= (10 1 2
 3 4) 1= (11 1 2 3 4 x0) (FactSuitableRest 0= (9 1 2 3) 1= (pi (10 1 2 3 x0) (11 1 2 3 x1 x0)) (FactSuitableRest 0= (8
 1 2) 1= (pi (9 1 2 x0) (pi (10 1 2 x1 x0) (11 1 2 x2 x1 x0))) (FactSuitableRest 0= (7 1) 1= (pi (8 1 x0) (pi (9 1 x1
 x0) (pi (10 1 x2 x1 x0) (11 1 x3 x2 x1 x0)))) (FactSuitableRest 0= 6 1= (pi (7 x0) (pi (8 x1 x0) (pi (9 x2 x1 x0) (pi
 (10 x3 x2 x1 x0) (11 x4 x3 x2 x1 x0))))) (first #0 (cases 3 (#6 (ExpectsArgument (ExpectsArgument (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))))) (FactCalledArgument (FactCalledArgument (FactCalledArgument
 (FactCalledArgument (FactCalledArgument #2))))))))))))))
RunsThree: (DefRuns (App 4= (6 1 2) 5= (7 1 2 x0) (App 4= (5 1) 5= (pi (6 1 x0) (7 1 x1 x0)) (App 4= 4 5= (pi (5 x0)
 (pi (6 x1 x0) (7 x2 x1 x0))) (first #0 (cases 3 (#4 (ExpectsArgument (ExpectsArgument (ExpectsArgument #1)))
 (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))) (first (proper 1 4) (FactSuitableHere 1= (pi (5
 x0) (pi (6 x1 x0) (7 x2 x1 x0))) 3= (Argument 2 (Argument 3 9)) (first #0 (cases 3 (#6 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2))))))) (cases
 3 #4))) (first (proper 2 (5 1)) (FactSuitableHere 1= (pi (6 1 x0) (7 1 x1 x0)) 3= (Argument 3 9) (FactSuitableRest 0=
 4 1= (pi (5 x0) (pi (6 x1 x0) (7 x2 x1 x0))) (first #0 (cases 3 (#6 (ExpectsArgument (ExpectsArgument
 (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))) (cases 3 #4))) (first
 (proper 3 (6 1 2)) (FactSuitableHere 1= (7 1 2 x0) 3= 9 (FactSuitableRest 0= (5 1) 1= (pi (6 1 x0) (7 1 x1 x0))
 (FactSuitableRest 0= 4 1= (pi (5 x0) (pi (6 x1 x0) (7 x2 x1 x0))) (first #0 (cases 3 (#6 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))
 (cases 3 #4))) (first (does (app (app 0 1) 2) (pi (6 1 2) (7 1 2 x0)) (Take (8 1 2 x0))) (first (does (app 0 1) (pi
 (5 1) (pi (6 1 x0) (7 1 x1 x0))) (Take (Take (8 1 x1 x0)))) (first (does 0 (pi 4 (pi (5 x0) (pi (6 x1 x0) (7 x2 x1
 x0)))) (Take (Take (Take (8 x2 x1 x0))))) (first #0 (cases 3 (#5 (ExpectsArgument (ExpectsArgument (ExpectsArgument
 #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))) (cases 3 (#4 1= 4 (FactSuitableHere 1= (pi
 (5 x0) (pi (6 x1 x0) (7 x2 x1 x0))) 3= (Argument 2 (Argument 3 9)) (first #0 (cases 5 (#8 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))
 RestHere))) (cases 3 (#4 1= (5 1) (FactSuitableHere 1= (pi (6 1 x0) (7 1 x1 x0)) 3= (Argument 3 9) (FactSuitableRest
 0= 4 1= (pi (5 x0) (pi (6 x1 x0) (7 x2 x1 x0))) (first #0 (cases 5 (#8 (ExpectsArgument (ExpectsArgument
 (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))) RestHere))) (cases 3
 (#4 1= (6 1 2) (FactSuitableHere 1= (7 1 2 x0) 3= 9 (FactSuitableRest 0= (5 1) 1= (pi (6 1 x0) (7 1 x1 x0))
 (FactSuitableRest 0= 4 1= (pi (5 x0) (pi (6 x1 x0) (7 x2 x1 x0))) (first #0 (cases 5 (#8 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2)))))))))
 RestHere))) (FactSuitableRest 0= (6 1 2) 1= (7 1 2 x0) (FactSuitableRest 0= (5 1) 1= (pi (6 1 x0) (7 1 x1 x0))
 (FactSuitableRest 0= 4 1= (pi (5 x0) (pi (6 x1 x0) (7 x2 x1 x0))) (first #0 (cases 3 (#6 (ExpectsArgument
 (ExpectsArgument (ExpectsArgument #1))) (FactCalledArgument (FactCalledArgument (FactCalledArgument #2))))))))))
RunsSpecialization: (DefRuns
 (Trans 1= (1 2) (first #0 (cases 5 #6)) (Symm (first #0 (cases 5 #6))))
 (FactDoesFits 0= (1 2) 1= 4 (first #1 (cases 5 #7)) #2 (first #0 (cases 5 #6)))
 (FactSuitableFits 0= 4 (first #1 (cases 5 (#8 #3
   (first (admits (lam (sort 0) (1 x0)) (Argument 2 6))
     (FactAdmits DefLambda (FactCalledArgument #4)) (cases 9 #11))))) #2))
RunsArgument: (DefRuns (App 4= 2 5= (3 x0) (first #0 (cases 3 (#4 (ExpectsArgument #1) (FactCalledArgument #2))))
 (first (proper 1 2) (FactSuitableHere 1= (3 x0) 3= 5 (first #0 (cases 3 (#6 (ExpectsArgument #1) (FactCalledArgument
 #2))))) (cases 3 #4))) (first (does 0 (pi 2 (3 x0)) (Take (4 x0))) (first #0 (cases 3 (#5 (ExpectsArgument #1)
 (FactCalledArgument #2)))) (cases 3 (#4 1= 2 (FactSuitableHere 1= (3 x0) 3= 5 (first #0 (cases 5 (#8 (ExpectsArgument
 #1) (FactCalledArgument #2))))) RestHere))) (FactSuitableRest 0= 2 1= (3 x0) (first #0 (cases 3 (#6 (ExpectsArgument
 #1) (FactCalledArgument #2))))))
RunsConstant: (DefRuns (cases 2 (cases 4 (never 6) (cases 3 (cases 1 (cases 5 (first #0 (cases 7 #8))))) (first #0
 (cases 8 #9)))) (cases 2 (cases 4 (never 6) (cases 3 (cases 1 (cases 5 (first #0 (cases 7 #9))))) (first #0 (cases 8
 #10)))) (cases 2 (cases 4 (never 6) (cases 3 (cases 1 (cases 5 SuitableNone))) (first #0 (cases 8 (#11 #1
 (FactConstantAdmits #2)))))))
RunsFunction: (DefRuns (first #0 (cases 3 #4)) (first #0 (cases 3 #5)) (first #0 (cases 3 (#6 #1 (FactAdmits DefLambda
 #2)))))
RunsLiteral: (DefRuns (cases 2 (first #1 (cases 4 #5))) (cases 2 (DoesIs (WorthCalled #3) (first #1 (cases 4 #5))))
 (cases 2 SuitableNone))
ValueTranslation: (DefValue (Trans 1= (app (app 1 2) 3) (Unfold #0) (first #1 (cases 4 #5)))
 (WorthCalled (CalledBy 2= First 3= 6 FewerNone (AwaitsLiteral (Number #2)) SuitableNone)))
ValueNumber: (DefValue (cases 1 (cases 2 (cases 4 (cases 3 (never 5) (Number #0))))) (cases 1 (cases 2 (cases 4 (cases
 3 (never 5) (WorthCalled #1))))))
ValueLiteral: (DefValue (cases 1 (cases 2 (cases 4 (cases 3 (never 5) (first #0 (cases 6 #7)))))) (cases 1 (cases 2
 (cases 4 (cases 3 (never 5) (WorthCalled #1))))))
ValueLook: (DefValue (first (hit 4 7 8 9 NoArgument) (first #2 (cases 5 (#6 1= 3 (first #1 (cases 7 (#9 (first (does 0
 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 10 (#12 ExpectsNone #4))) (cases 10 #11))))) ExactlyNone
 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 7 (#9 ExpectsNone #4))) (cases 7 #10)))))
 (cases 5 (cases 10 (cases 11 (Trans 1= (5 8) (first (jumpat 0 (5 8) 1) (first (jumpcases 0 4 2 3 1 (fun (5 x0)))
 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 14 (#16 ExpectsNone #4))) (cases 14 #19))
 (cases 14 (#15 (Trans 1= 7 (first #1 (cases 16 (#17 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0
 (cases 19 (#21 ExpectsNone #4))) (cases 19 #20))))) (Symm (first (agree 24 3) (first (closing 17 3 18) (first
 (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases
 16 (#18 ExpectsNone #4))) (cases 16 #19)) (cases 16 (#17 #6))) (cases 16 #19)) (cases 16 (#17 #12 #8 #7))) (cases 16
 (#17 (Symm #13)))))) #9 (first (suited 16 16 17 18) (first (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does
 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 16 (#18 ExpectsNone #4))) (cases 16 #19)) (cases 16 (#17
 #6))) (cases 16 #17)) (cases 16 (#18 (first (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3
 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 19 (#21 ExpectsNone #4))) (cases 19 #22)) (cases 19 (#20 #6))) (cases 19
 (#21 #8 #7))) #7))) #7 #6))) (cases 14 #15)) (Symm (first (agree (6 9) 1) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0)
 NoMaker)) (first #0 (cases 14 (#16 ExpectsNone #4))) (cases 14 (#18 (Trans 1= 7 (first #1 (cases 21 (#22 (first (does
 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 24 (#26 ExpectsNone #4))) (cases 24 #25))))) (Symm (first
 (agree 24 3) (first (closing 17 3 18) (first (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3
 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 21 (#23 ExpectsNone #4))) (cases 21 #24)) (cases 21 (#22 #6))) (cases 21
 #24)) (cases 21 (#22 #12 #8 #7))) (cases 21 (#22 (Symm #13))))))))) (cases 14 (#15 (Symm (first #3 (cases 17 (#18
 (first (jumpat 0 (5 8) 1) (first (jumpcases 0 4 2 3 1 (fun (5 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0)
 NoMaker)) (first #0 (cases 20 (#22 ExpectsNone #4))) (cases 20 #25)) (cases 20 (#21 (Trans 1= 7 (first #1 (cases 22
 (#23 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 25 (#27 ExpectsNone #4))) (cases 25
 #26))))) (Symm (first (agree 24 3) (first (closing 17 3 18) (first (soundcase 16 17 18 3) (first (goodcases 4 3)
 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 22 (#24 ExpectsNone #4))) (cases 22 #25))
 (cases 22 (#23 #6))) (cases 22 #25)) (cases 22 (#23 #12 #8 #7))) (cases 22 (#23 (Symm #13)))))) #9 (first (suited 16
 16 17 18) (first (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker))
 (first #0 (cases 22 (#24 ExpectsNone #4))) (cases 22 #25)) (cases 22 (#23 #6))) (cases 22 #23)) (cases 22 (#24 (first
 (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases
 25 (#27 ExpectsNone #4))) (cases 25 #28)) (cases 25 (#26 #6))) (cases 25 (#27 #8 #7))) #7))) #7 #6))) (cases 20
 #22))))))))))))))) (first (hit 4 7 8 9 NoArgument) (first #2 (cases 5 (#6 1= 3 (first #1 (cases 7 (#9 (first (does 0
 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 10 (#12 ExpectsNone #4))) (cases 10 #11))))) ExactlyNone
 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 7 (#9 ExpectsNone #4))) (cases 7 #10)))))
 (cases 5 (cases 10 (cases 11 (first #3 (cases 14 (#16 (first (jumpat 0 (5 8) 1) (first (jumpcases 0 4 2 3 1 (fun (5
 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 17 (#19 ExpectsNone #4))) (cases 17 #22))
 (cases 17 (#18 (Trans 1= 7 (first #1 (cases 19 (#20 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0
 (cases 22 (#24 ExpectsNone #4))) (cases 22 #23))))) (Symm (first (agree 24 3) (first (closing 17 3 18) (first
 (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases
 19 (#21 ExpectsNone #4))) (cases 19 #22)) (cases 19 (#20 #6))) (cases 19 #22)) (cases 19 (#20 #12 #8 #7))) (cases 19
 (#20 (Symm #13)))))) #9 (first (suited 16 16 17 18) (first (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does
 0 1 (Look 2 3 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 19 (#21 ExpectsNone #4))) (cases 19 #22)) (cases 19 (#20
 #6))) (cases 19 #20)) (cases 19 (#21 (first (soundcase 16 17 18 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3
 4 (5 x0) (6 x0) NoMaker)) (first #0 (cases 22 (#24 ExpectsNone #4))) (cases 22 #25)) (cases 22 (#23 #6))) (cases 22
 (#24 #8 #7))) #7))) #7 #6))) (cases 17 #19))))))))))
ValueReached: (DefValue (first (does 0 1 (Is 2)) (first #0 (cases 2 (#4 ExpectsNone #1))) (cases 2 #4)) (first (does 0
 1 (Is 2)) (first #0 (cases 2 (#4 ExpectsNone #1))) (cases 2 #3)))
ValueCall: (DefValue (Trans 1= 2 (first (does 0 1 (Goto 2 3)) (first #0 (cases 3 (#5 ExpectsNone #2))) (cases 3 #6))
 (Symm (first (agree 3 1) (first (does 0 1 (Goto 2 3)) (first #0 (cases 3 (#5 ExpectsNone #2))) (cases 3 #7)) (cases 3
 (#4 (Symm (first #1 (cases 6 (#7 (first (does 0 1 (Goto 2 3)) (first #0 (cases 9 (#11 ExpectsNone #2))) (cases 9
 #10))))))))))) (first #1 (cases 3 (#5 (first (does 0 1 (Goto 2 3)) (first #0 (cases 6 (#8 ExpectsNone #2))) (cases 6
 #7))))))
ValueGoto: (DefValue (Trans 1= 2 (first (does 0 1 (Goto 2 3)) (first #0 (cases 4 (#6 ExpectsNone #3))) (cases 4 #7))
 (Symm (first (agree 3 1) (first (does 0 1 (Goto 2 3)) (first #0 (cases 4 (#6 ExpectsNone #3))) (cases 4 #8)) (cases 4
 (#5 (first #2 (cases 7 (#8 (Symm (first #1 (cases 10 (#11 (first (does 0 1 (Goto 2 3)) (first #0 (cases 13 (#15
 ExpectsNone #3))) (cases 13 #14)))))))))))))) (first #1 (cases 4 (#6 (first (does 0 1 (Goto 2 3)) (first #0 (cases 7
 (#9 ExpectsNone #3))) (cases 7 #8))))))
ValueCast: (DefValue (Trans 1= 9 (first (does 0 1 (Cast 2 3 4 5 7 8 9 10)) (first #0 (cases 9 (#11 ExpectsNone #8)))
 (cases 9 (#12 #5 #4 (first #3 (cases 13 (#14 (first #2 (cases 16 #17))))) #1))) (Symm (first #5 (cases 9 (#10 (first
 #7 (cases 12 (#13 (Symm (first #6 (cases 15 (#16 (first (does 0 1 (Cast 2 3 4 5 7 8 9 10)) (first #0 (cases 18 (#20
 ExpectsNone #8))) (cases 18 #19)))))))))))))) (first #6 (cases 9 (#11 (first (does 0 1 (Cast 2 3 4 5 7 8 9 10))
 (first #0 (cases 12 (#14 ExpectsNone #8))) (cases 12 #13))))))
ValueOver: (DefValue (first (hit 4 9 10 11 NoArgument) (first #3 (cases 8 (#9 1= 3 (first #1 (cases 10 (#12 (first
 (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 13 (#15 ExpectsNone #7))) (cases 13 #14)))))
 ExactlyNone (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 10 (#12 ExpectsNone #7))) (cases 10
 #13))))) (cases 8 (cases 13 (cases 14 (Trans 1= 13 (Trans 1= (5 10) (first (jumpat 0 (5 10) 1) (first (jumpcases 0 4
 2 3 1 (fun (5 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 17 (#19 ExpectsNone #7)))
 (cases 17 #22)) (cases 17 (#18 (Trans 1= 9 (first #2 (cases 19 (#20 (first #1 (cases 22 (#23 (first (does 0 1 (Look 2
 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 25 (#27 ExpectsNone #7))) (cases 25 #26)))))))) (Symm (first (agree 28 3)
 (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6
 x0) (7 x0))) (first #0 (cases 19 (#21 ExpectsNone #7))) (cases 19 #22)) (cases 19 (#20 #9))) (cases 19 #22)) (cases
 19 (#20 #15 #11 #10))) (cases 19 (#20 (Symm #16)))))) #12 (first (suited 20 20 21 22) (first (soundcase 20 21 22 3)
 (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 19 (#21 ExpectsNone #7)))
 (cases 19 #22)) (cases 19 (#20 #9))) (cases 19 #20)) (cases 19 (#21 (first (soundcase 20 21 22 3) (first (goodcases 4
 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 22 (#24 ExpectsNone #7))) (cases 22 #25))
 (cases 22 (#23 #9))) (cases 22 (#24 #11 #10))) #10))) #10 #9))) (cases 17 #18)) (first (agree (6 11) 1) (first (does
 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 17 (#19 ExpectsNone #7))) (cases 17 (#21 (Trans 1= 9 (first
 #2 (cases 24 (#25 (first #1 (cases 27 (#28 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 30
 (#32 ExpectsNone #7))) (cases 30 #31)))))))) (Symm (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20
 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 24 (#26
 ExpectsNone #7))) (cases 24 #27)) (cases 24 (#25 #9))) (cases 24 #27)) (cases 24 (#25 #15 #11 #10))) (cases 24 (#25
 (Symm #16))))))))) (cases 17 (#18 (first #5 (cases 20 (#21 (first #4 (cases 23 (#24 (first (jumpat 0 (5 10) 1) (first
 (jumpcases 0 4 2 3 1 (fun (5 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 26 (#28
 ExpectsNone #7))) (cases 26 #31)) (cases 26 (#27 (Trans 1= 9 (first #2 (cases 28 (#29 (first #1 (cases 31 (#32 (first
 (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 34 (#36 ExpectsNone #7))) (cases 34 #35)))))))) (Symm
 (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1
 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 28 (#30 ExpectsNone #7))) (cases 28 #31)) (cases 28 (#29 #9)))
 (cases 28 #31)) (cases 28 (#29 #15 #11 #10))) (cases 28 (#29 (Symm #16)))))) #12 #11 #10 #9))) (cases 26
 #28)))))))))))) (Symm (first (agree (6 11) 1) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 17
 (#19 ExpectsNone #7))) (cases 17 (#21 (Trans 1= 9 (first #2 (cases 24 (#25 (first #1 (cases 27 (#28 (first (does 0 1
 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 30 (#32 ExpectsNone #7))) (cases 30 #31)))))))) (Symm (first
 (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3
 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 24 (#26 ExpectsNone #7))) (cases 24 #27)) (cases 24 (#25 #9))) (cases 24
 #27)) (cases 24 (#25 #15 #11 #10))) (cases 24 (#25 (Symm #16))))))))) (cases 17 (#18 (Symm (first (renews 13 (6 11)
 14) (first #6 (cases 20 (#21 (first #4 (cases 22 (#24 (first (jumpat 0 (5 10) 1) (first (jumpcases 0 4 2 3 1 (fun (5
 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 25 (#27 ExpectsNone #7))) (cases 25 #30))
 (cases 25 (#26 (Trans 1= 9 (first #2 (cases 27 (#28 (first #1 (cases 30 (#31 (first (does 0 1 (Look 2 3 4 (5 x0) (6
 x0) (7 x0))) (first #0 (cases 33 (#35 ExpectsNone #7))) (cases 33 #34)))))))) (Symm (first (agree 28 3) (first
 (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7
 x0))) (first #0 (cases 27 (#29 ExpectsNone #7))) (cases 27 #30)) (cases 27 (#28 #9))) (cases 27 #30)) (cases 27 (#28
 #15 #11 #10))) (cases 27 (#28 (Symm #16)))))) #12 #11 #10 #9))) (cases 25 #27))))) (first #5 (cases 22 (#23 (Trans 1=
 (5 10) (Symm (first #4 (cases 25 (#26 (first (jumpat 0 (5 10) 1) (first (jumpcases 0 4 2 3 1 (fun (5 x0))) (first
 (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 28 (#30 ExpectsNone #7))) (cases 28 #33)) (cases 28
 (#29 (Trans 1= 9 (first #2 (cases 30 (#31 (first #1 (cases 33 (#34 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7
 x0))) (first #0 (cases 36 (#38 ExpectsNone #7))) (cases 36 #37)))))))) (Symm (first (agree 28 3) (first (closing 21 3
 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first
 #0 (cases 30 (#32 ExpectsNone #7))) (cases 30 #33)) (cases 30 (#31 #9))) (cases 30 #33)) (cases 30 (#31 #15 #11
 #10))) (cases 30 (#31 (Symm #16)))))) #12 #11 #10 #9))) (cases 28 #30)))))) (Symm (Symm (first #4 (cases 25 (#26
 (first (jumpat 0 (5 10) 1) (first (jumpcases 0 4 2 3 1 (fun (5 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7
 x0))) (first #0 (cases 28 (#30 ExpectsNone #7))) (cases 28 #33)) (cases 28 (#29 (Trans 1= 9 (first #2 (cases 30 (#31
 (first #1 (cases 33 (#34 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 36 (#38 ExpectsNone
 #7))) (cases 36 #37)))))))) (Symm (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first
 (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 30 (#32 ExpectsNone #7))) (cases
 30 #33)) (cases 30 (#31 #9))) (cases 30 #33)) (cases 30 (#31 #15 #11 #10))) (cases 30 (#31 (Symm #16)))))) #12 #11
 #10 #9))) (cases 28 #30))))))))))) (first (fitmakers (7 11) (7 2) (6 11)) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0)
 (7 x0))) (first #0 (cases 22 (#24 ExpectsNone #7))) (cases 22 (#28 (Trans 1= 9 (first #2 (cases 29 (#30 (first #1
 (cases 32 (#33 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 35 (#37 ExpectsNone #7))) (cases
 35 #36)))))))) (Symm (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4
 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 29 (#31 ExpectsNone #7))) (cases 29 #32))
 (cases 29 (#30 #9))) (cases 29 #32)) (cases 29 (#30 #15 #11 #10))) (cases 29 (#30 (Symm #16))))))))) (cases 22 #24))
 (first (fitmakers (7 11) (7 2) (6 11)) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 22 (#24
 ExpectsNone #7))) (cases 22 (#28 (Trans 1= 9 (first #2 (cases 29 (#30 (first #1 (cases 32 (#33 (first (does 0 1 (Look
 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 35 (#37 ExpectsNone #7))) (cases 35 #36)))))))) (Symm (first (agree 28
 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0)
 (6 x0) (7 x0))) (first #0 (cases 29 (#31 ExpectsNone #7))) (cases 29 #32)) (cases 29 (#30 #9))) (cases 29 #32))
 (cases 29 (#30 #15 #11 #10))) (cases 29 (#30 (Symm #16))))))))) (cases 22 #23))))) (cases 20 #21)))))))))))) (first
 (hit 4 9 10 11 NoArgument) (first #3 (cases 8 (#9 1= 3 (first #1 (cases 10 (#12 (first (does 0 1 (Look 2 3 4 (5 x0)
 (6 x0) (7 x0))) (first #0 (cases 13 (#15 ExpectsNone #7))) (cases 13 #14))))) ExactlyNone (first (does 0 1 (Look 2 3
 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 10 (#12 ExpectsNone #7))) (cases 10 #13))))) (cases 8 (cases 13 (cases 14
 (first (renews 13 (6 11) 14) (first #6 (cases 17 (#18 (first #4 (cases 19 (#21 (first (jumpat 0 (5 10) 1) (first
 (jumpcases 0 4 2 3 1 (fun (5 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 22 (#24
 ExpectsNone #7))) (cases 22 #27)) (cases 22 (#23 (Trans 1= 9 (first #2 (cases 24 (#25 (first #1 (cases 27 (#28 (first
 (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 30 (#32 ExpectsNone #7))) (cases 30 #31)))))))) (Symm
 (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1
 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 24 (#26 ExpectsNone #7))) (cases 24 #27)) (cases 24 (#25 #9)))
 (cases 24 #27)) (cases 24 (#25 #15 #11 #10))) (cases 24 (#25 (Symm #16)))))) #12 #11 #10 #9))) (cases 22 #24)))))
 (first #5 (cases 19 (#20 (Trans 1= (5 10) (Symm (first #4 (cases 22 (#23 (first (jumpat 0 (5 10) 1) (first (jumpcases
 0 4 2 3 1 (fun (5 x0))) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 25 (#27 ExpectsNone
 #7))) (cases 25 #30)) (cases 25 (#26 (Trans 1= 9 (first #2 (cases 27 (#28 (first #1 (cases 30 (#31 (first (does 0 1
 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 33 (#35 ExpectsNone #7))) (cases 33 #34)))))))) (Symm (first
 (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3
 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 27 (#29 ExpectsNone #7))) (cases 27 #30)) (cases 27 (#28 #9))) (cases 27
 #30)) (cases 27 (#28 #15 #11 #10))) (cases 27 (#28 (Symm #16)))))) #12 #11 #10 #9))) (cases 25 #27)))))) (Symm (Symm
 (first #4 (cases 22 (#23 (first (jumpat 0 (5 10) 1) (first (jumpcases 0 4 2 3 1 (fun (5 x0))) (first (does 0 1 (Look
 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 25 (#27 ExpectsNone #7))) (cases 25 #30)) (cases 25 (#26 (Trans 1= 9
 (first #2 (cases 27 (#28 (first #1 (cases 30 (#31 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0
 (cases 33 (#35 ExpectsNone #7))) (cases 33 #34)))))))) (Symm (first (agree 28 3) (first (closing 21 3 22) (first
 (soundcase 20 21 22 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 27
 (#29 ExpectsNone #7))) (cases 27 #30)) (cases 27 (#28 #9))) (cases 27 #30)) (cases 27 (#28 #15 #11 #10))) (cases 27
 (#28 (Symm #16)))))) #12 #11 #10 #9))) (cases 25 #27))))))))))) (first (fitmakers (7 11) (7 2) (6 11)) (first (does 0
 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 19 (#21 ExpectsNone #7))) (cases 19 (#25 (Trans 1= 9 (first #2
 (cases 26 (#27 (first #1 (cases 29 (#30 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 32 (#34
 ExpectsNone #7))) (cases 32 #33)))))))) (Symm (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22
 3) (first (goodcases 4 3) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 26 (#28 ExpectsNone
 #7))) (cases 26 #29)) (cases 26 (#27 #9))) (cases 26 #29)) (cases 26 (#27 #15 #11 #10))) (cases 26 (#27 (Symm
 #16))))))))) (cases 19 #21)) (first (fitmakers (7 11) (7 2) (6 11)) (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7
 x0))) (first #0 (cases 19 (#21 ExpectsNone #7))) (cases 19 (#25 (Trans 1= 9 (first #2 (cases 26 (#27 (first #1 (cases
 29 (#30 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 32 (#34 ExpectsNone #7))) (cases 32
 #33)))))))) (Symm (first (agree 28 3) (first (closing 21 3 22) (first (soundcase 20 21 22 3) (first (goodcases 4 3)
 (first (does 0 1 (Look 2 3 4 (5 x0) (6 x0) (7 x0))) (first #0 (cases 26 (#28 ExpectsNone #7))) (cases 26 #29)) (cases
 26 (#27 #9))) (cases 26 #29)) (cases 26 (#27 #15 #11 #10))) (cases 26 (#27 (Symm #16))))))))) (cases 19 #20)))))
 (cases 17 #19)))))))
RenewedTwo: (first (exchanges (app (app 0 1) 2) 0 (Next (Next First)) 4 (app (app 4 1) 2)) (FactAlongEnd 2= (Argument
 1 NoArgument) (AlongNext AlongEnd) (ExactlyNext ExactlyNone)) (cases 0 (cases 2 (cases 1 (cases 3 (cases 4 (cases 5
 (cases 6 (DefRenewed (cases 10 (cases 9 (DefRenews #8 #7) (first (FactDisplaysOnce #13 #16) (cases 22 (DefRenews
 (FactResulting #1 #2 #19 (FactWorthSuits #12 #13 (FactWorthArgument (FactWorthArgument #7))) #14) (FactAlongBack #1
 (FactSuitsWorth #20 #17 (FactSuitableFits (FactWorthSuits #12 #13 (FactWorthArgument (FactWorthArgument #7)))
 #18)))))))))))))))))
RenewedHere: (first (exchanges 0 1 2 4 7) (first #0 (cases 1 #2)) (cases 1 (DefRenewed (cases 7 (cases 6 (DefRenews
 (FactResulting #2 #3 #8 (FactWorthSuits #9 #10 (FactAlongWorth #2 #4)) #11) (FactAlongBack #2 (FactAlongWorth #2
 #4))) (first (FactDisplaysOnce #10 #13) (cases 19 (DefRenews (FactResulting #2 #3 #16 (FactWorthSuits #9 #10
 (FactAlongWorth #2 #4)) #11) (FactAlongBack #2 (FactSuitsWorth #17 #14 (FactSuitableFits (FactWorthSuits #9 #10
 (FactAlongWorth #2 #4)) #15)))))))))))
RenewedNext: (DefRenewed (cases 4 (cases 3 (first #0 (cases 10 (#11 #1 #2 PairsSame #9))) (first (FactDisplaysOnce #7
 #10) (cases 16 (first #0 (cases 17 (#18 #1 #2 #15 #9))))))))
RenewedEnd: (DefRenewed (cases 2 (cases 3 (DefRenews #1 #0))))
ExchangedField: (first (exchanges 0 2 3 4 5) (first #0 (cases 1 #2)) (cases 1 (DefExchanged (FactAlongEnd #2 #3))))
ExchangedEnd: (DefExchanged (ExchangesBy AlongEnd ExactlyNone))
RaisesHere: (DefRaises (first (operates 1 2 0 Pow 3 4) (first (does 1 2 (Operate 0 Pow 3 4)) (first #0 (cases 2 (#4
 ExpectsNone #1))) (cases 2 #5)) (cases 2 (first #0 (cases 10 (#11 ExpectsNone #1))))) (first (operates 1 2 0 Pow 3 4)
 (first (does 1 2 (Operate 0 Pow 3 4)) (first #0 (cases 2 (#4 ExpectsNone #1))) (cases 2 #5)) (cases 2 (first #0
 (cases 10 (#12 ExpectsNone #1))))))
RaisesFurther: (DefRaises (first (operates 3 5 0 Pow 6 7) (first (does 3 5 (Operate 0 Pow 6 7)) (first #1 (cases 4 (#6
 (first (does 1 2 (Goto 3 4)) (first #0 (cases 7 (#9 ExpectsNone #3))) (cases 7 #8))))) (cases 4 #7)) (cases 4 (first
 #0 (cases 12 (#13 ExpectsNone #3))))) (first (operates 3 5 0 Pow 6 7) (first (does 3 5 (Operate 0 Pow 6 7)) (first #1
 (cases 4 (#6 (first (does 1 2 (Goto 3 4)) (first #0 (cases 7 (#9 ExpectsNone #3))) (cases 7 #8))))) (cases 4 #7))
 (cases 4 (FactDoesEnds 0= 3 1= 4 (FactDoesEnds 0= 3 (first #1 (cases 12 (#14 (first (does 1 2 (Goto 3 4)) (first #0
 (cases 15 (#17 ExpectsNone #3))) (cases 15 #16))))) (DefEnds (cases 12 NoArgumentHere)) #2 (Symm (first (does 1 2
 (Goto 3 4)) (first #0 (cases 12 (#14 ExpectsNone #3))) (cases 12 #14)))) (DefEnds (cases 12 NoArgumentHere))
 (DefAgree (first (agree 4 2) (first (does 1 2 (Goto 3 4)) (first #0 (cases 13 (#15 ExpectsNone #3))) (cases 13 #17))
 (cases 13 (#14 #12))) (first (agree 4 2) (first (does 1 2 (Goto 3 4)) (first #0 (cases 13 (#15 ExpectsNone #3)))
 (cases 13 #17)) (cases 13 (#15 #12)))) (first (does 1 2 (Goto 3 4)) (first #0 (cases 12 (#14 ExpectsNone #3))) (cases
 12 #15))))))
ShiftsHere: (DefShiftsLeft (first (operates 1 2 0 ShiftLeft 3 4) (first (does 1 2 (Operate 0 ShiftLeft 3 4)) (first
 #0 (cases 2 (#4 ExpectsNone #1))) (cases 2 #5)) (cases 2 (first #0 (cases 10 (#11 ExpectsNone #1))))) (first
 (operates 1 2 0 ShiftLeft 3 4) (first (does 1 2 (Operate 0 ShiftLeft 3 4)) (first #0 (cases 2 (#4 ExpectsNone #1)))
 (cases 2 #5)) (cases 2 (first #0 (cases 10 (#12 ExpectsNone #1))))))
ShiftsFurther: (DefShiftsLeft (first (operates 3 5 0 ShiftLeft 6 7) (first (does 3 5 (Operate 0 ShiftLeft 6 7))
 (first #1 (cases 4 (#6 (first (does 1 2 (Goto 3 4)) (first #0 (cases 7 (#9 ExpectsNone #3))) (cases 7 #8)))))
 (cases 4 #7)) (cases 4 (first #0 (cases 12 (#13 ExpectsNone #3))))) (first (operates 3 5 0 ShiftLeft 6 7) (first
 (does 3 5 (Operate 0 ShiftLeft 6 7)) (first #1 (cases 4 (#6 (first (does 1 2 (Goto 3 4)) (first #0 (cases 7 (#9
 ExpectsNone #3))) (cases 7 #8))))) (cases 4 #7)) (cases 4 (FactDoesEnds 0= 3 1= 4 (FactDoesEnds 0= 3 (first #1
 (cases 12 (#14 (first (does 1 2 (Goto 3 4)) (first #0 (cases 15 (#17 ExpectsNone #3))) (cases 15 #16))))) (DefEnds
 (cases 12 NoArgumentHere)) #2 (Symm (first (does 1 2 (Goto 3 4)) (first #0 (cases 12 (#14 ExpectsNone #3))) (cases
 12 #14)))) (DefEnds (cases 12 NoArgumentHere)) (DefAgree (first (agree 4 2) (first (does 1 2 (Goto 3 4)) (first #0
 (cases 13 (#15 ExpectsNone #3))) (cases 13 #17)) (cases 13 (#14 #12))) (first (agree 4 2) (first (does 1 2 (Goto 3
 4)) (first #0 (cases 13 (#15 ExpectsNone #3))) (cases 13 #17)) (cases 13 (#15 #12)))) (first (does 1 2 (Goto 3 4))
 (first #0 (cases 12 (#14 ExpectsNone #3))) (cases 12 #15))))))
BoundZero: DefBoundZero
BoundOne: DefBoundOne
BoundPower: (DefLowerBound 4= 14 5= 15 (first #0 (cases 14 (first (#16 #12) (cases 17 (first #1 (cases 21 (#22
 (FactOperate 2= 0 3= Pow 4= 7 5= 8 6= 2 7= 17 8= 16 9= 11 10= 13 12= 2 #20 #13 (Trans 1= 9 (first #3 (cases 24 (#25
 (first #2 (cases 27 (#28 #18)))))) (first #4 (cases 24 (#25 #13 (first #2 (cases 26 (#28 #18))))))) (Trans 1= 10
 (first #7 (cases 24 (#25 (first #6 (cases 27 (#28 #19)))))) (first #8 (cases 24 (#25 #13 (first #6 (cases 26 (#28
 #19))))))) (DefOutcome (Computes #13 #24 #10)) (DefAgree (#23 #24) (#22 #24)))))))))) #11)
BoundShift: (DefLowerBound 4= 14 5= 15 (first #0 (cases 13 (first (#15 #11) (cases 16 (first #1 (cases 20 (#21
 (FactOperate 2= 0 3= ShiftLeft 4= 7 5= 8 6= 2 7= 17 8= 16 9= 11 10= 12 12= 2 #19 #12 (Trans 1= 9 (first #3 (cases
 23 (#24 (first #2 (cases 26 (#27 #17)))))) (first #4 (cases 23 (#24 #12 (first #2 (cases 25 (#27 #17))))))) (Trans
 1= 10 (first #7 (cases 23 (#24 (first #6 (cases 26 (#27 #18)))))) (first #8 (cases 23 (#24 #12 (first #6 (cases 25
 (#27 #18))))))) (DefOutcome (Computes #12 #23 #9)) (DefAgree (#22 #23) (#21 #23)))))))))) #10)
ValueLowerBound: (first #5 (cases 7 (DefValue (first #0 (cases 11 (first (#13 ExpectsNone #10) (cases 15
 (FactOperate 2= 2 3= (AtMost 12 (Const 11) 13) 4= 3 5= 4 6= 8 7= 9 8= 10 9= 5 10= 18 12= 12 #18 #1 (Trans 1= 7
 (first #3 (cases 19 (#20 (first #2 (cases 22 (#23 #16)))))) (first #4 (cases 19 (#20 #1 (first #2 (cases 21 (#23
 #16))))))) (#8 #17 #1) (DefOutcome (IsAtMost 4= 19 #19 #9)) #6))))) (first (eq 0 (Const 11) 1) (first #0 (cases 11
 (first (#13 ExpectsNone #10) (cases 15 (FactOperate 2= 2 3= (AtMost 12 (Const 11) 13) 4= 3 5= 4 6= 8 7= 9 8= 10 9=
 5 10= 18 12= 12 #18 #1 (Trans 1= 7 (first #3 (cases 19 (#20 (first #2 (cases 22 (#23 #16)))))) (first #4 (cases 19
 (#20 #1 (first #2 (cases 21 (#23 #16))))))) (#8 #17 #1) (DefOutcome (IsAtMost 4= 19 #19 #9)) #6))))) (WorthCalled
 (CalledBy FewerNone (AwaitsBare (Trans (Symm #11) (Symm (Symm #11)))) (first #0 (cases 12 (#15 ExpectsNone
 #10)))))))))
ValueRemainder: (DefValue (first (does 0 1 (Operate 2 Mod 3 4)) (first #0 (cases 16 (#18 ExpectsNone #15))) (first
 (called 3 NoArgument) (first #16 (cases 17 #18)) (first (called 4 NoArgument) (first #16 (cases 18 #20)) (first
 (operates 0 1 2 Mod 3 4) (first #16 (cases 19 #22)) (cases 19 (first (does 3 7 (Operate 2 Pow 5 6)) (first
 (FactNumeralsOnce #2 #20) (cases 27 (first #1 (cases 28 (#30 #17))))) (first (called 5 NoArgument) (first
 (FactNumeralsOnce #2 #20) (cases 28 (first #27 (cases 29 #30)))) (first (called 6 NoArgument) (first
 (FactNumeralsOnce #2 #20) (cases 29 (first #27 (cases 30 #32)))) (first (operates 3 7 2 Pow 5 6) (first
 (FactNumeralsOnce #2 #20) (cases 30 (first #27 (cases 31 #34)))) (cases 30 (first (worth 13 NoArgument) (first
 (FactNumeralsOnce #2 #20) (cases 38 (first (FactNumeralsOnce #2 #31) (cases 39 (first #4 (cases 40 (#42 #18)))))))
 (first (eq 4 (lit (Number 2 15)) 18) (first (FactNumeralsOnce #2 #20) (cases 39 (first (FactNumeralsOnce #2 #31)
 (cases 40 (Trans 1= 13 (first #5 (cases 41 (#42 (first #4 (cases 44 (#45 #18)))))) (Symm (Symm (first #6 (cases 41
 (#42 #2 #38)))))))))) (first (worth 11 NoArgument) (first (FactNumeralsOnce #2 #20) (cases 40 (first
 (FactNumeralsOnce #2 #31) (cases 41 (first #10 (cases 42 (#44 #28))))))) (first (eq 5 (lit (Number 2 14)) 18) (first
 (FactNumeralsOnce #2 #20) (cases 41 (first (FactNumeralsOnce #2 #31) (cases 42 (Trans 1= 11 (first #11 (cases 43 (#44
 (first #10 (cases 46 (#47 #28)))))) (Symm (Symm (first #12 (cases 43 (#44 #2 #40)))))))))) (first (worth 12
 NoArgument) (first (FactNumeralsOnce #2 #20) (cases 42 (first (FactNumeralsOnce #2 #31) (cases 43 (first #7 (cases 44
 (#46 #29))))))) (first (eq 6 (lit (Number 2 16)) 18) (first (FactNumeralsOnce #2 #20) (cases 43 (first
 (FactNumeralsOnce #2 #31) (cases 44 (Trans 1= 12 (first #8 (cases 45 (#46 (first #7 (cases 48 (#49 #29)))))) (Symm
 (Symm (first #9 (cases 45 (#46 #2 #42)))))))))) (first (FactNumeralsOnce #2 #20) (cases 44 (first (FactNumeralsOnce
 #2 #31) (cases 45 (FactRemainder 3= 3 (first #16 (cases 46 #49)) (first #27 (cases 46 #49)) #2 #3 #41 #43 #39 #13
 #14))))))))))))))))))))) (first (does 0 1 (Operate 2 Mod 3 4)) (first #0 (cases 16 (#18 ExpectsNone #15))) (first
 (called 3 NoArgument) (first #16 (cases 17 #18)) (first (called 4 NoArgument) (first #16 (cases 18 #20)) (first
 (operates 0 1 2 Mod 3 4) (first #16 (cases 19 #22)) (cases 19 (first (does 3 7 (Operate 2 Pow 5 6)) (first
 (FactNumeralsOnce #2 #20) (cases 27 (first #1 (cases 28 (#30 #17))))) (first (called 5 NoArgument) (first
 (FactNumeralsOnce #2 #20) (cases 28 (first #27 (cases 29 #30)))) (first (called 6 NoArgument) (first
 (FactNumeralsOnce #2 #20) (cases 29 (first #27 (cases 30 #32)))) (first (operates 3 7 2 Pow 5 6) (first
 (FactNumeralsOnce #2 #20) (cases 30 (first #27 (cases 31 #34)))) (cases 30 (first (worth 13 NoArgument) (first
 (FactNumeralsOnce #2 #20) (cases 38 (first (FactNumeralsOnce #2 #31) (cases 39 (first #4 (cases 40 (#42 #18)))))))
 (first (eq 4 (lit (Number 2 15)) 18) (first (FactNumeralsOnce #2 #20) (cases 39 (first (FactNumeralsOnce #2 #31)
 (cases 40 (Trans 1= 13 (first #5 (cases 41 (#42 (first #4 (cases 44 (#45 #18)))))) (Symm (Symm (first #6 (cases 41
 (#42 #2 #38)))))))))) (first (worth 11 NoArgument) (first (FactNumeralsOnce #2 #20) (cases 40 (first
 (FactNumeralsOnce #2 #31) (cases 41 (first #10 (cases 42 (#44 #28))))))) (first (eq 5 (lit (Number 2 14)) 18) (first
 (FactNumeralsOnce #2 #20) (cases 41 (first (FactNumeralsOnce #2 #31) (cases 42 (Trans 1= 11 (first #11 (cases 43 (#44
 (first #10 (cases 46 (#47 #28)))))) (Symm (Symm (first #12 (cases 43 (#44 #2 #40)))))))))) (first (worth 12
 NoArgument) (first (FactNumeralsOnce #2 #20) (cases 42 (first (FactNumeralsOnce #2 #31) (cases 43 (first #7 (cases 44
 (#46 #29))))))) (first (eq 6 (lit (Number 2 16)) 18) (first (FactNumeralsOnce #2 #20) (cases 43 (first
 (FactNumeralsOnce #2 #31) (cases 44 (Trans 1= 12 (first #8 (cases 45 (#46 (first #7 (cases 48 (#49 #29)))))) (Symm
 (Symm (first #9 (cases 45 (#46 #2 #42)))))))))) (first (FactNumeralsOnce #2 #20) (cases 44 (first (FactNumeralsOnce
 #2 #31) (cases 45 (WorthCalled (CalledBy 2= First 3= 18 FewerNone (AwaitsLiteral (Number #2))
 SuitableNone)))))))))))))))))))))))
ValueEqual: (DefValue (FactOperate 4= 3 5= 4 (first (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0 (cases 11
 (#13 ExpectsNone #10))) (cases 11 #14)) #1 (Trans 1= 9 (first #3 (cases 11 (#12 (first #2 (cases 14 (#15 (first (does
 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #18)))))))) (Symm (Symm
 (first #4 (cases 11 (#12 #1 (first #2 (cases 13 (#15 (first (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0
 (cases 16 (#18 ExpectsNone #10))) (cases 16 #17))))))))))) (Trans 1= 10 (first #6 (cases 11 (#12 (first #5 (cases 14
 (#15 (first (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17
 #19)))))))) (Symm (Symm (first #7 (cases 11 (#12 #1 (first #5 (cases 13 (#15 (first (does 0 1 (Operate 2 (Equal 15 16
 17) 3 4)) (first #0 (cases 16 (#18 ExpectsNone #10))) (cases 16 #18))))))))))) #8 #9) (first (eq 0 (Const 14) 1)
 (FactOperate 4= 3 5= 4 (first (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0 (cases 11 (#13 ExpectsNone #10)))
 (cases 11 #14)) #1 (Trans 1= 9 (first #3 (cases 11 (#12 (first #2 (cases 14 (#15 (first (does 0 1 (Operate 2 (Equal
 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #18)))))))) (Symm (Symm (first #4 (cases 11
 (#12 #1 (first #2 (cases 13 (#15 (first (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0 (cases 16 (#18
 ExpectsNone #10))) (cases 16 #17))))))))))) (Trans 1= 10 (first #6 (cases 11 (#12 (first #5 (cases 14 (#15 (first
 (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #19)))))))) (Symm
 (Symm (first #7 (cases 11 (#12 #1 (first #5 (cases 13 (#15 (first (does 0 1 (Operate 2 (Equal 15 16 17) 3 4)) (first
 #0 (cases 16 (#18 ExpectsNone #10))) (cases 16 #18))))))))))) #8 #9) (WorthCalled (CalledBy FewerNone (AwaitsBare
 (Trans (Symm #11) (Symm (Symm #11)))) (first #0 (cases 12 (#15 ExpectsNone #10)))))))
ValueAtMost: (DefValue (FactOperate 4= 3 5= 4 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0 (cases 11
 (#13 ExpectsNone #10))) (cases 11 #14)) #1 (Trans 1= 9 (first #3 (cases 11 (#12 (first #2 (cases 14 (#15 (first (does
 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #18)))))))) (Symm (Symm
 (first #4 (cases 11 (#12 #1 (first #2 (cases 13 (#15 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0
 (cases 16 (#18 ExpectsNone #10))) (cases 16 #17))))))))))) (Trans 1= 10 (first #6 (cases 11 (#12 (first #5 (cases 14
 (#15 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17
 #19)))))))) (Symm (Symm (first #7 (cases 11 (#12 #1 (first #5 (cases 13 (#15 (first (does 0 1 (Operate 2 (AtMost 15
 16 17) 3 4)) (first #0 (cases 16 (#18 ExpectsNone #10))) (cases 16 #18))))))))))) #8 #9) (first (eq 0 (Const 14) 1)
 (FactOperate 4= 3 5= 4 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0 (cases 11 (#13 ExpectsNone
 #10))) (cases 11 #14)) #1 (Trans 1= 9 (first #3 (cases 11 (#12 (first #2 (cases 14 (#15 (first (does 0 1 (Operate 2
 (AtMost 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #18)))))))) (Symm (Symm (first #4
 (cases 11 (#12 #1 (first #2 (cases 13 (#15 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0 (cases 16
 (#18 ExpectsNone #10))) (cases 16 #17))))))))))) (Trans 1= 10 (first #6 (cases 11 (#12 (first #5 (cases 14 (#15
 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #19))))))))
 (Symm (Symm (first #7 (cases 11 (#12 #1 (first #5 (cases 13 (#15 (first (does 0 1 (Operate 2 (AtMost 15 16 17) 3 4))
 (first #0 (cases 16 (#18 ExpectsNone #10))) (cases 16 #18))))))))))) #8 #9) (WorthCalled (CalledBy FewerNone
 (AwaitsBare (Trans (Symm #11) (Symm (Symm #11)))) (first #0 (cases 12 (#15 ExpectsNone #10)))))))
ValueOperation: (DefValue (FactOperate 4= 4 5= 5 (first (does 0 1 (Operate 2 3 4 5)) (first #0 (cases 11 (#13
 ExpectsNone #10))) (cases 11 #14)) #1 (Trans 1= 10 (first #3 (cases 11 (#12 (first #2 (cases 14 (#15 (first (does 0 1
 (Operate 2 3 4 5)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #18)))))))) (Symm (Symm (first #4 (cases 11
 (#12 #1 (first #2 (cases 13 (#15 (first (does 0 1 (Operate 2 3 4 5)) (first #0 (cases 16 (#18 ExpectsNone #10)))
 (cases 16 #17))))))))))) (Trans 1= 11 (first #6 (cases 11 (#12 (first #5 (cases 14 (#15 (first (does 0 1 (Operate 2 3
 4 5)) (first #0 (cases 17 (#19 ExpectsNone #10))) (cases 17 #19)))))))) (Symm (Symm (first #7 (cases 11 (#12 #1
 (first #5 (cases 13 (#15 (first (does 0 1 (Operate 2 3 4 5)) (first #0 (cases 16 (#18 ExpectsNone #10))) (cases 16
 #18))))))))))) #8 #9) (WorthCalled (CalledBy 2= First 3= 12 FewerNone (AwaitsLiteral (Number #1)) SuitableNone)))
BranchZero: (first (succeeds 4 5 (lit (Number 0 Zero)) (lit (Number 0 (Odd Zero)))) (first #0 (cases 1 (#3 NextZero)))
 (cases 1 (cases 2 (cases 3 (cases 5 (cases 7 (cases 8 (cases 9 (DefBranch (cases 11 (cases 10 (cases 13 (cases 14
 (cases 16 (cases 15 (never 17) (FactHit 2= 2 InCaseHere #11 SuitableNone (first #0 (cases 18 #19))))))) (cases
 13))))))))))))
BranchNumber: (first (succeeds 6 7 (lit (Number 0 2)) (lit (Number 0 1))) (first #1 (cases 2 (#4 (first #0 (cases 5
 #6))))) (cases 2 (cases 3 (cases 4 (cases 6 (cases 8 (cases 9 (cases 10 (DefBranch (cases 12 (cases 11 (cases 14
 (cases 15 (cases 17 (cases 16 (never 18) (HitBy 5= 6 7= (Next First) 8= 8 11= (app 8 (lit (Number 0 2)))
 (InCaseFurther InCaseHere) (ExactlyNext #12) #3 (AlongNext AlongEnd) AlongEnd AlongEnd #4 #5))))) (cases
 14))))))))))))
BranchBare: (DefBranch (FactHit 2= 1 InCaseHere #1 (first (suited 0 0 1 2) (first (soundcase 0 1 2 6) (first #2 (cases
 3 (#4 0= 3 InCaseHere))) (cases 3 #4)) (cases 3 (#5 #0 #1))) (first (suited 0 0 1 2) (first (soundcase 0 1 2 6)
 (first #2 (cases 3 (#4 0= 3 InCaseHere))) (cases 3 #4)) (cases 3 #4))))
BranchOne: (DefBranch (FactHitNext (FactHit 2= 2 3= (Next 3) InCaseHere (ExactlyNext #1) (first (suited 0 0 2 (Next
 3)) (first (soundcase 0 2 (Next 3) 7) (first #2 (cases 3 (#4 0= 4 InCaseHere))) (cases 3 #4)) (cases 3 (#5
 (FactWorthArgument #0) (ExactlyNext #1)))) (first (suited 0 0 2 (Next 3)) (first (soundcase 0 2 (Next 3) 7) (first #2
 (cases 3 (#4 0= 4 InCaseHere))) (cases 3 #4)) (cases 3 #4)))))
BranchTwo: (DefBranch (FactHitNext (FactHitNext (FactHit 2= 3 3= (Next (Next 4)) InCaseHere (ExactlyNext (ExactlyNext
 #1)) (first (suited 0 0 3 (Next (Next 4))) (first (soundcase 0 3 (Next (Next 4)) 8) (first #2 (cases 3 (#4 0= 5
 InCaseHere))) (cases 3 #4)) (cases 3 (#5 (FactWorthArgument (FactWorthArgument #0)) (ExactlyNext (ExactlyNext #1)))))
 (first (suited 0 0 3 (Next (Next 4))) (first (soundcase 0 3 (Next (Next 4)) 8) (first #2 (cases 3 (#4 0= 5
 InCaseHere))) (cases 3 #4)) (cases 3 #4))))))
BranchSecond: (DefBranch (FactHit 2= 1 (InCaseFurther InCaseHere) #1 (first (suited 0 0 1 2) (first (soundcase 0 1 2
 10) (first #2 (cases 3 (#4 0= 3 (InCaseFurther InCaseHere)))) (cases 3 #4)) (cases 3 (#5 #0 #1))) (first (suited 0 0
 1 2) (first (soundcase 0 1 2 10) (first #2 (cases 3 (#4 0= 3 (InCaseFurther InCaseHere)))) (cases 3 #4)) (cases 3
 #4))))
BranchSecondOne: (DefBranch (FactHitNext (FactHit 2= 2 3= (Next 3) (InCaseFurther InCaseHere) (ExactlyNext #1) (first
 (suited 0 0 2 (Next 3)) (first (soundcase 0 2 (Next 3) 11) (first #2 (cases 3 (#4 0= 4 (InCaseFurther InCaseHere))))
 (cases 3 #4)) (cases 3 (#5 (FactWorthArgument #0) (ExactlyNext #1)))) (first (suited 0 0 2 (Next 3)) (first
 (soundcase 0 2 (Next 3) 11) (first #2 (cases 3 (#4 0= 4 (InCaseFurther InCaseHere)))) (cases 3 #4)) (cases 3 #4)))))
BranchSecondTwo: (DefBranch (FactHitNext (FactHitNext (FactHit 2= 3 3= (Next (Next 4)) (InCaseFurther InCaseHere)
 (ExactlyNext (ExactlyNext #1)) (first (suited 0 0 3 (Next (Next 4))) (first (soundcase 0 3 (Next (Next 4)) 12) (first
 #2 (cases 3 (#4 0= 5 (InCaseFurther InCaseHere)))) (cases 3 #4)) (cases 3 (#5 (FactWorthArgument (FactWorthArgument
 #0)) (ExactlyNext (ExactlyNext #1))))) (first (suited 0 0 3 (Next (Next 4))) (first (soundcase 0 3 (Next (Next 4))
 12) (first #2 (cases 3 (#4 0= 5 (InCaseFurther InCaseHere)))) (cases 3 #4)) (cases 3 #4))))))
BranchField: (DefBranch (first (hit 2 0 3 4 (Argument 1 6)) (first #0 (cases 4 (#5 (FactWorthArgument #1) (ExactlyNext
 #2) #3))) (cases 4 (cases 9 (cases 10 (FactHitNext #4))))))
BranchConstructor: (DefBranch (first (chosencase 0 1 2 3 4) (first #0 (cases 4 (#5 #3))) (cases 4 (FactHit #5 #2
 (first #6 (cases 7 (#9 #1 #2))) (first #6 (cases 7 #8))))))
BranchText: (DefBranch (first (noargument 10) (first #0 (cases 6 (#9 #3))) (cases 6 (cases 4 (first (hit (Case 1 2 3 4
 NoCase) 9 5 6 NoArgument) (first #2 (cases 7 (#8 (first #0 (cases 9 #11)) #4 #5))) (cases 7 (cases 12 (cases 13
 (cases 8 (HitBy 12= 0 #8 #9 #10 #11 #12 AlongEnd #14 (Trans (first (agree 25 8) (first #1 (cases 16 (#17 #14 #10
 #9))) (cases 16 (#18 (first #0 (cases 19 #20))))) (Symm (Symm #15)))) (cases 16))))))))))
SpelledLiteral: (DefSpelled (Trans 1= 3 (LiteralValue (first #0 (cases 4 #5)) #1) (Symm (first #3 (cases 4 (#5 (Symm
 (first #2 (cases 7 #8)))))))) (first #2 (cases 4 #6)) (cases 4 (cases 5 (cases 7 (never 9) (cases 6 (cases 8
 NoArgumentHere)))) (cases 5)))
SelectedHere: (DefSelected (ChosenCaseBy 5= 2 InCaseHere (first #0 (cases 2 (#3 (first (soundcase 1 2 3 6) (first #1
 (cases 4 (#5 0= 4 InCaseHere))) (cases 4 #5)))))))
ValueRestart: (DefValue (Trans 1= 2 (first #1 (cases 5 #6)) (first #3 (cases 5 (#6 (first #2 (cases 8 #9))))))
 (first #2 (cases 5 #7)))
SelectedNext: (DefSelected (first (chosencase 0 5 6 7 8) (first #0 (cases 2 (#3 0= 9 (DefGoodCases (first #1 (cases 5
 (#6 0= 15 (InCaseFurther #4)))))))) (cases 2 (ChosenCaseBy (InCaseFurther #3) #4))))
StandsSame: (DefStands #0)
Stands: (DefStands (DefSuited (first #1 (cases 6 (#7 (first #0 (cases 9 #10))))) (FactSuitableFits (FactSuitableFits
 (FactWorthSuits (ConstructsBy #2) #3 #6) DefFitsSame) #4)))
Numbers: (DefNumbers (first #1 (cases 3 (#4 (NumberZero #0)))) (first (proper (lit (Number 0 7)) 1) (FactProper
 (AwaitsAt 2= 1 (AwaitsLiteral (Number #0)) DefFitsSame) (DefProductsEnd (FactNumbers #0))) (first (suitable 5
 (Argument (lit (Number 0 7)) NoArgument)) (FactSuitableFits (SuitableNext 4= 1 RestHere #4 SuitableNone) #2) (cases 5
 (cases 6 (cases 8 (first (fits 1 (14 (lit (Number 0 7)))) (FactFitsRest 3= 1 #2 RestHere #6 (first #4 (cases 9 #10))
 (FactProperCall #4)) (SucceedsBy 4= (14 (lit (Number 0 7))) #5 (ResultingNext #6 ResultingEnd) (first (FactFitsAgree
 #9) (cases 10 (#11 (NumberNext #0 #3))))))))))))
Counting: (DefCounting #0)
DigitsLiteral: (DefDigits (cases 1 (cases 2 (cases 3 (cases 5 (cases 4 (never 6) (Number #0))))) (cases 2)))
DigitsZero: (DefDigits (first (FactNumeralsOnce #0 #1) (cases 3 (Symm (NumberZero #0)))))
DigitsNext: (DefDigits (first (literally 1 11) (FactNumeralsOnce 2= 2 3= 3 (first #0 (cases 7 #8)) #5) (cases 7 (Trans
 1= (app 3 (lit (Number 0 7))) (Trans 1= (app 3 6) (App 4= 1 5= 1 (FactSuccessor 0= 0 2= 2 (first #0 (cases 8 #9)))
 (first #2 (cases 8 (#9 (first #1 (cases 11 (#12 (FactProperCalled 1= 1 (FactSuccessorWorth 0= 0 2= 2 (first #0 (cases
 14 #15)) (FactWorthArgument #6)))))))))) (App 4= 1 5= 1 (FactSuccessor 0= 0 2= 2 (first #0 (cases 8 #9))) (first #3
 (cases 8 (#9 0= 3 1= 2 (first #0 (cases 10 #11)) (first #1 (cases 10 (#12 (FactProperCalled 1= 1 (FactSuccessorWorth
 0= 0 2= 2 (first #0 (cases 13 #14)) (FactWorthArgument #6))))))))))) (Symm (NumberNext 4= 2 (first #0 (cases 8 #9))
 (first #4 (cases 8 #9))))))))
Evaluated: (DefEvaluated (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6 (#7
 (FactAtCalled 1= First 2= 2 (first #0 (cases 9 #11)) FewerNone SuitableNone)))))))))) (first #1 (cases 3 (#5
 (FactAtCalled 1= First 2= 2 (first #0 (cases 6 #8)) FewerNone SuitableNone)))))
EligibleAsked: DefEligible
EligibleMade: DefEligible
KnownAsked: (DefKnown (cases 1 (first #0 (cases 2 #3))) (cases 1 (first #0 (cases 2 #4))))
KnownMade: (DefKnown (cases 1 (first #0 (cases 3 (#4 #2)))) (cases 1 (first #0 (cases 3 (#5 #2)))))
ArrivedAsked: DefArrived
ArrivedMade: DefArrived
DecisiveNumber: DefDecisive
DecisiveConstructor: DefDecisive
SettledFirst: DefSettled
SettledSecond: DefSettled
ByParts: (DefMet (Trans 1= 4 (Trans 1= 3 (first #4 (cases 7 (#8 (first #1 (cases 10 #11))))) (first #6 (cases 7 (#8
 (first #3 (cases 10 #11)))))) (Symm (first #5 (cases 7 (#8 (first #2 (cases 10 #11))))))))
DirectConstant: DefDirectInput
DirectLiteral: DefDirectInput
DirectSort: DefDirectInput
DirectBound: DefDirectInput
DirectApplication: DefDirectInput
DirectLambda: DefDirectInput
PropositionCall: DefPropositionCall
WayOfProposition: (WayIsMet (first #1 (cases 2 #3)))
WayOfPropositionRight: (WayIsMet (Symm (first #1 (cases 2 #3))))
WaySettled: (WayIsComputed (first #5 (cases 10 (#11 (first #3 (cases 13 (#14 #9)))))) (first #8 (cases 10 (#11 (first
 #6 (cases 13 (#14 #9)))))) (first #3 (cases 10 (#12 #9))) (first #6 (cases 10 (#12 #9))))
WayToConstructor: (WayIsMet (first #0 (cases 1 #2)))
WayFromConstructor: (WayIsMet (Symm (first #0 (cases 1 #2))))
WayMet: (WayIsMet (first #2 (cases 3 #4)))
WayComputed: (WayIsComputed (first #4 (cases 9 (#10 (first #2 (cases 12 (#13 #8)))))) (first #7 (cases 9 (#10 (first
 #5 (cases 12 (#13 #8)))))) (first #2 (cases 9 (#11 #8))) (first #5 (cases 9 (#11 #8))))
WayCompared: WayIsCompared
AlikeSame: (DefAlike #0)
AlikeZero: (DefAlike (cases 4 (cases 6 (cases 7 (cases 9 (cases 8 (never 10) (Symm (first #1 (cases 11 (#12
 (NumberZero #0))))))))) (cases 6)))
ZeroAlike: (DefAlike (cases 5 (cases 6 (cases 7 (cases 9 (cases 8 (never 10) (first #1 (cases 11 (#12 (NumberZero
 #0)))))))) (cases 6)))
AlikeNext: (DefAlike (cases 6 (cases 8 (cases 9 (cases 11 (cases 10 (never 12) (Trans 1= (app 3 (lit (Number 0 6)))
 (first #2 (cases 13 (#14 (App 4= 1 5= 1 (FactSuccessor 0= 0 2= 2 (first #1 (cases 16 #17))) (first #3 (cases 16 (#17
 (Number 3= 2 4= 3 (first #1 (cases 18 #19))) (first (proper 4 1) (FactSuccessorWorth 0= 0 2= 2 (first #1 (cases 18
 #19)) (FactWorthArgument #7)) (cases 18 #19)) (CalledBy 3= 1 #9 (AwaitsLiteral (Number 3= 2 4= 3 (first #1 (cases 18
 #19)))) SuitableNone) (FactProperCalled 1= 1 (FactSuccessorWorth 0= 0 2= 2 (first #1 (cases 18 #19))
 (FactWorthArgument #7)))))))))) (Symm (first #2 (cases 13 (#14 (NumberNext 4= 2 (first #1 (cases 16 #17)) (first #0
 (cases 16 #17)))))))))))) (cases 8)))
NextAlike: (DefAlike (cases 7 (cases 8 (cases 9 (cases 11 (cases 10 (never 12) (Trans 1= (app 3 (lit (Number 0 6)))
 (first #2 (cases 13 (#14 (NumberNext 4= 2 (first #1 (cases 16 #17)) (first #0 (cases 16 #17)))))) (Symm (first #2
 (cases 13 (#14 (App 4= 1 5= 1 (FactSuccessor 0= 0 2= 2 (first #1 (cases 16 #17))) (Symm (first #3 (cases 16 (#17
 (first (proper 4 1) (FactSuccessorWorth 0= 0 2= 2 (first #1 (cases 18 #19)) (FactWorthArgument #6)) (cases 18 #19))
 (Number 3= 2 4= 3 (first #1 (cases 18 #19))) (FactProperCalled 1= 1 (FactSuccessorWorth 0= 0 2= 2 (first #1 (cases 18
 #19)) (FactWorthArgument #6))) (CalledBy 3= 1 #9 (AwaitsLiteral (Number 3= 2 4= 3 (first #1 (cases 18 #19))))
 SuitableNone))))))))))))))) (cases 8)))
AlikeConstructors: (DefAlike (first #1 (cases 6 (#7 (first #0 (cases 9 (#10 #4 #5)))))))
AlongsideMade: (DefAlongside (first #5 (cases 8 (#9 (first #4 (cases 11 #12))))) (FactWorthSuits (ConstructsBy #0) #2
 #6) (FactWorthSuits (ConstructsBy #1) #3 #6))
AlongsideField: (DefAlongside (App 4= 4 5= (5 x0) (first #0 (cases 5 (#6 (FactWorthArgument #3) (FactWorthArgument
 #4)))) (first #2 (cases 5 (#6 (first #1 (cases 7 (#8 (first (proper 3 6) (FactSuitableHere 1= (7 x0) 3= 8 (first #0
 (cases 10 (#13 (FactWorthArgument #3))))) (cases 10 #11))))) (first (proper 2 4) (FactSuitableHere 1= (5 x0) 3= 9
 (first #0 (cases 7 (#9 (FactWorthArgument #4))))) (cases 7 #8)) (FactProperCalled 1= 6 (FactSuitableHere 1= (7 x0) 3=
 8 (first #0 (cases 7 (#10 (FactWorthArgument #3)))))) (FactProperCalled 1= 4 (FactSuitableHere 1= (5 x0) 3= 9 (first
 #0 (cases 7 (#9 (FactWorthArgument #4)))))))))) (FactSuitableRest 0= 4 1= (5 x0) (first #0 (cases 4 (#6
 (FactWorthArgument #3))))) (FactSuitableRest 0= 6 1= (7 x0) (first #0 (cases 4 (#7 (FactWorthArgument #3))))))
MatchesSame: (DefMatches #0)
MatchesComputed: (DefMatches (Trans 1= 4 (Trans 1= 3 (first #0 (cases 6 (#7 (GrantedMade #5)))) (first #1 (cases 6 (#7
 (Trans 1= 1 (Symm (first #0 (cases 8 (#10 (GrantedMade #4))))) (Symm (Symm (first #0 (cases 8 (#10 (GrantedMade
 #4))))))) (Trans 1= 0 (Symm (first #0 (cases 8 (#9 (GrantedMade #5))))) (Symm (Symm (first #0 (cases 8 (#9
 (GrantedMade #5))))))) (first #0 (cases 8 (#12 (GrantedMade #4)))) (first #0 (cases 8 (#11 (GrantedMade #5))))))))
 (Symm (first #0 (cases 6 (#8 (GrantedMade #4)))))))
MatchesMet: (DefMatches (first #0 (cases 5 #6)))
MatchesOther: (DefMatches (first #1 (cases 6 #7)))
DisplayedProduct: (DefDisplayed (Conv 0= (sort (imax 4 5)) 2= (succ (imax 4 5)) (SortEq (first #2 (cases 3 #4))) (Pi
 (first #0 (cases 3 #4)) (first (#1 (DefDeclared (Var #3))) (cases 4 #5)))))
DisplayedEnd: (DefDisplayed (first #1 (cases 2 #3)))
CountedProduct: DefCounted
CountedSort: DefCounted
DisproofAt: DefDisproof
FirstExample: DefExample
PositiveExample: DefExample
IdentityExample: DefExample
ConstantExample: DefExample
SampleExample: DefExample
SeparateNumbers: DefDisproof
PowerAgainstZero: DefSeparate
SuccessorPower: DefSuccessorPower
AdjacentNumbers: DefSeparate
Consecutive: DefConsecutive
DisproofOfEquation: DefDisproof
DisproofOfNothing: DefDisproof
PartedAt: DefParted
Parted: DefParted
PartedOther: DefParted
PartingByTest: DefParting
PartingByRecursor: DefParting
SuppliedAll: DefSupplied
SuppliedNext: DefSupplied
SupplyArgument: DefSupply
SupplyMotive: DefSupply
SupplyMethod: DefSupply
ToldOther: DefTold
ToldHere: DefTold
ToldField: DefTold
ToldBefore: DefTold
MakerHere: DefMakerHead
MakerBefore: (DefMakerApp #0)
AtWitness: (DefWitnessConflict #0)
AtDefinition: (DefDefinitionConflict #0)
AtLevels: (DefParameterConflict (#0 #1))
AtInstance: (DefIdentityConflict 1= (app 1 x0) 2= (app (app 2 3) x0) 3= 3 4= 4 5= 5 6= 6 7= 7 8= 8 9= 9 10= 10 11= 11
 (first #0 (cases 6 #7)) (first #1 (cases 6 #7)) (first #2 (cases 6 #7))
 #3 (first #4 (cases 6 #7)) #5)
UnderParameter: (DefFunctionConflict (#1 (DefDeclared (Var #2))))
ProofReceiver: (DefProofReceiver 1= 1 6= 6 7= 7 8= 8 9= 9 10= 10 #0 (first #1 (cases 5 #6)) (first #2 (cases 5 #6))
 (first #3 (cases 5 #6)) #4)
DiagonalArguments: (DefDiagonalConflict 4= 4 5= 5 6= 6 7= 7 8= 8 #0 (first #1 (cases 4 #5)) (first #2 (cases 4 #5)) #3)
AtReducedField: (first #7 (cases 8 (first (eq (Field 1 2 3 4) (Field 1 2 3 4) 0) (first #4 (cases 12 (#13 (first #3
 (cases 15 #16))))) (first (eq (Field 1 2 3 5) (Field 1 2 3 5) 0) (first #6 (cases 13 (#14 (first #5 (cases 16
 #17))))) (DefDataObservation #0 (#9 #13 #12) (#10 #13 #12) #11)))))
AtBlockedLeft: (DefDataObservation 3= 3 4= 2 #1 (first #5 (cases 7 (#8 (first #4 (cases 10 #11))))) (first #3 (cases
 7 (#8 (first #2 (cases 10 #11))))) (DefArrestedConstructor 2= 6 #6 #0))
AtBlockedRight: (DefDataObservation 3= 1 4= 3 #1 (first #3 (cases 7 (#8 (first #2 (cases 10 #11))))) (first #5
 (cases 7 (#8 (first #4 (cases 10 #11))))) (DefConstructorArrested 2= 6 #0 #6))
AtComputed: (DefDataObservation #0 (first #4 (cases 8 (#9 (first #3 (cases 11 #12))))) (first #6 (cases 8 (#9 (first #5
 (cases 11 #12))))) #7)
AtRigid: (DefDataObservation #0 (first #2 (cases 6 (#7 (first #1 (cases 9 #10))))) (first #4 (cases 6 (#7 (first #3
 (cases 9 #10))))) #5)
FamilyCases: (DefFamilyCases 1= 1 2= 2 3= (3 x0) 4= 4 5= 5 #0 #1 #2)
FamilyAtIndex: (DefIndexedCases #0)
AtDataFamily: (DefBareData (first #0 (cases 4 #5)) #1 #2 #3)
NoProjections: DefNoProjections
OneWithoutEta: DefWithout
FirstAndLater: DefFirstAndLater
LaterAndFirst: DefLaterAndFirst
UnlikeLater: (DefUnlikeLater #0)
OtherTags: (DefConstructorContrast 2= 2 3= 3 4= 4 #0 #1 #2)
InertLeft: (DefLeftContrast #0 #1)
InertRight: (DefRightContrast #0 #1)
FixedConstructor: (DefFixedConstructor 1= 1 #0)
FixedVariable: (DefFixedTerm 1= 1 (first #0 (cases 1 #2)))
ClosedOpaque: (DefHiddenHead #0)
Projected: (DefFieldObservation 3= 3 4= 4 5= 5 6= 6 7= (7 x0) #0 #1)
WaitingVariable: (DefWaitingVariable 1= 1 (first #0 (cases 1 #2)))
WaitingEliminator: (DefObservedMajor 2= 2 3= 3 4= 4 5= (5 x0) #0 #1 #2)
MoreEliminator: (DefMoreEliminator #0)
WaitingMajor: (DefWaitingMajor #0)
WaitingArgument: (DefWaitingArgument #0)
WaitingProjection: (DefWaitingProjection #0)
BlockedOn: (DefBlockedOn 1= 1 2= 2 (first #0 (cases 2 #3)) #1)
LeftProjection: (DefLeftProjection #0)
MoreProjection: (DefMoreProjection #0)
DifferentProjections: (DefProjectionConflict 2= 2 3= 3 #0 #1)
EliminationAndProjection: (DefEliminationConflict 2= 2 #0 #1)
ProjectionAndElimination: (DefOppositeConflict 2= 2 #0 #1)
LiteralHead: (DefSequenceHead 2= 2 3= 3 4= 4 5= 5 6= 6 7= (7 x0) 8= 8 9= 9 10= 10 11= (11 x0) 12= 12 13= 13 14= 14
 15= 15 16= 16 17= 17 18= 18 19= 19 #0 #1 #2 #3)
BareLiteralLeft: (DefBareLiteralLeft #0 #1)
BareLiteralRight: (DefBareLiteralRight #0 #1)
InertProjection: (DefProjectionHead #0)
LiteralMajor: (DefLiteralMajor 2= 2 3= 3 4= 4 5= 5 6= 6 7= 7 8= 8 9= 9 10= 10 11= (11 x0) 12= 12 13= 13 14= 14 15= 15
 16= 16 17= 17 18= (18 x0) #0 (first #1 (cases 5 #6)) #2 #3 #4)
LocalMajor: (DefLocalMajor 1= 1 (first #0 (cases 1 #2)))
OpaqueMajor: (DefSealedMajor 1= 1 2= 2 #0)
UnavailableK: (DefIndexConflict 8= 8 9= 9 10= 10 #0 #1 #2)
SmallerFirst: (DefSmallerFirst (first #0 (cases 1 #2)))
SmallerSecond: (DefSmallerSecond (first #0 (cases 1 #2)))
PriorArgument: (DefPriorArgument 4= 4 #0 #1 #2)
LastField: (DefArgumentContrast 3= 3 4= (4 x0) 5= 5 #0 (first #1 (cases 3 #4)) #2)
AtTypes: (DefTypeObservation #0)
TypeName: (DefTypeName #0)
TypeApplied: (DefTypeApplied #0)
DifferentNames: (DefDistinctHeads 2= 2 3= 3 4= 4 5= 5 #0 #1)
DifferentMembers: (DefDistinctHeads 2= 2 3= 2 4= 3 5= 4 #0 #1)
DifferentResults: (DefDistinctCodomains (#0 (DefDeclared (Var #1))))
LimitedSmall: DefLimitedSmall
LimitedUnbounded: DefLimitedUnbounded
LimitedK: (DefLimitedK #0)
SmallRecursor: (DefSmallRecursor 3= 3 4= 4 5= 5 6= 6 #0 #1)
NestedRecursor: (DefNestedRecursor 3= 3 4= 4 5= 5 6= 6 #0 #1)
MoreArguments: (DefMoreArguments #0)
CannotReduce: (DefUnusableEquation #0)
StopParameter: (DefThroughParameter #0)
StopFormer: (DefThroughFormer #0)
StopNested: (DefThroughNested #0)
StopHere: (DefStopHere 3= 3 4= 4 5= (5 x0) 6= 6 7= 7 8= 8 9= 9 10= 10 #0 #1 #2)
AssumedDeclared: (DefDeclared (Var #0))
AssumedValued: (DefValued (VarZeta #1))
AssumedEqual: (DefAssumed #0)
MeansSorted: (first #0 (cases 1 #2))
MeansType: (first #0 (cases 1 #2))
MeansConvertible: (first #0 (cases 1 #2))
MeansEqual: (first #0 (cases 1 #2))
MeansLevels: (first #0 (cases 1 #2))
MeansUnitlike: (first #0 (cases 3 (#4 #2 #1)))
MeansFound: (first #0 (cases 1 #2))
MeansHelper: (first #0 (cases 1 #2))
MeansComparison: (first #0 (cases 1 #2))
MeansEquality: (first #0 (cases 1 #2))
MeansElement: (first #0 (cases 1 #2))
MeansLoop: (first #0 (cases 1 #2))
MeansFollowing: (first #0 (cases 1 #2))
MeansPrevious: (first #0 (cases 1 #2))
MeansDifference: (first #0 (cases 1 #2))
MeansDifferenceToo: (first #0 (cases 1 #3))
MeansSmaller: (first #0 (cases 1 #2))
MeansDivided: (first #0 (cases 1 #2))
MeansTelescope: (first #0 (cases 1 #2))
MeansTelescoped: (first #0 (cases 1 #2))
MeansDisplayed: (first #0 (cases 1 #2))
"]

/-- Whether the entries of one portion prove the inferences that they name. -/
noncomputable def runPortion (k : Nat) : Bool := showsPortion runProofs 4 k

kernel_checks runPortions : runPortion below 56

/-- **Every entry proves the inference that it names.** -/
theorem runProofs_right : ∀ e ∈ runProofs, reasoning.shows rules limitAt e = true :=
  Reasoning.shown_of_portions 4 56 (by decide +kernel) runPortions

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
