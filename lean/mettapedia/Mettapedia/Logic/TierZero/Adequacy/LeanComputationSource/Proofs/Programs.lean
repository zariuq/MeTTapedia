module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
import all Init.Data.Repr

/-!
# Proofs of the inferences about the programs of terms

The inferences of `LeanComputation.module` about the forms of terms and about the programs that are made from them.

Each entry has the name of an inference and its proof, as `CodedDerivations.ProofTexts` says it. The proofs are the
output of a search. Nothing depends on how they were found: the kernel of Lean checks every step
(`programProofs_right`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

/-- The proofs of the inferences about the programs of terms, each with the place of its inference. -/
noncomputable def programProofs : List (Nat × Reasoning.Proof) := read_proofs% ["
DataType: DefData
StandingWaits: DefStanding
StandingOther: DefStanding
SimpleConstructor: DefSimple
SimpleStructure: DefSimple
SimpleComplete: DefSimple
HoldsField: DefHolds
HoldsEnd: DefHolds
OrdinaryData: DefOrdinary
OrdinaryProof: DefOrdinary
ReturningData: DefReturning
ReturningFunction: DefReturning
GoesConstant: DefGoes
GoesArgument: DefGoes
BareVariable: (DefBare (first #0 (cases 1 #2)))
BareLiteral: (DefBare (first #0 (cases 1 #2)))
BareFunction: (DefBare (first #0 (cases 1 #2)))
BareConstructor: (DefBare (first #1 (cases 2 #3)))
BareCall: (DefBare (first #2 (cases 3 #4)))
BareLed: (DefBare (first #1 (cases 2 #3)))
LedVariable: DefLed
LedArgument: DefLed
BareConstant: (DefBare (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6
 #7)))))))))
BareLet: (DefBare (Trans 1= (2 0) (Zeta 3= (4 x0) (first #2 (cases 6 (#7 (first #1 (cases 9 #10))))) (first (#3
 (DefValued (VarZeta #6))) (cases 8 #9))) (Symm (first #5 (cases 6 (#7 (Symm (first #4 (cases 9 #10)))))))))
BareRedex: (DefBare (Trans 1= (3 1) (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5 x0) (first #0 (cases 5 #6))
 (first (agree 2 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0))
 (Next 9)) (first #0 (cases 5 #7)) (cases 5 #7)) (cases 5 #6)) (cases 5 (#6 (first #2 (cases 8 (#9 (first #1 (cases 11
 #12))))))))) (Beta 2= (5 x0) (first (suits (3 11) (5 11) 9) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9))
 (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first #0 (cases 6 #8)) (cases 6 #8)) (cases 6 (#8 (Var #5))))
 (cases 6 #7)) (first #2 (cases 5 (#6 (first #1 (cases 8 #9))))))) (Symm (first #4 (cases 5 (#6 (Symm (first #3 (cases
 8 #9)))))))))
BareRecursor: (DefBare (Trans 1= (app 0 10) (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #1 (cases 9
 #11)) (cases 9 (#10 (first #1 (cases 12 #13))))) (first #3 (cases 9 (#10 (first #2 (cases 12 #13)))))) (Symm (Trans
 1= 12 (Trans 1= 13 (first #8 (cases 9 (#10 (Symm (first #7 (cases 12 #13)))))) (first #6 (cases 9 (#10 (Symm (first
 #2 (cases 12 #14))))))) (first #5 (cases 9 (#10 (first #4 (cases 12 #13)))))))))
BareStuckOver: (DefBare (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #1 (cases 4 #6)) (cases 4 (#5 (first
 #1 (cases 7 #8))))) (first #3 (cases 4 (#5 (first #2 (cases 7 #8)))))))
BareStuck: (DefBare (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #1 (cases 2 #4)) (cases 2 (#3 (first #1
 (cases 5 #6))))) (first #1 (cases 2 #5))))
BareExposed: (DefBare (Trans 1= (app 2 1) (App 4= 5 5= (6 x0) (first (agree 4 (pi 5 (6 x0))) (first #1 (cases 5 #7))
 (cases 5 (#6 (first #2 (cases 8 (#9 (first #0 (cases 11 #12)))))))) (first #1 (cases 5 #8))) (Symm (first #4 (cases 5
 (#6 (Symm (first #3 (cases 8 #9)))))))))
BareBehind: (DefBare (App 4= 4 5= (5 x0) (first (agree 3 (pi 4 (5 x0))) (first #1 (cases 2 #4)) (cases 2 (#3 (first #1
 (cases 5 #6))))) (first #1 (cases 2 #5))))
BarePart: (DefBare (Trans 1= 10 (first #7 (cases 10 (#11 (Trans (Symm (FieldOf (Conv 0= 7 2= 14 (first #4 (cases 13
 #14)) (first #3 (cases 13 (#14 (Symm (first #0 (cases 16 #17))))))) #5)) (FieldComputation (Conv 0= 7 2= 14 (first
 #4 (cases 13 #14)) (first #3 (cases 13 (#14 (Trans 1= 3 (Symm (first #0 (cases 16 #17))) (Symm (Symm (first #0
 (cases 16 #17))))))))) #5 #6))))) (Symm (first #9 (cases 10 (#11 (Symm (first #8 (cases 13 #14)))))))))
BareFieldOver: (DefBare (FieldOf (Conv 0= 5 2= 7 (first #1 (cases 3 #4)) (first #0 (cases 3 #4))) #2))
BareField: (DefBare (first #0 (cases 1 #2)))
ExhibitsBare: (DefExhibits (first #0 (cases 2 #3)))
ExhibitsOpened: (DefExhibits (first #1 (cases 3 #4)))
SeenByK: (DefSeen (ProofIrrel (Conv 0= (sort 4) 2= (succ 4) (SortEq (first #4 (cases 8 #9))) (Trans 1= 2 (Symm (first
 #1 (cases 8 #9))) (Symm (Symm (first #1 (cases 8 #9)))))) (Conv 0= 2 2= 4 (first #1 (cases 8 #9)) (first #0 (cases 8
 #9))) (first #6 (cases 8 (#9 (first #5 (cases 11 #12)))))) (first #7 (cases 8 #9)))
SeenByProof: (DefSeen (first #0 (cases 2 #3)) (first #1 (cases 2 #3)))
SeenByHead: (DefSeen (first #1 (cases 4 #5)) (first #3 (cases 4 #5)))
SeenByEta: (DefSeen (Symm (Extensionality (Conv 0= 2 2= 4 (first #1 (cases 5 #6)) (first #0 (cases 5 #6))) #2 #3))
 (first #4 (cases 5 #6)))
FramedRecursor: DefFramed
FramedOver: DefFramed
FramedElement: DefFramed
FramedArgument: DefFramed
FramedAlong: (first (literally 1 (6 5)) (first #3 (cases 6 #7)) (cases 6 DefFramed))
WaitedHere: DefWaited
WaitedBefore: DefWaited
CarriedData: DefCarried
CarriedOther: DefCarried
KeptRecursor: DefKept
KeptOther: DefKept
RecurringConstant: DefRecurring
RecurringArgument: DefRecurring
FramedChosen: DefFramed
FramedPart: DefFramed
FramedField: DefFramed
LongerFunction: DefLonger
LongerBody: DefLonger
Telescope: (DefTelescope (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (Conv 0= (sort 4) 2= (succ 4) (SortEq (LevelSymm
 (first #2 (cases 3 #4)))) (Symm (first #1 (cases 3 #4)))))))
TelescopedProduct: (DefTelescoped (Conv 0= (sort (imax 3 4)) 2= (succ (imax 3 4)) (SortEq (first #2 (cases 3 #4))) (Pi
 (first #0 (cases 3 #4)) (first (#1 (DefDeclared (Var #3))) (cases 4 #5)))))
TelescopedSort: (DefTelescoped (SortEq (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself
 #1)) (LowerParameter (FactParameter #0) WithinZero (WithinItself #1)))))
TelescopedStuck: (DefTelescoped (first #1 (cases 2 #3)))
InnerFunction: DefInner
InnerBody: DefInner
ShapedLiteral: (DefShaped (first #0 (cases 1 #2)) (AwaitsAt 2= 2 (AwaitsLiteral (first #0 (cases 1 #2))) DefFitsSame))
ShapedSort: (DefShaped (SortEq (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1))
 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1)))) (AwaitsAt 2= (sort (succ 0)) (AwaitsSort (SortEq
 (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1)) (LowerParameter (FactParameter #0)
 WithinZero (WithinItself #1))))) DefFitsSame))
ShapedConstant: (DefShaped (Constant #1 #2) (AwaitsAt 2= 3 (AwaitsConstant #1 (Constant #1 #2)) DefFitsSame))
CallableDeclared: DefCallable
CallableLevel: DefCallable
CallableType: DefCallable
CallableConstructor: DefCallable
ShapedVariable: (DefShaped (first #0 (cases 3 #4)) (first #0 (cases 3 (#5 #2))))
ShapedFunction: (DefShaped (first #0 (cases 1 (#4 (Symm (first #0 (cases 7 #9)))))) (first #0 (cases 1 (#6
 DefLambda))))
ShapedArgument: (DefShaped (App 4= 8 5= (9 x0) (first #0 (cases 4 #5)) (first #3 (cases 4 (#5 (first #2 (cases 7 (#8
 (first #1 (cases 10 #11))))))))) (FactAtArgument 3= (pi 6 (7 x0)) 4= 6 (first #0 (cases 4 #6)) RestHere (first #3
 (cases 4 #6))))
KindSort: DefKind
KindProduct: DefKind
FinalConstant: (DefFinal NoProductConstant)
FinalApplication: (DefFinal NoProductApplication)
FinalField: (DefFinal NoProductField)
DisplaysConstant: (DefDisplaysConstant #0)
DisplaysArgument: (DefDisplaysArgument 3= 2 #0 RestHere)
ProductsNext: (DefProductsNext #0)
ProductsSort: (DefProductsEnd NoProductSort)
ProductsEnd: (DefProductsEnd (first #0 (cases 1 #2)))
ShowingNext: (DefShowingNext #0)
ShowingEnd: DefShowingEnd
PassedVariable: (DefPassed #2 #0)
PassedKind: (DefPassed (first #4 (cases 6 (#7 (first #2 (cases 9 #10))))) (DefProper (first (FactFitsAgree #3) (cases
 5 (#6 (FactAtTyped 1= 4 (first #2 (cases 8 #10)))))) (FactAtFewer (FactAtFits (first #2 (cases 6 #8)) #3) (FactCount
 #1 #5))))
PassedData: (DefPassed (first #3 (cases 5 (#6 (first #2 (cases 8 #9))))) (FactProper 1= First (first #2 (cases 4 #6))
 (DefProductsEnd (first #0 (cases 4 #5)))))
PassedProof: (DefPassed (first #3 (cases 5 #6)) (FactProperFits (first #3 (cases 4 #6)) #2))
PassedWritten: (DefPassed (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))) (FactProper (first #1 (cases 3 #5)) #0))
PassedOther: (DefPassed (first #1 (cases 3 (#4 (first #0 (cases 6 #7))))) (first #0 (cases 2 #4)))
Enclosed: (DefEnclosed (Trans 1= 3 (first #0 (cases 4 #5)) (Symm (first (FactFitsAgree #3) (cases 4 (#5 (Symm (first
 #2 (cases 7 #8)))))))) (DefProper (first (FactFitsAgree #3) (cases 4 (#5 (Trans 1= 3 (Symm (first #2 (cases 7 #8)))
 (Symm (Symm (first #2 (cases 7 #8)))))))) (FactAtFewer (FactAtFits (first #2 (cases 5 #7)) #3) (FactCount #1 #4))))
JoinedFunction: (DefJoined (first #0 (cases 1 (#4 (Symm (first #0 (cases 7 #9)))))) (first #0 (cases 1 (#6
 DefLambda))))
JoinedOther: (DefJoined (Symm (Trans 1= (app (lam (sort (succ zero)) 0) (sort zero)) (App 5= 6 (Symm (first #0 (cases
 1 (#4 (first #0 (cases 7 #9)))))) (SortEq Zero)) (Beta 2= 6 (FactTyped 1= 2 (first (opens (lam (sort (succ zero)) 0)
 (Next 2) (pi (sort (succ zero)) 6)) (FactTypedOpens (first #0 (cases 2 #3))) (cases 2 (#3 (Var #1))))) (SortEq
 Zero)))) (FactAtArgument 3= (pi (sort (succ zero)) 6) 4= (sort (succ zero)) (first #0 (cases 1 (#6 DefLambda)))
 RestHere (FactProper 1= First (AwaitsAt 2= (sort (succ zero)) (AwaitsSort (SortEq Zero)) DefFitsSame) (DefProductsEnd
 NoProductSort))))
CallVariable: (DefCall (first #3 (cases 6 (#8 (first #0 (cases 9 #10))))) (first #1 (cases 6 (#8 DefShowingEnd))))
CallReady: (DefCall (Trans 1= 2 (first #2 (cases 5 (#7 (first #0 (cases 8 #9))))) (Symm (Symm (first #1 (cases 5
 #6))))) (first #1 (cases 5 #7)))
CallWaiting: (DefCall (Trans 1= (5 4) (Trans 1= 2 (first #5 (cases 8 (#10 (first #0 (cases 11 #12))))) (first #5
 (cases 8 (#10 (first #3 (cases 11 (#12 (Symm (first #2 (cases 14 #15)))))))))) (Symm (Symm (first #4 (cases 8 #9)))))
 (first #4 (cases 8 #10)))
Literal: DefLiteral
FinishedLiteral: DefFinished
FinishedConstructor: DefFinished
ClosureWhole: (DefClosure #0 (FactTyped #0) (Symm #1) (FactAtFewer #1 (FactCount #2 (FactTypedShowing #0))) (AwaitsAt
 (FactLambda #1 (FactTyped #0) (FactTypedShows #0)) DefFitsSame))
ClosureBeside: (first (literally 0 4) (first #0 (cases 2 #3)) (cases 2 (DefClosure (first #1 (cases 3 #4)) (first #1
 (cases 3 #5)) (Symm (Symm (first #1 (cases 4 (#7 #3))))) (first #1 (cases 6 (#10 #3 #4 #5))) (first #1 (cases 4 (#9
 #3))))))
ClosureOver: (first (literally 0 (5 1)) (first #0 (cases 4 #5)) (cases 4 (DefClosure (first (opens (lam 4 (5 x0))
 (Next 3) (pi 4 (9 x0))) (FactTypedOpens (first #3 (cases 5 #6))) (cases 5 (#6 (first #1 (cases 7 #8))))) (first #3
 (cases 5 #7)) (Symm (Trans 1= (app (lam 4 (5 x0)) 1) (App 4= 4 5= (9 x0) (Symm (first #3 (cases 6 (#9 #5)))) (first
 #1 (cases 6 #7))) (Beta 2= (9 x0) (FactTyped 1= 3 (first (opens (lam 4 (5 x0)) (Next 3) (pi 4 (9 x0)))
 (FactTypedOpens (first #3 (cases 7 #8))) (cases 7 (#8 (Var #6))))) (first #1 (cases 6 #7))))) (FactAtArgument 3= (pi
 4 (9 x0)) (first #3 (cases 8 (#12 #5 #6 #7))) RestHere #1) (FactAtArgument 3= (pi 4 (9 x0)) (first #3 (cases 6 (#11
 DefLambda))) RestHere #1))))
TypedFunction: (DefTypedFunction 4= 4 (first #0 (cases 2 #3)) (#1 (DefDeclared #2)))
TypedEnd: (DefTypedEnd (first #0 (cases 1 #2)))
BoundHere: (DefBound LiterallyHere)
BoundApplication: (first (literally 1 (3 0)) (first #0 (cases 2 #3)) (cases 2 (first (literally 2 (4 0)) (first #1
 (cases 3 #4)) (cases 3 (DefBound LiterallyHere)))))
BoundFunction: (first (literally 1 (3 0)) (first #0 (cases 2 #3)) (cases 2 (DefBound (FactLiterallyFunction #2 (first
 (bound 0 (2 6) (fun (4 x0 6))) #1 (cases 3 #4))))))
BoundProduct: (first (literally 1 (3 0)) (first #0 (cases 2 #3)) (cases 2 (DefBound (FactLiterallyProduct #2 (first
 (bound 0 (2 6) (fun (4 x0 6))) #1 (cases 3 #4))))))
BoundLet: (first (literally 1 (4 0)) (first #0 (cases 3 #4)) (cases 3 (first (literally 2 (5 0)) (first #1 (cases 4
 #5)) (cases 4 (DefBound (FactLiterallyLet #3 #4 (first (bound 0 (3 9) (fun (6 x0 9))) #2 (cases 5 #6))))))))
BoundField: (first (literally 4 (5 0)) (first #0 (cases 1 #2)) (cases 1 (DefBound LiterallyHere)))
BoundOther: (DefBound LiterallyHere)
SoughtFunction: DefSought
SoughtRecursor: DefSought
SoughtArgument: DefSought
SoughtOver: DefSought
SoughtPart: DefSought
SoughtField: DefSought
SearchedVariable: DefSearched
SearchedOther: DefSearched
Cased: (DefCased (first #4 (cases 5 #6)) (first #4 (cases 6 (#8 #5))))
ListingConstructor: (DefListing (DefGoodCases (cases 7 (DefSoundCase (DefSuited (first (FactFitsAgree #3) (cases 8 (#9
 (first #0 (cases 11 #12))))) (FactSuitableFits (FactSuitableFits (FactWorthSuits (ConstructsBy #1) #2 #8)
 DefFitsSame) #3)) (FactSuitsWorth (ConstructsBy #1) #2 (FactSuitableFits #8 (FactFitsBack #3))) (first #4 (cases 8
 #9))) (first (goodcases 16 5) (first #6 (cases 9 #10)) (cases 9 (#10 #8))))) (DefMadeCases (cases 8 (first #4 (cases
 9 (#12 (first #5 (cases 13 #15)) (Symm (first #5 (cases 13 #14))) (first (FactFitsAgree #3) (cases 13 (#14 (first #0
 (cases 16 #17))))) #7))) (first (madecases 16 (fun (6 x0)) (fun (7 x0)) 9) (first #6 (cases 10 (#12 #7))) (cases 10
 (#11 #9))))))
ListingStructure: (DefListing (first #0 (cases 1 #2)) (first #0 (cases 2 (#4 #1))))
ListingEnd: (DefListing (DefGoodCases (cases 0)) (DefMadeCases (cases 1)))
BodiedField: (DefBodied (DefClosing (cases 4 (cases 2 (cases 3 (cases 6 (cases 8 (DefAgree (first (agree 12 3) (first
 (closing (1 15) 3 9) (first (bodied (1 15) (app 2 15) 3 (fun (4 x0)) (fun (5 x0)) 6 (7 15) (8 15) 9 10) (#1
 (DefDeclared (first (FactSuitableHere #3) (cases 12 #13)))) (cases 12 #13)) (cases 12 (#13 #7 #10 #5))) (cases 12
 (#13 #11))) (first (agree 12 3) (first (closing (1 15) 3 9) (first (bodied (1 15) (app 2 15) 3 (fun (4 x0)) (fun (5
 x0)) 6 (7 15) (8 15) 9 10) (#1 (DefDeclared (first (FactSuitableHere #3) (cases 12 #13)))) (cases 12 #13)) (cases 12
 (#13 #7 #10 #5))) (cases 12 (#14 #11)))))))))) (Lam 2= 11 (first #0 (cases 4 #5)) (first (#1 (DefDeclared (Var #4)))
 (cases 5 (#7 (App #2 (Var #4)) #3)))) (DefMadeCase (cases 8 (cases 6 (cases 7 (cases 11 (first (madecase (app 2 17)
 (1 17) 9 (app 12 17) (fun (4 x0)) (fun (5 x0)) 6) (first (bodied (1 17) (app 2 17) 3 (fun (4 x0)) (fun (5 x0)) 6 (7
 17) (8 17) 9 10) (#1 (DefDeclared (first (FactSuitableHere #7) (cases 14 #15)))) (cases 14 (#17 (FactAtArgument #2
 RestHere (FactSuitableHere #7)) (Trans 1= (app (lam 0 (7 x0)) 17) (App #3 (first (FactSuitableHere #7) (cases 18
 #19))) (Beta 2= (8 x0) (first (#1 (DefDeclared (Var #18))) (cases 19 (#21 (App #4 (Var #18)) #5))) (first
 (FactSuitableHere #7) (cases 18 #19)))) (App #4 (first (FactSuitableHere #7) (cases 18 #19))) #5))) (cases 14 (#15
 #10 #13 #9)))))))))
BodiedEnd: (DefBodied (DefClosing (cases 5 (cases 3 #1))) (Trans 1= (3 1) (Symm (first #2 (cases 5 #6))) (Symm (Symm
 (first #2 (cases 5 #6))))) (DefMadeCase (cases 9 (cases 7 (cases 8 (DefMadeAt (Trans #4 (Symm (first #2 (cases 10
 #11)))) #3))))))
EndedFunction: (DefEnded (DoesTake (cases 9 (first (ended (fun (1 x0 12)) (fun (2 x0 12)) 3 4 5 6 (fun (app (7 x0)
 12)) (8 12)) #0 (cases 10 (#11 (DefEndCases (first (fits (0 25) (0 4)) (FactFitsHere 1= (1 25 x0) 3= (1 4 x0) (first
 #4 (cases 18 (#19 #13)))) (first (FactFitsBack #18) (first (endat 9 (7 24) (pi (0 4) (1 4 x0)) (Next 3) (pi (0 25) (1
 25 x0))) (first #1 (cases 20 (#21 #13 #14 #15 #16 #17))) (first (FactProperFits #8 #19) (first (awaitsat (app (7 24)
 12) 3 (1 25 12)) (FactAtArgument 3= (pi (0 25) (1 25 x0)) (first (endat 9 (7 24) (pi (0 4) (1 4 x0)) (Next 3) (pi (0
 25) (1 25 x0))) (first #1 (cases 22 (#23 #13 #14 #15 #16 #17))) (cases 22 #24)) RestHere #21) (DefEndAt (App 4= (0 4)
 5= (1 4 x0) (first (endat 9 (7 24) (pi (0 4) (1 4 x0)) (Next 3) (pi (0 25) (1 25 x0))) (first #1 (cases 23 (#24 #13
 #14 #15 #16 #17))) (cases 23 #24)) (first #8 (cases 23 #24))) #22))))))) (App #2 (first #8 (cases 13 #14)))
 (DefMakersVary (first (fits (0 28) (0 4)) (FactFitsHere 1= (1 28 x0) 3= (1 4 x0) (first #4 (cases 19 (#20 #18))))
 (first (FactFitsBack #19) (first (FactProperFits #8 #20) (first (suitable (pi (0 28) (1 28 x0)) (Argument 12 27))
 (SuitableNext RestHere #21 #16) (cases 22 (cases 23 (first #3 (cases 26 (#27 (PeeledNext #13) (PeeledNext #14)
 (ResultingNext #23 #15) #22 (ExactlyNext #17) #18)))))))))) (DefVaries (FactFitsBelow 0= (0 24) 1= (1 24 x0) 2= (0 4)
 3= (1 4 x0) (first #4 (cases 14 (#15 #13))) (first (agree (0 24) (0 4)) (FactFitsAgree (FactFitsHere 1= (1 24 x0) 3=
 (1 4 x0) (first #4 (cases 14 (#15 #13))))) (cases 14 (#16 (first #8 (cases 17 #18))))) (FactProperCall #8))) #5 #6
 #7))))) (cases 1 FewerNone (FewerNext (first (ended (fun (1 x0 11)) (fun (2 x0 11)) 3 4 5 6 (fun (app (7 x0) 11)) (8
 11)) #0 (cases 3 (#5 (first #1 (cases 6 #7))))))))
EndedAlike: (DefEnded (DoesLook #6 #5 #4 (DefAgree (first (agree (0 7) (0 2)) (FactFitsAgree (first #3 (cases 9 (#10
 #7)))) (cases 9 (#10 #8))) (first (agree (0 7) (0 2)) (FactFitsAgree (first #3 (cases 9 (#10 #7)))) (cases 9 (#11
 #8)))) (DefJumpCases (DefJumpAt (first (endat 6 (5 7) (0 2) First (0 8)) (first #0 (cases 12 (#13 #7 #8 #9 #10 #11)))
 (cases 12 #13)) (FactAtCalled 1= First 2= (0 8) (first (endat 6 (5 7) (0 2) First (0 8)) (first #0 (cases 12 (#13 #7
 #8 #9 #10 #11))) (cases 12 #14)) FewerNone SuitableNone))) (DefFitMakers GoodNone PairsSame)) (cases 0 FewerNone))
EndedOver: (DefEnded (DoesLook #6 #5 #4 (DefAgree (first (agree (0 7) (0 2)) (FactFitsAgree (first #3 (cases 9 (#10
 #7)))) (cases 9 (#10 #8))) (first (agree (0 7) (0 2)) (FactFitsAgree (first #3 (cases 9 (#10 #7)))) (cases 9 (#11
 #8)))) (DefJumpCases (DefJumpAt (first (endat 6 (5 7) (0 2) First (0 8)) (first #0 (cases 12 (#13 #7 #8 #9 #10 #11)))
 (cases 12 #13)) (FactAtCalled 1= First 2= (0 8) (first (endat 6 (5 7) (0 2) First (0 8)) (first #0 (cases 12 (#13 #7
 #8 #9 #10 #11))) (cases 12 #14)) FewerNone SuitableNone))) (first #2 (cases 8 (#9 PeeledHere PeeledHere ResultingEnd
 SuitableNone ExactlyNone #7)))) (cases 0 FewerNone))
PairedSame: (DefPaired (FactPeeled #1 #0))
PairedOver: (DefPaired (cases 1 (cases 2 (cases 3 PairsEach)) (cases 2 (cases 3 (cases 6 (first (paired (1 8) (2 8) (3
 8)) (#0 (DefDeclared (first (FactSuitableHere #3) (cases 9 #10)))) (cases 9 (#10 #4 #5 #8))))))))
PairedMaker: (DefPaired (cases 7 (cases 8 (cases 9 (PairsMaker #0 #1 #2 (first #4 (cases 10 (#11 (first #3 (cases 13
 #14))))) (ConstructsBy #5) (first #6 (cases 10 (#11 PeeledHere PeeledHere #9))))))))
MakersOver: (DefMakers (cases 4 (cases 1 (cases 2 (cases 3 (cases 7 (cases 9 (first (makers (1 8) 2 (3 8)) (#0
 (DefDeclared (first (FactSuitableHere #3) (cases 12 #13)))) (cases 12 (#13 #6 #8 #11 #5))))))))))
MakersOf: (DefMakers (cases 8 (cases 5 (cases 6 (cases 7 (first #4 (cases 9 #10)))))))
MakersNone: (DefMakers (cases 0 (cases 1 (cases 2 GoodNone))))
MakingsConstructor: (DefMakings (GoodMaker (first #0 (cases 5 #6)) (ConstructsBy #1) #2 #3 (first #4 (cases 5 #6))))
MakingsStructure: (DefMakings (first #0 (cases 1 #2)))
MakingsEnd: (DefMakings GoodNone)
ClosingNext: (DefClosing (cases 3 (cases 1 (cases 2 (cases 5 (cases 7 (DefAgree (first (agree 4 2) (first (closing (1
 7) 2 3) (#0 (DefDeclared (first (FactSuitableHere #2) (cases 11 #12)))) (cases 11 (#12 #6 #9 #4))) (cases 11 (#12
 #10))) (first (agree 4 2) (first (closing (1 7) 2 3) (#0 (DefDeclared (first (FactSuitableHere #2) (cases 11 #12))))
 (cases 11 (#12 #6 #9 #4))) (cases 11 (#13 #10))))))))))
ClosingEnd: (DefClosing (cases 4 (cases 2 #1)))
CodeOperation: (DefCode (Constant #2 #3) (DoesTake (cases 6 (DoesTake (cases 8 (DoesOperate (FactProperCalled #5)
 (FactProperCalled #7) (Operates #1 #4 (Constant #2 #3) (first #5 (cases 9 #10)) (first #7 (cases 9 #10)) (App 4= 4 5=
 7 (App (Constant #2 #3) (first #5 (cases 9 #10))) (first #7 (cases 9 #10))) (DefAgree #9 #9))))))) (cases 5 (cases 6
 SuitableNone) (cases 6 (cases 8 (cases 9 (cases 11 (cases 13 (cases 7 (cases 12 (cases 15 (cases 10 (never 16) (first
 (FactName #2 #16) (cases 18 #11))))) (cases 12 (cases 15 (cases 16 (cases 17 (cases 18 (cases 20 (cases 10 (never 21)
 (first (FactName #2 #21) (cases 23 #11)))))))))))))))))
ReadingOperation: DefReading
ReadingOther: DefReading
CodeDefinition: (DefCode (Trans 1= 4 (first #2 (cases 6 #7)) (Symm (first #2 (cases 6 #7)))) (FactDoesFits 0= 6 (first
 #4 (cases 6 #8)) (FactFitsBack #5) (Trans 1= 4 (first #2 (cases 6 #7)) (Symm (Symm (first #3 (cases 6 #7)))))) (cases
 7 (cases 6 SuitableNone) (cases 6 (cases 8 (cases 10 (cases 12 (cases 14 (cases 11 (never 17) (first (FactName #1
 #17) (cases 19 #12))))))))))
CodeConstructor: (DefCode (Constant #0 #1) (first #2 (cases 3 (#4 (DefTakesAll (FactConstantCalled #0 (Constant #0 #1)
 #5)) (Constant #0 #1)))) (cases 4 (cases 3 SuitableNone) (cases 3 (cases 5 (cases 7 (cases 9 (cases 11 (cases 8
 (never 14) (first (FactName #0 #14) (cases 16 #9))))))))))
CodeApart: (DefCode (Lam 2= 12 (first #0 (cases 10 #11)) (FactTyped 1= 3 (first (#3 (DefDeclared (Var #10))) (cases 11
 #12)))) (DoesTake (cases 11 (first (ended (fun (7 x0)) (fun (10 x0)) 3 15 0 9 (fun (6 x0)) (11 15)) #9 (cases 12 (#13
 (DefEndCases (first (#7 (DefValued #15) (DefDeclared (Trans (Symm #15) (Symm (Symm #15))))) (first (agree (7 15) (7
 28)) (DefAgree (first (FactFitsAgree (#7 (DefValued (Symm #15)) (DefDeclared (first #10 (cases 22 #23))))) (cases 22
 (#23 #21))) (first (FactFitsAgree (#7 (DefValued #15) (DefDeclared (Trans (Symm #15) (Symm (Symm #15)))))) (cases 22
 (#23 #21)))) (DefEndAt (Trans 1= (1 15) (Beta 2= (7 x0) (FactTyped 1= 3 (first (#3 (DefDeclared (Var #22))) (cases 23
 #24))) (first #10 (cases 22 #23))) (Trans (LemmaReplacing 1= (1 x0) 2= (7 x0) 3= 12 (first #0 (cases 22 #23)) #15
 (FactTyped 1= 3 (first (#3 (DefDeclared #22)) (cases 23 #24))) #21) (first (FactFitsAgree (#7 (DefValued #15)
 (DefDeclared (Trans (Symm #15) (Symm (Symm #15)))))) (cases 22 (#23 (first (#3 (DefDeclared (Trans (Symm #15) (Symm
 (Symm #15))))) (cases 25 (#28 (Symm (Symm (first (madeat 27 (4 28) (5 28) 8) (first (madecase 33 32 31 30 (fun (4
 x0)) (fun (5 x0)) 8) (first (madecases 9 (fun (4 x0)) (fun (5 x0)) 8) (first #5 (cases 31 (#33 (DefPointwise (first
 (#3 (DefDeclared #34)) (cases 35 #37)))))) (cases 31 (#32 #19))) (cases 31 (#32 #16 #17 #18))) (cases 31
 #32)))))))))))) (first (#3 (DefDeclared (Trans (Symm #15) (Symm (Symm #15))))) (cases 22 (#26 0= 8 (first (madeat 27
 (4 28) (5 28) 8) (first (madecase 33 32 31 30 (fun (4 x0)) (fun (5 x0)) 8) (first (madecases 9 (fun (4 x0)) (fun (5
 x0)) 8) (first #5 (cases 28 (#30 (DefPointwise (first (#3 (DefDeclared #31)) (cases 32 #34)))))) (cases 28 (#29
 #19))) (cases 28 (#29 #16 #17 #18))) (cases 28 #30)) #4 (first (madeat 27 (4 28) (5 28) 8) (first (madecase 33 32 31
 30 (fun (4 x0)) (fun (5 x0)) 8) (first (madecases 9 (fun (4 x0)) (fun (5 x0)) 8) (first #5 (cases 28 (#30
 (DefPointwise (first (#3 (DefDeclared #31)) (cases 32 #34)))))) (cases 28 (#29 #19))) (cases 28 (#29 #16 #17 #18)))
 (cases 28 #29))))))))) (App 4= 0 5= (7 x0) (Lam 2= 12 (first #0 (cases 15 #16)) (FactTyped 1= 3 (first (#3
 (DefDeclared (Var #15))) (cases 16 #17)))) (first #10 (cases 15 #16))) (DefMakersVary (DefFitMakers (first (#6
 (DefDeclared (Trans (Symm #20) (Symm (Symm #20))))) (cases 21 (#22 #16 #17 #18 #19))) (first (#8 (DefValued #20)
 (DefDeclared (Trans (Symm #20) (Symm (Symm #20))))) (cases 21 (#22 #15 #16 #18))))) (DefVaries (#7 (DefValued #15)
 (DefDeclared (Trans (Symm #15) (Symm (Symm #15)))))) (first #5 (cases 15 #16)) (first #10 (cases 15 #16))
 (FactProperCalled #10)))))) (cases 10 (cases 11 SuitableNone) (cases 11 (SuitableNext 4= (7 15) RestHere #13
 (FactTypedAdmits 1= 3 (first (closure (1 15) 2 3 (4 15) (5 15) (fun (6 x0)) (7 15)) (#3 (DefDeclared (first #13
 (cases 15 #16)))) (cases 15 #16)) #14 (first (ended (fun (7 x0)) (fun (10 x0)) 3 15 0 9 (fun (6 x0)) (11 15)) #9
 (cases 15 (#17 (first #10 (cases 18 #19))))))))))
CodeLook: (DefCode (Lam 2= 8 (first #0 (cases 8 #9)) (FactTyped (#2 (DefDeclared (Var #8))))) (DoesTake (cases 9
 (first (ended (fun (4 x0)) (fun (6 x0)) 3 11 0 5 (fun x0) (7 11)) #7 (cases 10 (#11 (DefEndCases (first (#5
 (DefValued #13) (DefDeclared (Trans (Symm #13) (Symm (Symm #13))))) (first (agree (4 11) (4 24)) (DefAgree (first
 (FactFitsAgree (#5 (DefValued (Symm #13)) (DefDeclared (first #8 (cases 20 #21))))) (cases 20 (#21 #19))) (first
 (FactFitsAgree (#5 (DefValued #13) (DefDeclared (Trans (Symm #13) (Symm (Symm #13)))))) (cases 20 (#21 #19))))
 (DefEndAt (Trans 1= (1 11) (Beta 2= (4 x0) (FactTyped (#2 (DefDeclared (Var #20)))) (first #8 (cases 20 #21))) (Trans
 (LemmaReplacing 1= (1 x0) 2= (4 x0) 3= 8 (first #0 (cases 20 #21)) #13 (FactTyped (#2 (DefDeclared #20))) #19) (first
 (FactFitsAgree (#5 (DefValued #13) (DefDeclared (Trans (Symm #13) (Symm (Symm #13)))))) (cases 20 (#21 (Symm (first
 (madeat 23 (1 24) (4 24) 3) (first (madecase 29 28 27 26 (fun (1 x0)) (fun (4 x0)) 3) (first (madecases 5 (fun (1
 x0)) (fun (4 x0)) 3) (first #3 (cases 23 (#25 (DefPointwise (FactTyped (#2 (DefDeclared #26))))))) (cases 23 (#24
 #17))) (cases 23 (#24 #14 #15 #16))) (cases 23 #24)))))))) (first (madeat 23 (1 24) (4 24) 3) (first (madecase 29 28
 27 26 (fun (1 x0)) (fun (4 x0)) 3) (first (madecases 5 (fun (1 x0)) (fun (4 x0)) 3) (first #3 (cases 20 (#22
 (DefPointwise (FactTyped (#2 (DefDeclared #23))))))) (cases 20 (#21 #17))) (cases 20 (#21 #14 #15 #16))) (cases 20
 #22)))))) (App 4= 0 5= (4 x0) (Lam 2= 8 (first #0 (cases 13 #14)) (FactTyped (#2 (DefDeclared (Var #13))))) (first #8
 (cases 13 #14))) (DefMakersVary (DefFitMakers (first (#4 (DefDeclared (Trans (Symm #18) (Symm (Symm #18))))) (cases
 19 (#20 #14 #15 #16 #17))) (first (#6 (DefValued #18) (DefDeclared (Trans (Symm #18) (Symm (Symm #18))))) (cases 19
 (#20 #13 #14 #16))))) (DefVaries (#5 (DefValued #13) (DefDeclared (Trans (Symm #13) (Symm (Symm #13)))))) (first #3
 (cases 13 #14)) (first #8 (cases 13 #14)) (FactProperCalled #8)))))) (cases 8 (cases 9 SuitableNone) (cases 9
 (SuitableNext 4= (4 11) RestHere #11 (FactTypedAdmits 1= 3 (#2 (DefDeclared (first #11 (cases 13 #14)))) #12 (first
 (ended (fun (4 x0)) (fun (6 x0)) 3 11 0 5 (fun x0) (7 11)) #7 (cases 13 (#15 (first #8 (cases 16 #17))))))))))
CodeFunction: (DefCode (Lam 2= 5 (first #0 (cases 3 #4)) (first (#2 (DefProper (Var #3) (AwaitsAt 2= 0 (AwaitsEntry
 #3) DefFitsSame)) (DefDeclared (Var #3))) (cases 4 #5))) (DoesTake (cases 4 (FactDoesFits 0= (1 8) 1= (3 8) (first
 (#2 #3 (DefDeclared (first #3 (cases 5 #6)))) (cases 5 #7)) DefFitsSame (Beta 2= (3 x0) (first (#2 (DefProper (Var
 #5) (AwaitsAt 2= 0 (AwaitsEntry #5) DefFitsSame)) (DefDeclared (Var #5))) (cases 6 #7)) (first #3 (cases 5 #6))))))
 (cases 3 (cases 4 SuitableNone) (cases 4 (SuitableNext 4= (3 8) RestHere #6 (first (#2 #6 (DefDeclared (first #6
 (cases 8 #9)))) (cases 8 (#11 #5 #7)))))))
CodeValue: (DefCode (first #3 (cases 5 (#6 (Trans 1= 2 (first #0 (cases 8 #9)) (Symm (first #0 (cases 8 #9)))))))
 (DoesIs (WorthCalled (FactAtCalled 1= First 2= 3 (first #0 (cases 5 #7)) FewerNone SuitableNone)) (first #3 (cases 5
 (#6 (first #0 (cases 8 #9)))))) (cases 5 (cases 6 SuitableNone)))
CastHere: (DefCast (first (eq 1 (15 (ConstructorOf (Member 13 14) First)) 10) (ProofIrrel (Conv 0= (sort 12) 2= (succ
 12) (SortEq (first #7 (cases 15 #16))) (Trans 1= 11 (first #4 (cases 15 #16)) (Symm (first #4 (cases 15 #16)))))
 (first #3 (cases 15 (#17 (first #1 (cases 18 #21))))) (Conv 0= 11 2= 12 (Symm (first #4 (cases 15 #16))) (first #14
 (cases 15 (#16 (first #8 (cases 18 #19))))))) (Trans 1= (app 0 (15 (ConstructorOf (Member 13 14) First))) (App 4= 8
 5= (9 x0) (first (agree 7 (pi 8 (9 x0))) (first #1 (cases 16 #18)) (cases 16 (#17 (first #1 (cases 19 #20))))) (first
 #3 (cases 16 (#17 #15)))) (Trans 1= 21 (Conv 0= 26 2= 27 (Symm (first #11 (cases 16 #17))) (first #12 (cases 16 (#17
 (Symm #13))))) (Conv 0= 26 2= 27 (Symm (first #11 (cases 16 #17))) (first #12 (cases 16 (#17 (Conv 0= 23 2= 25 (first
 #10 (cases 19 #20)) (first #9 (cases 19 #20)))))))))))
CastOver: (DefCast (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #1 (cases 6 #8)) (cases 6 (#7 (first #2
 (cases 9 (#10 (first #0 (cases 12 (#13 #3 #4 #5))))))))) (first #1 (cases 6 #9))))
CodeCast: (DefCode (first #6 (cases 7 (#8 (Trans 1= 2 (first #0 (cases 10 #11)) (Symm (first #0 (cases 10 #11)))))))
 (DoesCast (FactAtCalled 1= First 2= 13 (first #3 (cases 7 #9)) FewerNone SuitableNone) (first #4 (cases 7 (#8 (Trans
 1= 10 (Symm (first #3 (cases 10 #11))) (Symm (Symm (first #3 (cases 10 #11)))))))) (Trans 1= 10 (Trans 1= 2 (first #6
 (cases 11 (#12 (first #0 (cases 14 #15))))) (first #6 (cases 11 (#12 (first #2 (cases 14 (#15 (first #1 (cases 17
 (#18 #8 #9 #10)))))))))) (Symm (first #7 (cases 11 (#12 (first #4 (cases 14 (#15 (Symm (first #3 (cases 17
 #18)))))))))))) (cases 7 (cases 8 SuitableNone)))
CodeOther: (first (hit 6 2 7 8 NoArgument) (first #5 (cases 6 (#7 1= 5 (WorthCalled (FactAtCalled 1= First 2= 3 (first
 #0 (cases 8 #10)) FewerNone SuitableNone)) ExactlyNone (first #4 (cases 8 #9))))) (cases 6 (cases 11 (cases 12
 (DefCode (first #3 (cases 15 (#16 (Trans 1= 2 (first #0 (cases 18 #19)) (Symm (first #0 (cases 18 #19))))))) (DoesIs
 (FactAlongFirst #10 (first (soundcase 14 15 16 5) (first (goodcases 6 5) (first #4 (cases 15 #16)) (cases 15 (#16
 #7))) (cases 15 (#17 #9 #8)))) (Trans 1= 2 (first #3 (cases 15 (#16 (first #0 (cases 18 #19))))) (Symm (first (agree
 22 5) (first (closing 15 5 16) (first (soundcase 14 15 16 5) (first (goodcases 6 5) (first #4 (cases 15 #16)) (cases
 15 (#16 #7))) (cases 15 #18)) (cases 15 (#16 #13 #9 #8))) (cases 15 (#16 (Symm #14))))))) (cases 15 (cases 16
 SuitableNone)))))))
CodeCall: (DefCode (first #2 (cases 7 (#8 (Trans 1= 2 (first #0 (cases 10 #11)) (Symm (first #0 (cases 10 #11)))))))
 (FactDoesEnds 0= 0 (FactDoesEnds 0= 2 1= 3 (first #6 (cases 7 (#8 (Conv 0= 6 2= 8 (Symm (first #5 (cases 10 #11)))
 (Conv 0= 5 2= 7 (first #3 (cases 10 #11)) (first #2 (cases 10 (#11 (Trans 1= 0 (Symm (first #0 (cases 13 #14))) (Symm
 (Symm (first #0 (cases 13 #14)))))))))) (FactAtCalled 1= First 2= 3 (first #0 (cases 10 #12)) FewerNone
 SuitableNone)))) (first #6 (cases 7 #9)) (DefAgree (first #2 (cases 8 (#10 (Conv 0= 6 2= 7 (Symm (first #3 (cases 11
 #12))) (Conv 2= 8 (first #5 (cases 11 #12)) #7))))) (Conv 0= 6 2= 8 (Symm (first #5 (cases 8 #9))) (Conv 0= 5 2= 7
 (first #3 (cases 8 #9)) (first #2 (cases 8 (#9 #7)))))) (first #0 (cases 7 #8))) (first #6 (cases 7 #9)) #2 (first #2
 (cases 7 (#8 (Trans 1= 2 (first #0 (cases 10 #11)) (Symm (first #0 (cases 10 #11)))))))) (first (noargument 10)
 (first (ends 9) (first #6 (cases 9 #11)) (cases 9 (#10 #7))) (cases 9 (cases 7 (cases 8 SuitableNone)))))
CodeAgain: (DefCode (first #2 (cases 7 (#8 (Trans 1= 2 (first #0 (cases 10 #11)) (Symm (first #0 (cases 10 #11)))))))
 (DoesLook (FactAtCalled 1= First 2= 3 (first #0 (cases 7 #9)) FewerNone SuitableNone) (first #5 (cases 7 (#9 (first
 #2 (cases 10 (#11 (Trans 1= 0 (Symm (first #0 (cases 13 #14))) (Symm (Symm (first #0 (cases 13 #14))))))))))) (first
 #6 (cases 7 #8)) (DefAgree #8 #8) (DefJumpCases (DefJumpAt (Trans 1= 10 (Trans 1= 2 (first #2 (cases 12 (#13 (first
 #0 (cases 15 #16))))) (first #5 (cases 12 (#13 #7)))) (Symm (first (madeat 9 10 5 First) (first (madecase 15 14 13 12
 (fun x0) (fun 5) First) (first (madecases 8 (fun x0) (fun 5) First) (first #6 (cases 12 (#14 (DefPointwise (first #5
 (cases 16 (#17 #15))))))) (cases 12 (#13 #11))) (cases 12 (#13 #8 #9 #10))) (cases 12 #13)))) (FactAtCalled 1= First
 2= 5 (first (madeat 9 10 5 First) (first (madecase 15 14 13 12 (fun x0) (fun 5) First) (first (madecases 8 (fun x0)
 (fun 5) First) (first #6 (cases 12 (#14 (DefPointwise (first #5 (cases 16 (#17 #15))))))) (cases 12 (#13 #11)))
 (cases 12 (#13 #8 #9 #10))) (cases 12 #14)) FewerNone SuitableNone))) (DefFitMakers GoodNone PairsSame)) (cases 7
 (cases 8 SuitableNone)))
OnwardLook: (DefOnward (FactDoesEnds (first #1 (cases 5 (#7 ExpectsNone #4))) (DefEnds (cases 5 NoArgumentHere)) #2
 #3) (DefEnds (cases 3 NoArgumentHere)))
OnwardOperation: (DefOnward (first (operates (app (app (Const (Declared 0)) 3) 4) 6 1 2 3 4) (first (does (app (app
 (Const (Declared 0)) 3) 4) 6 (Operate 1 2 3 4)) (first #1 (cases 5 (#7 ExpectsNone #4))) (cases 5 #8)) (cases 5
 (FactDoesEnds (first #1 (cases 13 (#15 ExpectsNone #4))) (DefEnds (cases 13 NoArgumentHere)) #2 #3))) (DefEnds (cases
 3 NoArgumentHere)))
Lambda: DefLambda
LookingFunction: DefLooking
LookingArgument: DefLooking
OnwardCall: (DefOnward (DoesGoto #1 #0 #0 (DefAgree #2 #2)) (DefEnds (cases 0 NoArgumentHere)))
WaitsArgument: (DefWaits (DoesTake (cases 4 (first (waits (1 6) (app 2 6) (3 6)) #0 (cases 5 (#6 (DefTakesAll
 (FactCalledBack (first #1 (cases 8 (#9 (SuitableNext #4 #3 #7)))))) (App #2 (first #3 (cases 7 #8)))))))))
WaitsEnd: (DefWaits (DoesIs (WorthCalled (first #1 (cases 3 (#4 SuitableNone)))) #2))
FitsSame: DefFitsSame
FitsProduct: (DefFitsProduct #0 #1 (#2 (DefProductsEnd #3) (DefDeclared #4)))
FitsEnd: (DefFitsEnd (first #0 (cases 3 #4)) (first #1 (cases 3 #4)) #2)
LengthenedFunction: (DefLengthened (Trans 1= (lam 2 (1 x0)) (Symm (Lam 2= 5 (Symm (first #0 (cases 2 #3))) (Trans 1=
 (4 6) (first (#1 (DefDeclared (Var #2))) (cases 3 #4)) (Symm (first (#1 (DefDeclared (Var #2))) (cases 3 #4))))))
 (Lam 2= 5 (Trans 1= 0 (Symm (first #0 (cases 2 #3))) (Symm (Symm (first #0 (cases 2 #3))))) (first (#1 (DefDeclared
 (Var #2))) (cases 3 #4)))))
LengthenedBody: (DefLengthened (Trans 1= (lam 1 (app 0 x0)) (Symm (Eta (first #2 (cases 4 (#5 (first #1 (cases 7
 #8))))))) (Lam 2= 5 (first #0 (cases 4 #5)) (first (#3 (DefDeclared (Var #4))) (cases 5 #6)))))
LengthenedEnd: (DefLengthened (Symm (Beta 2= 1 (Var #2) (first #1 (cases 2 (#3 (first #0 (cases 5 #6))))))))
"]

/-- Whether the entries of one portion prove the inferences that they name. -/
noncomputable def programPortion (k : Nat) : Bool := showsPortion programProofs 4 k

kernel_checks programPortions : programPortion below 43

/-- **Every entry proves the inference that it names.** -/
theorem programProofs_right : ∀ e ∈ programProofs, reasoning.shows rules limitAt e = true :=
  Reasoning.shown_of_portions 4 43 (by decide +kernel) programPortions

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
