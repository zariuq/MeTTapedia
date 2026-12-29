module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
import all Init.Data.Repr

/-!
# Proofs of the inferences about computation and conversion

The inferences of `LeanComputation.module` by which terms are computed step by step and compared.

Each entry has the name of an inference and its proof, as `CodedDerivations.ProofTexts` says it. The proofs are the
output of a search. Nothing depends on how they were found: the kernel of Lean checks every step
(`computationProofs_right`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

/-- The proofs of the inferences about computation and conversion, each with the place of its inference. -/
noncomputable def computationProofs : List (Nat × Reasoning.Proof) := read_proofs% ["
TypeOfNumber: (DefType (Number #0))
TypeOfEncoding: (DefType (Encoding #0))
TypeOfText: (DefType (Sequence #0))
NearCharacters: (DefNear (Trans 1= 2 (LiteralValue 0= FromShape (first #0 (cases 3 #4)) EarlierRepresentation)
 (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6 #7)))))))))
NearLiteral: (DefNear (first #0 (cases 1 #2)))
OpeningFunction: DefOpening
OpeningField: DefOpening
OpeningOther: DefOpening
CallsConstant: DefCalls
CallsApplication: DefCalls
IdleType: DefIdle
IdleConstructor: DefIdle
IdleApplication: DefIdle
StaysConstant: DefStays
StaysCall: DefStays
StaysIdle: DefStays
StaysFunction: DefStays
StaysProduct: DefStays
StaysSort: DefStays
StaysLiteral: DefStays
NearProjection: (DefNear (Trans 1= 2 (first #1 (cases 4 #5)) (Symm (first #3 (cases 4 (#5 (Symm (first #2 (cases 7
 #8)))))))))
NearCall: (DefNear (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #1 (cases 2 #4)) (cases 2 (#3 (first #1
 (cases 5 #6))))) (first #1 (cases 2 #5))))
OpenedAssumed: (DefOpened (Trans 1= 2 (first #2 (cases 3 (#4 (first #1 (cases 6 #7))))) (Symm (Symm (first #0 (cases 3
 #4))))))
Helper: (DefHelper #1)
Comparison: (DefComparison #1)
EqualityTest: (DefEquality #1)
Element: (DefElement (first #1 (cases 2 (#3 (first #0 (cases 5 #6))))))
RepeatedTranslation: DefDoublingStep
Translate: (DefTranslated (IteratedTranslation 0= 3 2= 8 3= 5 4= 6 5= 7 8= 9 9= 10 10= 11 11= 15
 #1 (first #8 (cases 13 #14)) (first #6 (cases 13 #14))
 (first #4 (cases 13 (#14 (first #2 (cases 16 #17)))))
 (first #5 (cases 13 (#14 (first #3 (cases 16 #17)))))
 (first (#9 (DefDeclared (Var #13))) (cases 14 #15))
 (first (#10 (DefDeclared (Var #13)) (DefDeclared (Var #14))) (cases 15 #16))
 #11 #12))
OpenedTranslation: (DefOpened (first #0 (cases 1 #2)))
OpenedResidue: (DefOpened (Trans 1= (app (app (Const (Declared 0)) (app (app (Const (Declared 1)) (lit (Number 6 8)))
 (lit (Number 6 9)))) (lit (Number 6 7))) (first #15 (cases 20 (#21 (App 4= 11 5= 11 (App 4= 11 5= (pi 11 11) (first
 #17 (cases 23 (#24 (first #16 (cases 26 #27))))) (Trans 1= (app (app (Const (Declared 1)) 4) 5) (first #6 (cases 23
 (#24 (first #5 (cases 26 #27))))) (App 4= 11 5= 11 (App 4= 11 5= (pi 11 11) (first #19 (cases 23 (#24 (first #18
 (cases 26 #27))))) (first #10 (cases 23 (#24 (first #9 (cases 26 #27)))))) (first #8 (cases 23 (#24 (first #7 (cases
 26 #27)))))))) (first #4 (cases 23 (#24 (first #3 (cases 26 #27))))))))) (first #15 (cases 20 (#21 (ComputesResidue
 #2 #11 #12 #14))))))
OpenedOperation: (DefOpened (Trans 1= (app (app (Const (Declared 0)) (lit (Number 3 5))) (lit (Number 3 6))) (first #9
 (cases 12 (#13 (App 4= 7 5= 15 (App 4= 7 5= (pi 7 15) (first #11 (cases 15 (#16 (first #10 (cases 18 #19))))) (first
 #5 (cases 15 (#16 (first #2 (cases 18 #19)))))) (first #6 (cases 15 (#16 (first #1 (cases 18 #19))))))))) (Symm
 (first #9 (cases 12 (#13 (Symm (first #8 (cases 15 (#16 #3))))))))))
OutcomeNumber: (DefOutcome (Computes #1 #2 #0))
OutcomeEqual: (DefOutcome (IsEqual #0))
OutcomeLess: (DefOutcome (IsLess #1 (first #0 (cases 2 #3))))
OutcomeGreater: (DefOutcome (IsGreater #1 (first #0 (cases 2 #3))))
OutcomeAtMost: (DefOutcome (IsAtMost 4= 3 #1 (first #0 (cases 2 #4))))
OutcomeAbove: (DefOutcome (IsNotAtMost #1 (first #0 (cases 2 #3))))
OpenedZero: (DefOpened (Symm (NumberZero #0)))
OpenedSuccessor: (DefOpened (Trans 1= (app (Const (ConstructorOf (Member 5 First) (Next First))) (lit (Number 5 8)))
 (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #2 (cases 8 #10)) (cases 8 (#9 (first #0 (cases 11 #12)))))
 (first #5 (cases 8 (#9 (first #4 (cases 11 #12)))))) (Symm (first #7 (cases 8 (#9 (NumberNext #1 (first #6 (cases 11
 #12)))))))))
SuitsFunction: (DefSuits (Lam 2= 3 (first #0 (cases 2 #3)) (first (#1 (DefDeclared (Var #2))) (cases 3 #4)))
 (LambdasFunction (DefAgree #2 #2) (#1 (DefDeclared #2))))
SuitsPlain: (DefSuits (first #2 (cases 3 (#4 (first #1 (cases 6 #7))))) LambdasNone)
PlainStuck: DefNonfunction
PlainValued: DefNonfunction
PlainProduct: DefNonfunction
PlainSort: DefNonfunction
PlainLiteral: DefNonfunction
PreparedFunction: (DefPrepared (Lam 2= 4 (first #0 (cases 2 #3)) (first (#1 (DefDeclared (Var #2))) (cases 3 #4)))
 (DefSuits (Lam 2= 4 (first #0 (cases 2 #3)) (Trans 1= (1 6) (Symm (first (#1 (DefDeclared (Var #2))) (cases 3 #4)))
 (Symm (Symm (first (#1 (DefDeclared (Var #2))) (cases 3 #4)))))) (LambdasFunction (DefAgree #2 #2) (first (#1
 (DefDeclared #2)) (cases 3 #5)))))
PreparedDomain: (DefPrepared (Conv 0= (pi 0 (4 x0)) 2= (imax 5 6) (Pi (first #0 (cases 3 #4)) (first (#2 (DefDeclared
 (Var #3))) (cases 4 #5))) (Lam 2= 5 (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #0 (cases 3 #4)))) (first (#1
 (DefDeclared (Var #3))) (cases 4 #5)))) (DefSuits (Conv 0= (pi 0 (4 x0)) 2= (imax 5 6) (Pi (first #0 (cases 3 #4))
 (first (#2 (DefDeclared (Var #3))) (cases 4 #5))) (Lam 2= 5 (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #0
 (cases 3 #4)))) (Trans 1= (2 8) (Symm (first (#1 (DefDeclared (Var #3))) (cases 4 #5))) (Symm (Symm (first (#1
 (DefDeclared (Var #3))) (cases 4 #5))))))) (LambdasFunction (DefAgree (Conv 2= 5 (first #0 (cases 4 #5)) #3) (Conv 2=
 5 (Symm (first #0 (cases 4 #5))) #3)) (first (#1 (DefDeclared #3)) (cases 4 #6)))))
PreparedHidden: (DefPrepared (Conv 0= (pi 3 (4 x0)) 2= 5 (Symm (first #1 (cases 3 #4))) (first #2 (cases 3 #4)))
 (DefSuits (Conv 0= (pi 3 (4 x0)) 2= 5 (Symm (first #1 (cases 3 #4))) (Trans 1= (lam 0 (1 x0)) (Symm (first #2 (cases
 3 #4))) (Symm (Symm (first #2 (cases 3 #4)))))) LambdasNone))
PreparedCall: (DefPrepared (first #4 (cases 6 (#7 (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5 x0) (first #1
 (cases 9 #10)) (first (agree 2 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next First)) (first (suits (lam 2 (3
 x0)) (pi 4 (5 x0)) (Next First)) (first #1 (cases 9 #11)) (cases 9 #11)) (cases 9 #10)) (cases 9 (#10 (first #3
 (cases 12 (#13 (first #2 (cases 15 #16))))))))) (Beta 2= (5 x0) (first (suits (3 10) (5 10) First) (first (lambdas
 (lam 2 (3 x0)) (pi 4 (5 x0)) (Next First)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next First)) (first #1 (cases
 10 #12)) (cases 10 #12)) (cases 10 (#12 (Var #9)))) (cases 10 #11)) (first #3 (cases 9 (#10 (first #2 (cases 12
 #13)))))))))) (DefSuits (first #4 (cases 6 (#7 (first (suits (3 1) (5 1) First) (first (lambdas (lam 2 (3 x0)) (pi 4
 (5 x0)) (Next First)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next First)) (first #1 (cases 9 #11)) (cases 9
 #11)) (cases 9 (#11 (first #3 (cases 12 (#13 (first #2 (cases 15 #16)))))))) (cases 9 #10))))) LambdasNone))
PreparedRedex: (DefPrepared (Trans 1= (3 1) (first #4 (cases 6 (#7 (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5
 x0) (first #1 (cases 9 #10)) (first (agree 2 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first (suits
 (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first #1 (cases 9 #11)) (cases 9 #11)) (cases 9 #10)) (cases 9 (#10 (first #3
 (cases 12 (#13 (first #2 (cases 15 #16))))))))) (Beta 2= (5 x0) (first (suits (3 13) (5 13) 9) (first (lambdas (lam 2
 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first #1 (cases 10 #12)) (cases
 10 #12)) (cases 10 (#12 (Var #9)))) (cases 10 #11)) (first #3 (cases 9 (#10 (first #2 (cases 12 #13)))))))))) (Symm
 (Symm (first #5 (cases 6 #7))))) (first #5 (cases 6 #8)))
PreparedLet: (DefPrepared (Trans 1= (2 0) (Zeta 3= 5 (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))) (Trans 1= (3 8)
 (first (#3 (DefValued (VarZeta #4))) (cases 6 #7)) (Symm (first (#3 (DefValued (VarZeta #4))) (cases 6 #7))))) (Symm
 (Symm (first (prepared (2 0) 5 7 (3 0)) (#3 (DefValued (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))))) (cases 4
 #5))))) (first (prepared (2 0) 5 7 (3 0)) (#3 (DefValued (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))))) (cases 4
 #6)))
PreparedPlain: (DefPrepared (first #2 (cases 3 (#4 (first #1 (cases 6 #7))))) (DefSuits (first #2 (cases 3 (#4 (first
 #1 (cases 6 #7))))) LambdasNone))
WrittenFunction: DefWritten
WrittenApplication: DefWritten
ReadyDefinition: (DefReady (TellsHere (Trans (Unfold #1) (Symm (Symm (first #0 (cases 2 #3))))) (first #0 (cases 2
 #4))))
ReadyLevels: (DefReady (TellsAtLevels (first (#0 (AssumedParameter #2)) (cases 3 (#4 (Level #1 #2))))))
TellsDeclared: (first #1 (cases 2 (#3 #0)))
TellsLevel: (first #0 (cases 2 (#3 (FactEqual #1 #1 (LowerParameter (FactParameter #1) WithinZero (WithinItself #4))
 (LowerParameter (FactParameter #1) WithinZero (WithinItself #4))))))
FunctionConstant: (DefFunction (first #0 (cases 1 #2)) (first #0 (cases 1 #3)))
FunctionItself: (DefFunction (first #1 (cases 2 #3)) (first #1 (cases 2 #4)))
FunctionArgument: (DefFunction (Trans 1= (app (lam 2 (3 x0)) 1) (first #4 (cases 5 (#6 (App 4= 4 5= (5 x0) (first #0
 (cases 8 #9)) (first (agree 2 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first (suits (lam 2
 (3 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first #0 (cases 8 #10)) (cases 8 #10)) (cases 8 #9)) (cases 8 (#9 (first #2
 (cases 11 (#12 (first #1 (cases 14 #15)))))))))))) (Trans 1= (3 1) (first #4 (cases 5 (#6 (Beta 2= (5 x0) (first
 (suits (3 15) (5 15) (Next 11)) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first (suits (lam 2
 (3 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first #0 (cases 9 #11)) (cases 9 #11)) (cases 9 (#11 (Var #8)))) (cases 9
 #10)) (first #2 (cases 8 (#9 (first #1 (cases 11 #12))))))))) (first #4 (cases 5 (#6 (first #3 (cases 8 (#9 (first
 (suits (3 1) (5 1) (Next 11)) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first (suits (lam 2 (3
 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first #0 (cases 11 #13)) (cases 11 #13)) (cases 11 (#13 (first #2 (cases 14
 (#15 (first #1 (cases 17 #18)))))))) (cases 11 #12)))))))))) (first #3 (cases 5 (#7 (first #4 (cases 8 (#10 (first
 (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next (Next 11))) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next (Next 11)))
 (first #0 (cases 11 #13)) (cases 11 #13)) (cases 11 (#13 (first #2 (cases 14 (#15 (first #1 (cases 17
 #18)))))))))))))))
NearRedexStays: (DefNear (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5 x0) (first #0 (cases 4 #5)) (first (agree 2
 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first
 #0 (cases 4 #6)) (cases 4 #6)) (cases 4 #5)) (cases 4 (#5 (first #2 (cases 7 (#8 (first #1 (cases 10 #11)))))))))
 (Beta 2= (5 x0) (first (suits (3 8) (5 8) 7) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first (suits
 (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first #0 (cases 5 #7)) (cases 5 #7)) (cases 5 (#7 (Var #4)))) (cases 5 #6))
 (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))))))
NearRedex: (DefNear (Trans 1= (3 1) (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5 x0) (first #0 (cases 5 #6))
 (first (agree 2 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0))
 (Next 9)) (first #0 (cases 5 #7)) (cases 5 #7)) (cases 5 #6)) (cases 5 (#6 (first #2 (cases 8 (#9 (first #1 (cases 11
 #12))))))))) (Beta 2= (5 x0) (first (suits (3 10) (5 10) 9) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9))
 (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first #0 (cases 6 #8)) (cases 6 #8)) (cases 6 (#8 (Var #5))))
 (cases 6 #7)) (first #2 (cases 5 (#6 (first #1 (cases 8 #9))))))) (Symm (first #4 (cases 5 (#6 (Symm (first #3 (cases
 8 #9)))))))))
ExposedArgument: (DefExposed (App 4= 4 5= (5 x0) (first (agree 3 (pi 4 (5 x0))) (first #1 (cases 2 #4)) (cases 2 (#3
 (first #0 (cases 5 #6))))) (first #1 (cases 2 #5))))
ExposedFunction: (DefExposed (first #1 (cases 2 #3)))
NearExposed: (DefNear (Trans 1= (app 2 1) (App 4= 4 5= (5 x0) (first (agree 3 (pi 4 (5 x0))) (first #1 (cases 4 #6))
 (cases 4 (#5 (first #0 (cases 7 #8))))) (first #1 (cases 4 #7))) (Symm (first #3 (cases 4 (#5 (Symm (first #2 (cases
 7 #8)))))))))
OpenedCall: (DefOpened (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5 x0) (first #0 (cases 3 #4)) (first (agree 2 4)
 (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first #0
 (cases 3 #5)) (cases 3 #5)) (cases 3 #4)) (cases 3 (#4 (first #2 (cases 6 (#7 (first #1 (cases 9 #10))))))))) (Beta
 2= (5 x0) (first (suits (3 8) (5 8) 7) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 7)) (first (suits (lam 2 (3
 x0)) (pi 4 (5 x0)) (Next 7)) (first #0 (cases 4 #6)) (cases 4 #6)) (cases 4 (#6 (Var #3)))) (cases 4 #5)) (first #2
 (cases 3 (#4 (first #1 (cases 6 #7))))))))
Unfolded: (DefUnfolded (Trans 1= (3 1) (Trans 1= (app (lam 2 (3 x0)) 1) (App 4= 4 5= (5 x0) (first #0 (cases 5 #6))
 (first (agree 2 4) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first (suits (lam 2 (3 x0)) (pi 4 (5 x0))
 (Next 9)) (first #0 (cases 5 #7)) (cases 5 #7)) (cases 5 #6)) (cases 5 (#6 (first #2 (cases 8 (#9 (first #1 (cases 11
 #12))))))))) (Beta 2= (5 x0) (first (suits (3 10) (5 10) 9) (first (lambdas (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9))
 (first (suits (lam 2 (3 x0)) (pi 4 (5 x0)) (Next 9)) (first #0 (cases 6 #8)) (cases 6 #8)) (cases 6 (#8 (Var #5))))
 (cases 6 #7)) (first #2 (cases 5 (#6 (first #1 (cases 8 #9))))))) (Symm (first #4 (cases 5 (#6 (Symm (first #3 (cases
 8 #9)))))))))
UnfoldedOther: (DefUnfolded (first #0 (cases 1 #2)))
OpenedApplication: (DefOpened (App 4= 4 5= (5 x0) (first (agree 3 (pi 4 (5 x0))) (first #1 (cases 2 #4)) (cases 2 (#3
 (first #0 (cases 5 #6))))) (first #1 (cases 2 #5))))
BuiltZero: (DefBuilt (Trans (first #2 (cases 3 (#4 (first #0 (cases 6 #7))))) (NumberZero #1)))
BuiltNext: (DefBuilt (Trans 1= (lit (Number 1 2)) (first #3 (cases 4 (#5 (first #0 (cases 7 #8))))) (NumberNext #2
 (first #1 (cases 4 #5)))))
BuiltProof: (DefBuilt (first #1 (cases 3 #4)))
BuiltHead: (DefBuilt (first #0 (cases 2 #3)))
FoundLast: (DefFound (first #2 (cases 3 (#4 (first #1 (cases 6 #7))))))
FoundBelow: (DefFound (first #1 (cases 2 #3)))
BeginsHere: DefBegins
BeginsBefore: DefBegins
ReachesHere: (DefReaches (first #0 (cases 2 #3)))
ReachesOpened: (DefReaches (Trans 1= 4 (Trans 1= 2 (first #0 (cases 5 #6)) (first #2 (cases 5 (#6 (first #1 (cases 8
 #9)))))) (Symm (first #4 (cases 5 (#6 (Symm (first #3 (cases 8 #9)))))))))
RepetitionByLoop: (Repetition 4= (Const (Declared 4)) 5= 5 6= 6 10= 10 11= 11 12= 12 13= (13 x0) 14= (14 x0 x1 x2) 15=
 (15 x0 x1) 16= (16 x0 x1) 17= (22 x0 x1 x2 x3 x4) #0 (first #1 (cases 15 #16)) (first #2 (cases 15 #16)) (first #4
 (cases 15 #16)) (first (#5 (DefAssumed #15) (DefDeclared (Var #16)) (DefDeclared (Var #17))) (cases 18 #19)) (first
 (#8 (DefAssumed #15) (DefDeclared (Var #16)) (DefDeclared (Var #17))) (cases 18 (#19 (first (#7 (DefAssumed #15)
 (DefDeclared (Var #16)) (DefDeclared (Var #17))) (cases 21 #22))))) (first (#10 (DefAssumed #15) (DefDeclared (Var
 #16)) (DefDeclared (Var #17))) (cases 18 (#19 (first (#9 (DefAssumed #15) (DefDeclared (Var #16)) (DefDeclared (Var
 #17))) (cases 21 #22))))) (first (#11 (DefAssumed #15) (DefDeclared (Var #16)) (DefDeclared (Var #17))) (cases 18
 #19)) (first (#12 (DefAssumed #15) (DefDeclared (Var #16)) (DefDeclared (Var #17)) (DefDeclared (Var #18))
 (DefDeclared (Var #19)) (DefDeclared (Var #20))) (cases 21 #22)) (first (#13 (DefAssumed #15) (DefDeclared (Var #16))
 (DefDeclared (Var #17)) (DefDeclared (Var #18)) (DefDeclared (Var #19)) (DefDeclared (Var #20))) (cases 21 #22))
 (first (#14 (DefAssumed #15) (DefDeclared (Var #16)) (DefDeclared (Var #17)) (DefDeclared (Var #18)) (DefDeclared
 (Var #19)) (DefDeclared (Var #20))) (cases 21 #22)))
Loop: (DefLoop (Rounds 3= 4 7= 8 8= 9 9= 10 10= (12 x0 6) 12= (14 x0 x1) #0 (first #2 (cases 10 #11)) (Trans 1= (lam 5
 (lam 5 (lam 5 (lam (16 x2 x1 6) (app (app (app 11 x3) (13 x2 x1)) x0))))) (first #5 (cases 10 #11)) (Symm (first #5
 (cases 10 #11)))) (Symm (Symm (first (#6 (DefAssumed #10) (DefDeclared (Var #11))) (cases 12 #13)))) (first (#8
 (DefDeclared (Var #10)) (DefDeclared (Var #11))) (cases 12 (#13 (first (#7 (DefDeclared (Var #10)) (DefDeclared (Var
 #11))) (cases 15 #16))))) (first (#9 (DefDeclared (Var #10)) (DefDeclared (Var #11))) (cases 12 #13))))
EuclidByLoop: (Euclid 2= 2 3= 3 7= (7 x0 x1) 8= (8 x0 x1 x2 x3) #0 (first #1 (cases 6 #7)) (first #2 (cases 6 #7))
 (first (#3 (DefDeclared (Var #6)) (DefDeclared (Var #7)) (DefDeclared (Var #8))) (cases 9 #10)) (first (#4
 (DefDeclared (Var #6)) (DefDeclared (Var #7)) (DefDeclared (Var #8)) (DefDeclared (Var #9))) (cases 10 #11)) (first
 (#5 (DefDeclared (Var #6)) (DefDeclared (Var #7)) (DefDeclared (Var #8)) (DefDeclared (Var #9))) (cases 10 #11)))
ReplacedHere: DefReplaced
ReplacedFunction: DefReplaced
ReplacedArgument: DefReplaced
DecisionHere: DefDecision
DecisionOpened: DefDecision
ChoiceOfLoop: DefChoice
HalvesByLoop: (Halves 2= 2 3= 6 4= 7 5= 8 6= 9 7= 4 8= 5 18= 20 21= (24 x0 x1) 22= (25 x0) 23= (26 x0) 24= (30 x0 x1
 x2 x3) 25= (32 x0 x1 x2 x3) #0 (first #1 (cases 28 #29)) (first #3 (cases 28 #29)) (first #4 (cases 28 #29)) (first
 #5 (cases 28 #29)) (first #7 (cases 28 #29)) (first #9 (cases 28 #29)) #10 (first #11 (cases 28 #29)) #12 (first #13
 (cases 28 #29)) #14 (first #15 (cases 28 #29)) (Symm (Symm (first (#16 (DefDeclared (Var #28))) (cases 29 #30))))
 (Symm (Symm (first (#17 (DefDeclared (Var #28))) (cases 29 #30)))) (first (#18 (DefDeclared (Var #28)) (DefDeclared
 (Var #29))) (cases 30 #31)) (first (#19 (DefDeclared (Var #28)) (DefDeclared (Var #29))) (cases 30 #31)) (first (#20
 (DefDeclared (Var #28)) (DefDeclared (Var #29)) (DefDeclared (Var #30))) (cases 31 #32)) (first (#21 (DefDeclared
 (Var #28)) (DefDeclared (Var #29)) (DefDeclared (Var #30))) (cases 31 #32)) (first (#25 (DefDeclared (Var #28))
 (DefDeclared (Var #29)) (DefDeclared (Var #30)) (DefDeclared (Var #31))) (cases 32 (#33 (first (#24 (DefDeclared (Var
 #28)) (DefDeclared (Var #29)) (DefDeclared (Var #30)) (DefDeclared (Var #31))) (cases 35 #36))))) (Symm (Symm (first
 (#26 (DefDeclared (Var #28)) (DefDeclared (Var #29)) (DefDeclared (Var #30)) (DefDeclared (Var #31))) (cases 32
 #33)))) (first (#27 (DefDeclared (Var #28)) (DefDeclared (Var #29)) (DefDeclared (Var #30)) (DefDeclared (Var #31)))
 (cases 32 #33)))
TextsWithSample: (DeclareTexts 6= 6 7= 7 14= 15 #0 (first #3 (cases 13 (#14 (first #1 (cases 16 #17))))) (first #4
 (cases 13 #14)) (first #6 (cases 13 (#14 (first #5 (cases 16 #17))))) (first (#7 (DefDeclared (Var #13))) (cases 14
 #15)) (first #9 (cases 13 (#14 (first #8 (cases 16 #17))))) (first #12 (cases 13 (#14 (first #11 (cases 16 #17))))))
EncodingWithSample: (DeclareEncoding 12= 12 #0 (first (#1 (DefDeclared (Var #7))) (cases 8 #9)) (first #3 (cases 7 (#8
 (first #2 (cases 10 #11))))) (first #6 (cases 7 (#8 (first #5 (cases 10 #11))))))
RenderedEncoding: (DefRendered (EncodingRepresentation #0 (first #3 (cases 4 (#5 (first #2 (cases 7 #8)))))))
RenderedText: (DefRendered (SequenceRepresentation #0 #1 (first #4 (cases 5 (#6 (first #3 (cases 8 #9)))))))
OpenedData: (DefOpened (LiteralData 1= 3 (first #2 (cases 4 (#5 (first #0 (cases 7 #8))))) (first #1 (cases 4 #5))
 #3))
BuiltLiteral: (DefBuilt (Trans 1= 5 (Trans 1= 2 (first #0 (cases 6 #7)) (first #3 (cases 6 (#7 (LiteralValue (first #1
 (cases 9 #10)) #2))))) (Symm (first #5 (cases 6 (#7 (Symm (first #4 (cases 9 #10)))))))))
Natural: (DefNatural #0 (FactSuccessor #0))
NeutralNext: (DefNeutral (Trans 1= (app 5 (lit (Number 0 2))) (NumberNext 4= 4 (first #1 (cases 3 #4)) (first #0
 (cases 3 #4))) (App 4= 3 5= 3 (FactSuccessor 0= 0 2= 4 (first #1 (cases 3 #4))) (first #2 (cases 3 #4)))))
NextNeutral: (DefNeutral (Trans 1= (app 5 (lit (Number 0 2))) (App 4= 3 5= 3 (FactSuccessor 0= 0 2= 4 (first #1 (cases
 3 #4))) (first #2 (cases 3 #4))) (Symm (NumberNext 4= 4 (first #1 (cases 3 #4)) (first #0 (cases 3 #4))))))
NeutralZero: (DefNeutral (NumberZero #0))
ZeroNeutral: (DefNeutral (Symm (NumberZero #0)))
TypeOfField: (DefType (FieldOf (Conv 0= 4 2= 8 (first #1 (cases 3 #4)) (first #0 (cases 3 #4))) #2))
ConstructedHere: DefConstructed
ConstructedBefore: DefConstructed
NearPart: (DefNear (Trans 1= 10 (first #8 (cases 11 (#12 (Trans (Symm (FieldOf (Conv 0= 7 2= 14 (first #5 (cases 14
 #15)) (first #4 (cases 14 (#15 (Symm (first #0 (cases 17 #18))))))) #6)) (FieldComputation (Conv 0= 7 2= 14 (first
 #5 (cases 14 #15)) (first #4 (cases 14 (#15 (Trans 1= 3 (Symm (first #0 (cases 17 #18))) (Symm (Symm (first #0
 (cases 17 #18))))))))) #6 #7))))) (Symm (first #10 (cases 11 (#12 (Symm (first #9 (cases 14 #15)))))))))
NearField: (DefNear (first #0 (cases 1 #2)))
OpenedPart: (DefOpened (first #8 (cases 11 (#12 (Trans (Symm (FieldOf (Conv 0= 7 2= 13 (first #5 (cases 14 #15))
 (first #4 (cases 14 (#15 (Symm (first #0 (cases 17 #18))))))) #6)) (FieldComputation (Conv 0= 7 2= 13 (first #5
 (cases 14 #15)) (first #4 (cases 14 (#15 (Trans 1= 3 (Symm (first #0 (cases 17 #18))) (Symm (Symm (first #0 (cases
 17 #18))))))))) #6 #7))))))
CloserBuilt: (DefCloser (first #2 (cases 5 #6)) (first #4 (cases 5 (#6 (first #3 (cases 8 #9))))))
CloserSame: (DefCloser (Trans 1= 1 (first #0 (cases 1 #2)) (Symm (first #0 (cases 1 #2)))) (Symm (first #0 (cases 1
 #2))))
CloserFirst: (DefCloser (Trans 1= 4 (first #3 (cases 6 #7)) (Symm (first #5 (cases 6 (#7 (Symm (first #4 (cases 9
 #10)))))))) (first #5 (cases 6 (#7 (first #4 (cases 9 #11))))))
CloserSecond: (DefCloser (first #5 (cases 6 (#7 (first #4 (cases 9 #10))))) (Trans 1= 4 (first #3 (cases 6 #7)) (Symm
 (first #5 (cases 6 (#7 (Symm (first #4 (cases 9 #11)))))))))
CloserBoth: (DefCloser (Trans 1= 3 (first #3 (cases 8 #9)) (Symm (first #6 (cases 8 (#9 (Symm (first #5 (cases 11
 #12)))))))) (Trans 1= 4 (first #6 (cases 8 (#9 (first #7 (cases 11 (#13 (first #4 (cases 14 #15)))))))) (Symm (first
 #6 (cases 8 (#9 (Symm (first #5 (cases 11 #13)))))))))
NeutralField: (DefNeutral (FieldOf (Trans 1= 7 (Trans 1= 5 (Conv 0= 10 2= 14 (first #5 (cases 7 #8)) (first #3
 (cases 7 (#8 (first #0 (cases 10 #11)))))) (Conv 0= 10 2= 14 (first #5 (cases 7 #8)) (first #2 (cases 7 #8))))
 (Symm (Trans 1= 6 (Conv 0= 10 2= 14 (first #5 (cases 7 #8)) (first #4 (cases 7 (#8 (first #1 (cases 10 #11))))))
 (Conv 0= 10 2= 14 (first #5 (cases 7 #8)) (first #2 (cases 7 #9)))))) #6))
RankOfField: DefRank
RankOfApplication: DefRank
RankOfOther: DefRank
AtData: (DefDiffer (Trans 1= 4 (Trans 1= 3 (first #0 (cases 2 (#3 GrantedAsked))) (first #1 (cases 2 (#3 (Trans 1= 1
 (Symm (first #0 (cases 4 (#6 GrantedAsked)))) (Symm (Symm (first #0 (cases 4 (#6 GrantedAsked)))))) (Trans 1= 0 (Symm
 (first #0 (cases 4 (#5 GrantedAsked)))) (Symm (Symm (first #0 (cases 4 (#5 GrantedAsked)))))) (first #0 (cases 4 (#8
 GrantedAsked))) (first #0 (cases 4 (#7 GrantedAsked))))))) (Symm (first #0 (cases 2 (#4 GrantedAsked))))))
AtMet: (DefDiffer (first #0 (cases 1 #2)))
AtOther: (DefDiffer (first #1 (cases 2 #3)))
AtConstructor: (DefDiffer (Trans (Trans 1= 7 (first #4 (cases 10 (#11 (first #2 (cases 13 #14))))) (first #9 (cases 10
 (#11 (first #8 (cases 13 #14)))))) (Symm (Symm (Extensionality (first #6 (cases 10 (#11 (first #5 (cases 13 #14)))))
 #1 #7)))))
BesideConstructor: (DefDiffer (Trans 1= 8 (Trans (Symm (Extensionality (first #6 (cases 10 (#11 (first #5 (cases 13
 #14))))) #1 #7)) (first #9 (cases 10 (#11 (first #8 (cases 13 #14)))))) (Symm (first #4 (cases 10 (#11 (first #2
 (cases 13 #14))))))))
TurnStart: (DefTurnStart 2= 2 4= 4 5= 5 6= 6 8= 8 #0 #1 #2)
TurnArgument: (DefTurnArgument 2= 2 3= (3 x0) 4= (4 x0) #0)
TurnIndex: (DefTurnIndex 4= 4 5= (5 x0) #0)
EquationStart: (DefEquation (Computation #0 #1 #2 #3 #4) #5 #6)
EquationArgument: (DefEquation (Trans 1= (app (lam 3 (4 x0)) 1) (Symm (Beta 2= (6 x0) (first (suits (4 9) (6 9) 8)
 (first (lambdas (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8)) (first (suits (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8)) (first #0
 (cases 4 #6)) (cases 4 #6)) (cases 4 (#6 (Var #3)))) (cases 4 #5)) (first #2 (cases 3 (#4 (first #1 (cases 6
 #7))))))) (Trans 1= (app (lam 3 (5 x0)) 1) (App 4= 3 5= (6 x0) (first #0 (cases 3 #4)) (first #2 (cases 3 (#4 (first
 #1 (cases 6 #7)))))) (Beta 2= (6 x0) (first (suits (5 9) (6 9) 8) (first (lambdas (lam 3 (5 x0)) (pi 3 (6 x0)) (Next
 8)) (first (suits (lam 3 (5 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases 4 #7)) (cases 4 #6)) (cases 4 (#6 (Var
 #3)))) (cases 4 #5)) (first #2 (cases 3 (#4 (first #1 (cases 6 #7)))))))) (first (lambdas (lam 3 (4 x0)) (pi 3 (6
 x0)) (Next 8)) (first (suits (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases 3 #5)) (cases 3 #5)) (cases 3
 (#5 (first #2 (cases 6 (#7 (first #1 (cases 9 #10)))))))) (first (lambdas (lam 3 (5 x0)) (pi 3 (6 x0)) (Next 8))
 (first (suits (lam 3 (5 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases 3 #6)) (cases 3 #5)) (cases 3 (#5 (first #2
 (cases 6 (#7 (first #1 (cases 9 #10)))))))))
MadeStart: (MadeBlock #0)
MadeParameter: (MadeArgument #0)
FilledStart: (DefFilled (first #1 (cases 2 #3)) (first #1 (cases 2 #4)) (first #1 (cases 2 #5)))
FilledField: (DefFilled (Trans 1= (app (lam 3 (4 x0)) 1) (Symm (Beta 2= (6 x0) (first (suits (4 9) (6 9) 8) (first
 (lambdas (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8)) (first (suits (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases
 4 #6)) (cases 4 #6)) (cases 4 (#6 (Var #3)))) (cases 4 #5)) (first #2 (cases 3 (#4 (first #1 (cases 6 #7)))))))
 (Trans 1= (app (lam 3 (5 x0)) 1) (App 4= 3 5= (6 x0) (first #0 (cases 3 #4)) (first #2 (cases 3 (#4 (first #1 (cases
 6 #7)))))) (Beta 2= (6 x0) (first (suits (5 9) (6 9) 8) (first (lambdas (lam 3 (5 x0)) (pi 3 (6 x0)) (Next 8)) (first
 (suits (lam 3 (5 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases 4 #7)) (cases 4 #6)) (cases 4 (#6 (Var #3)))) (cases 4
 #5)) (first #2 (cases 3 (#4 (first #1 (cases 6 #7)))))))) (first (lambdas (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8))
 (first (suits (lam 3 (4 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases 3 #5)) (cases 3 #5)) (cases 3 (#5 (first #2
 (cases 6 (#7 (first #1 (cases 9 #10)))))))) (first (lambdas (lam 3 (5 x0)) (pi 3 (6 x0)) (Next 8)) (first (suits (lam
 3 (5 x0)) (pi 3 (6 x0)) (Next 8)) (first #0 (cases 3 #6)) (cases 3 #5)) (cases 3 (#5 (first #2 (cases 6 (#7 (first #1
 (cases 9 #10)))))))))
FamilyStart: DefFamily
FamilyIndex: DefFamily
NonzeroSuccessor: DefCanBeData
NonzeroVariable: DefCanBeData
NonzeroFirst: DefCanBeData
NonzeroSecond: DefCanBeData
NonzeroBody: DefCanBeData
InspectEarlier: DefInspect
InspectConstructor: DefInspect
InspectData: DefInspect
IndexLast: DefIndexAt
IndexBefore: DefIndexAt
IndexUnder: DefIndexAt
FromIndex: DefFromIndices
FromEnd: DefFromIndices
EarlierAtLevel: DefEarlierProof
ProposalHere: DefProposal
ProposalAt: DefProposal
SuggestedHere: (DefSuggestedMaker DefCandidate)
SuggestedEarlier: (DefSuggestedMaker DefCandidate)
CandidateFromPremise: DefCandidate
CandidateEarlier: DefCandidate
CandidateExposed: DefCandidate
CandidateIndices: DefCandidate
CandidateClass: DefCandidate
ByProof: (DefByProof (ProofIrrel (Conv 0= (sort 4) 2= (succ 4) (SortEq (first #2 (cases 6 #7))) (Trans 1= 2 (Symm
 (first #1 (cases 6 #7))) (Symm (Symm (first #1 (cases 6 #7)))))) (Conv 0= 2 2= 4 (first #1 (cases 6 #7)) (first #0
 (cases 6 #7))) (first #5 (cases 6 (#7 (first #4 (cases 9 #10)))))))
ClassByProof: (DefClassHead (first #0 (cases 1 #2)))
ClassByHead: (DefClassHead (first #0 (cases 1 #2)))
ShownByK: (DefShown (ProofIrrel (Conv 0= (sort 4) 2= (succ 4) (SortEq (first #4 (cases 8 #9))) (Trans 1= 2 (Symm
 (first #1 (cases 8 #9))) (Symm (Symm (first #1 (cases 8 #9)))))) (Conv 0= 2 2= 4 (first #1 (cases 8 #9)) (first #0
 (cases 8 #9))) (first #6 (cases 8 (#9 (first #5 (cases 11 #12)))))) (first #7 (cases 8 #9)))
ShownByProof: (DefShown (first #0 (cases 2 #3)) (first #1 (cases 2 #3)))
ShownByHead: (DefShown (first #1 (cases 3 #4)) (first #2 (cases 3 #4)))
ShownByEta: (DefShown (Symm (Extensionality (Conv 0= 2 2= 4 (first #1 (cases 5 #6)) (first #0 (cases 5 #6))) #2 #3))
 (first #4 (cases 5 #6)))
NearRecursor: (DefNear (Trans 1= (app 5 11) (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #2 (cases 10
 #12)) (cases 10 (#11 (first #0 (cases 13 #14))))) (first #4 (cases 10 (#11 (first #3 (cases 13 #14)))))) (Symm (Trans
 1= 13 (Trans 1= 14 (first #9 (cases 10 (#11 (Symm (first #8 (cases 13 #14)))))) (first #7 (cases 10 (#11 (Symm (first
 #3 (cases 13 #15))))))) (first #6 (cases 10 (#11 (first #5 (cases 13 #14)))))))))
NearLift: (DefNear (Trans 1= (app (app (app (app (app (app (Const (Recursor (Member 5 First) 6)) 7) 8) 9) 10) 11) (app
 (app (app (Const (ConstructorOf (Member 5 First) First)) 7) 8) 17)) (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4
 x0))) (first #2 (cases 13 #15)) (cases 13 (#14 (first #0 (cases 16 #17))))) (Trans 1= (app (app (app (Const
 (ConstructorOf (Member 14 First) First)) 15) 16) 17) (first #5 (cases 13 (#14 (first #4 (cases 16 #17))))) (Symm
 (first #9 (cases 13 (#14 (Symm (first #8 (cases 16 #17))))))))) (Trans 1= (app 10 17) (first #10 (cases 13 (#14
 (LiftOfClass #1 (first #7 (cases 16 (#17 (first #6 (cases 19 #20))))) (Conv 0= 2 2= 23 (first #3 (cases 16 #17))
 (Trans 1= 0 (Symm (first #0 (cases 16 #17))) (Symm (Symm (first #0 (cases 16 #17)))))))))) (first #10 (cases 13 (#14
 (first #12 (cases 16 (#17 (first #11 (cases 19 #20)))))))))))
NearApplication: (DefNear (App 4= 4 5= (5 x0) (first (agree 3 (pi 4 (5 x0))) (first #2 (cases 3 #5)) (cases 3 (#4
 (first #0 (cases 6 #7))))) (first #2 (cases 3 #6))))
"]

/-- Whether the entries of one portion prove the inferences that they name. -/
noncomputable def computationPortion (k : Nat) : Bool := showsPortion computationProofs 6 k

kernel_checks computationPortions : computationPortion below 28

/-- **Every entry proves the inference that it names.** -/
theorem computationProofs_right : ∀ e ∈ computationProofs, reasoning.shows rules limitAt e = true :=
  Reasoning.shown_of_portions 6 28 (by decide +kernel) computationPortions

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
