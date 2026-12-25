module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
import all Init.Data.Repr

/-!
# Proofs of the inferences about digits, universe levels and types

The inferences of `LeanComputation.module` about numbers in digits, about universe levels, and about the types of terms.

Each entry has the name of an inference and its proof, as `CodedDerivations.ProofTexts` says it. The proofs are the
output of a search. Nothing depends on how they were found: the kernel of Lean checks every step
(`typingProofs_right`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

/-- The proofs of the inferences about digits, universe levels and types, each with the place of its inference. -/
noncomputable def typingProofs : List (Nat × Reasoning.Proof) := read_proofs% ["
FollowingZero: (DefFollowing NextZero)
FollowingEven: (DefFollowing NextEven)
FollowingOdd: (DefFollowing (NextOdd (first #0 (cases 1 #2))))
PreviousOne: (DefPrevious NextZero)
PreviousOddEven: (DefPrevious NextEven)
PreviousOddOdd: (DefPrevious NextEven)
PreviousEven: (DefPrevious (NextOdd (first #0 (cases 1 #2))))
DoubledZero: (DefDoubled FollowsZero)
DoubledEven: (DefDoubled FollowsEven)
DoubledOdd: (DefDoubled FollowsOdd)
PositiveEven: DefPositive
PositiveOdd: DefPositive
DifferenceNone: (DefDifference SumZero ZeroSum)
DifferenceSame: (DefDifference ZeroSum SumZero)
DifferenceEven: (DefDifference (SumEvenEven (first #0 (cases 2 #3))) (SumEvenEven (first #0 (cases 2 #4))))
DifferenceOdd: (DefDifference (SumEvenOdd (first #0 (cases 2 #3))) (SumOddEven (first #0 (cases 2 #4))))
DifferenceOddEven: (DefDifference (SumOddEven (first #0 (cases 1 #2))) (SumEvenOdd (first #0 (cases 1 #3))))
DifferenceEvenOdd: (DefDifference (SumOddOdd 2= 3 (first #1 (cases 2 #3)) (first #0 (cases 2 #3))) (SumOddOdd 2= 3
 (first #1 (cases 2 #4)) (first #0 (cases 2 #3))))
Smaller: (DefSmaller (Less 2= 2 3= 3 (first #1 (cases 2 #4)) (first #0 (cases 2 #3))))
ReducedOff: DefReduced
ReducedOn: DefReduced
DividingNone: DefDividing
DividingEven: DefDividing
DividingOdd: DefDividing
DividedByNone: (DefDivided QuotientZero)
Divided: (DefDivided (Quotient #2 #3 (first #4 (cases 5 #6))))
LevelsSame: (DefLevels (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1))
 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1))))
LevelsBoth: (DefLevels (FactEqual #0 #1 #2 #3))
ProductAtZero: (DefProductlevel (FactEqual (LeveledIMax #0 LeveledZero) LeveledZero (LowerAtZero WithinZero)
 (LowerZero WithinZero)))
ProductAtSucc: (DefProductlevel (IMaxSucc (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself
 #2)) (LowerParameter (FactParameter #0) WithinZero (WithinItself #2))) (FactEqual #1 #1 (LowerParameter
 (FactParameter #1) WithinZero (WithinItself #2)) (LowerParameter (FactParameter #1) WithinZero (WithinItself #2)))))
ProductAtMax: (DefProductlevel (FactEqual (LeveledIMax #0 #1) (LeveledIMax #0 #1) (LowerParameter (FactParameter
 (LeveledIMax #0 #1)) WithinZero (WithinItself #2)) (LowerParameter (FactParameter (LeveledIMax #0 #1)) WithinZero
 (WithinItself #2))))
ProductAtIMax: (DefProductlevel (FactEqual (LeveledIMax #0 #1) (LeveledIMax #0 #1) (LowerParameter (FactParameter
 (LeveledIMax #0 #1)) WithinZero (WithinItself #2)) (LowerParameter (FactParameter (LeveledIMax #0 #1)) WithinZero
 (WithinItself #2))))
ProductAtParameter: (DefProductlevel (FactEqual (LeveledIMax #0 (LeveledParameter #1)) (LeveledIMax #0
 (LeveledParameter #1)) (LowerParameter (FactParameter (LeveledIMax #0 (LeveledParameter #1))) WithinZero
 (WithinItself #2)) (LowerParameter (FactParameter (LeveledIMax #0 (LeveledParameter #1))) WithinZero (WithinItself
 #2))))
TypeOfVariable: (DefType (first #0 (cases 1 #2)))
TypeOfValued: (DefType (Trans 1= 1 (first #0 (cases 1 #2)) (Symm (first #0 (cases 1 #2)))))
TypeOfConstant: (DefType (Constant #0 #1))
TypeOfSort: (DefType (SortEq (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1))
 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1)))))
TypeOfLambda: (DefType (Lam 2= 3 (first #0 (cases 2 #3)) (first (#1 (DefDeclared (Var #2))) (cases 3 #4))))
TypeOfProduct: (DefType (Conv 0= (sort (imax 2 3)) 2= (succ (imax 2 3)) (SortEq (first #2 (cases 3 #4))) (Pi (first #0
 (cases 3 #4)) (first (#1 (DefDeclared (Var #3))) (cases 4 #5)))))
TypeOfApplication: (DefType (App 4= 3 5= (4 x0) (first (agree 2 (pi 3 (4 x0))) (first #0 (cases 1 #3)) (cases 1 (#2
 (first #0 (cases 4 #5))))) (first #0 (cases 1 #4))))
TypeOfLet: (DefType (Let 2= 5 7= (4 x0) (first #0 (cases 4 #5)) (first #2 (cases 4 (#5 (first #1 (cases 7 #8)))))
 (first (#3 (DefValued (VarZeta #4))) (cases 6 #7))))
Applies: (DefApplies (first #0 (cases 3 #4)) (DefAgree #3 #3) (first #2 (cases 3 (#4 (first #1 (cases 6 #7))))))
AppliesComputed: (DefApplies (first #0 (cases 5 #6)) (DefAgree (Conv 2= 6 (first #2 (cases 6 #7)) #5) (Conv 2= 6 (Symm
 (first #2 (cases 6 #7))) #5)) (first #4 (cases 5 (#6 (first #3 (cases 8 #9))))))
Sorted: (DefSorted (Conv 0= 1 2= 3 (first #1 (cases 2 #3)) (first #0 (cases 2 #3))))
NearVariable: (DefNear (first #0 (cases 1 #2)))
NearValued: (DefNear (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6
 #7)))))))))
NearSort: (DefNear (first #0 (cases 1 #2)))
NearLambda: (DefNear (first #0 (cases 1 #2)))
NearProduct: (DefNear (first #0 (cases 1 #2)))
NearConstant: (DefNear (Constant #0 #1))
NearLet: (DefNear (Trans 1= (2 0) (Zeta 3= (5 x0) (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))) (Trans 1= (4 7)
 (first (#3 (DefValued (VarZeta #4))) (cases 6 #7)) (Symm (first (#3 (DefValued (VarZeta #4))) (cases 6 #7))))) (Symm
 (Symm (first (near (2 0) (4 0) (5 0)) (#3 (DefValued (first #2 (cases 4 (#5 (first #1 (cases 7 #8))))))) (cases 4
 #5))))))
OpenedConstant: (DefOpened (Unfold #0))
SteppedStays: (DefStepped (first #0 (cases 2 #3)))
Stepped: (DefStepped (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6
 #7)))))))))
FollowedOn: (DefFollowed (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6
 #7)))))))))
FollowedLast: (DefFollowed (first #0 (cases 1 #2)))
HeadOpened: (DefHead (Trans 1= 1 (first #0 (cases 3 #4)) (Symm (first #2 (cases 3 (#4 (Symm (first #1 (cases 6
 #7)))))))))
HeadNear: (DefHead (first #0 (cases 1 #2)))
TypeheadOfSort: (DefTypehead (SortEq (FactEqual #0 #0 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1))
 (LowerParameter (FactParameter #0) WithinZero (WithinItself #1)))))
TypeheadOfProduct: (DefTypehead (first #0 (cases 1 #2)))
TypeheadOfVariable: (DefTypehead (Conv 0= 1 2= 3 (first #1 (cases 2 #3)) (first #0 (cases 2 #3))))
TypeheadOfActive: (DefTypehead (Conv 0= 2 2= 4 (first #2 (cases 3 #4)) (first #1 (cases 3 #4))))
RankOfOperation: DefRank
RankOfConstant: DefRank
RankOfDefinition: DefRank
BeforeHeight: DefBefore
BeforeSettled: DefBefore
BeforeLower: DefBefore
BeforeOperating: DefBefore
HeightOperating: DefBefore
OperatingLower: DefBefore
HeightSettled: DefBefore
OperatingSettled: DefBefore
OpenForemost: DefOpen
OpenHeight: DefOpen
OpenOperating: DefOpen
LateBehind: DefLate
LateOperating: DefLate
SameType: (DefConvertible (first #0 (cases 1 #2)))
AgreeSame: (DefAgree #0 #0)
AgreeConverted: (DefAgree (Conv 2= 2 (first #0 (cases 2 #3)) #1) (Conv 2= 2 (Symm (first #0 (cases 2 #3))) #1))
ComputedTypes: (DefConvertible (Trans 1= 3 (Trans 1= 2 (Conv 0= 4 2= 10 (first #3 (cases 8 #9)) (first #0 (cases 8
 #9))) (Conv 0= (sort 9) 2= (succ 9) (SortEq (LevelSymm (first #6 (cases 8 #9)))) (Conv 0= 6 2= 12 (first #5 (cases 8
 #9)) (first #2 (cases 8 #9))))) (Symm (Conv 0= (sort 9) 2= (succ 9) (SortEq (LevelSymm (first #6 (cases 8 #9))))
 (Conv 0= (sort 8) 2= (succ 8) (SortEq (LevelSymm (first #7 (cases 8 #9)))) (Conv 0= 5 2= 11 (first #4 (cases 8 #9))
 (first #1 (cases 8 #9))))))))
SameTerm: (DefEqual (first #1 (cases 2 (#3 (first #0 (cases 5 #6))))))
ComputedTerms: (DefEqual (Conv 0= 3 2= 4 (Symm (first #0 (cases 2 #3))) (first #1 (cases 2 #3))))
AtSort: (DefDiffer (Conv 0= (sort 3) 2= (succ 3) (SortEq (first #1 (cases 2 #3))) (first #0 (cases 2 #3))))
AtProposition: (DefDiffer (ProofIrrel (Conv 0= (sort 5) 2= (succ 5) (SortEq (first #1 (cases 6 #7))) (first #0 (cases
 6 #7))) (first #3 (cases 6 (#7 (first #2 (cases 9 #10))))) (first #5 (cases 6 (#7 (first #4 (cases 9 #10)))))))
AtLambdas: (DefDiffer (Trans 1= (lam 4 (2 x0)) (Symm (Lam 2= 6 (Symm (first #0 (cases 3 #4))) (Trans 1= (3 8) (first
 (#2 (DefDeclared (Var #3))) (cases 4 #5)) (Symm (first (#2 (DefDeclared (Var #3))) (cases 4 #5)))))) (Lam 2= 7 (Symm
 (first #1 (cases 3 #4))) (first (#2 (DefDeclared (Var #3))) (cases 4 #5)))))
AtFunctions: (DefDiffer (Trans 1= 5 (Trans 1= 4 (first #3 (cases 6 (#7 (first #0 (cases 9 #10))))) (first #5 (cases 6
 (#7 (first #2 (cases 9 #10)))))) (Symm (first #4 (cases 6 (#7 (first #1 (cases 9 #10))))))))
AtProduct: (DefDiffer (Trans 1= (lam 2 (app 1 x0)) (Trans 1= (lam 2 (app 0 x0)) (Symm (Eta (first #1 (cases 6 (#7
 (first #0 (cases 9 #10))))))) (Lam 2= 6 (first #4 (cases 6 #7)) (first (#5 (DefDeclared (Var #6))) (cases 7 #8))))
 (Symm (Symm (Eta (first #3 (cases 6 (#7 (first #2 (cases 9 #10))))))))))
AtUnits: (DefDiffer (first #0 (cases 5 (#6 (first #4 (cases 7 (#8 (first #3 (cases 10 #11))))) (first #2 (cases 7 (#8
 (first #1 (cases 10 #11)))))))))
MeetsParts: (DefMeets (first #0 (cases 1 #2)))
MeetsSorts: (DefMeets (SortEq (first #0 (cases 1 #2))))
MeetsProducts: (DefMeets (Conv 0= (sort (imax 4 5)) 2= (succ (imax 4 5)) (SortEq (first #2 (cases 3 #4))) (Pi (first
 #0 (cases 3 #4)) (first (#1 (DefDeclared (Var #3))) (cases 4 #5)))))
MeetsFirst: (DefMeets (Trans 1= 4 (first #3 (cases 6 #7)) (Symm (first #5 (cases 6 (#7 (Symm (first #4 (cases 9
 #10)))))))))
MeetsSecond: (DefMeets (Trans 1= 4 (first #5 (cases 6 (#7 (first #4 (cases 9 #10))))) (Symm (first #3 (cases 6 #7)))))
MeetsBoth: (DefMeets (Trans 1= 4 (Trans 1= 3 (first #3 (cases 8 #9)) (first #6 (cases 8 (#9 (first #5 (cases 11
 #12)))))) (Symm (first #6 (cases 8 (#9 (first #7 (cases 11 (#13 (first #4 (cases 14 #15)))))))))))
MeetsFirstLate: (DefMeets (Trans 1= 4 (first #3 (cases 6 #7)) (Symm (first #5 (cases 6 (#7 (Symm (first #4 (cases 9
 #10)))))))))
MeetsSecondLate: (DefMeets (Trans 1= 4 (first #5 (cases 6 (#7 (first #4 (cases 9 #10))))) (Symm (first #3 (cases 6
 #7)))))
NeutralSame: (DefNeutral (first #0 (cases 1 #2)))
NeutralConstant: (DefNeutral (Constant #0 #1))
NeutralApplication: (DefNeutral (App 4= 5 5= (6 x0) (Conv 0= 4 2= 7 (first #1 (cases 3 #4)) (first #0 (cases 3 #4)))
 (first #2 (cases 3 #4))))
ActiveValued: DefActive
ActiveConstant: DefActive
ActiveApplication: DefActive
ActiveLet: DefActive
ActiveField: DefActive
ClosedConstant: DefClosed
ClosedLiteral: DefClosed
ClosedSort: DefClosed
ClosedLocal: DefClosed
ClosedValued: DefClosed
ClosedApplication: DefClosed
ClosedField: DefClosed
ClosedLambda: DefClosed
ClosedProduct: DefClosed
ClosedLet: DefClosed
StuckVariable: DefStuck
StuckConstant: DefStuck
StuckApplication: DefStuck
StuckField: DefStuck
AsFunction: (DefAsfunction #0 #0)
AsProduct: (DefAsproduct #0 #0)
UnitlikeStructure: (DefUnitlike (Trans (Trans (Symm (Extensionality #6 #0 (#2 (DefDeclared #6)))) (first (#4
 (DefDeclared #5) (DefDeclared #6)) (cases 7 (#8 (first (#3 (DefDeclared #5) (DefDeclared #6)) (cases 10 #11))))))
 (Symm (Symm (Extensionality #5 #0 (#2 (DefDeclared #5)))))))
UnitlikeProduct: (DefUnitlike (Trans (Trans (Symm (Eta #4)) (Conv 0= (pi 0 (2 x0)) 2= (imax 4 3) (Pi (first #2 (cases
 5 #6)) (Symm (first (#0 (DefDeclared (Var #5))) (cases 6 #7)))) (Lam 2= 4 (first #2 (cases 5 #6)) (first (#1
 (DefDeclared (Var #5))) (cases 6 (#7 (Conv 2= 3 (first (#0 (DefDeclared (Var #5))) (cases 8 #9)) (App #3 (Var #5)))
 (Conv 2= 3 (first (#0 (DefDeclared (Var #5))) (cases 8 #9)) (App #4 (Var #5))))))))) (Symm (Symm (Eta #3)))))
UnitsEnd: DefUnits
UnitsProof: DefUnits
UnitsOther: DefUnits
"]

/-- Whether the entries of one portion prove the inferences that they name. -/
noncomputable def typingPortion (k : Nat) : Bool := showsPortion typingProofs 8 k

kernel_checks typingPortions : typingPortion below 16

/-- **Every entry proves the inference that it names.** -/
theorem typingProofs_right : ∀ e ∈ typingProofs, reasoning.shows rules limitAt e = true :=
  Reasoning.shown_of_portions 8 16 (by decide +kernel) typingPortions

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
