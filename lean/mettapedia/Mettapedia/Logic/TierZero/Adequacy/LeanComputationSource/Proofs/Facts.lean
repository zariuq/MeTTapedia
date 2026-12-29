module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
import all Init.Data.Repr

/-!
# Proofs of the facts about the judgments of the kernel

What the further judgments of the kernel have in common, shown by cases and by induction over the inferences by which
they hold. A fact is shown from the inferences before it.

Each entry has the name of an inference and its proof, as `CodedDerivations.ProofTexts` says it. The proofs are the
output of a search. Nothing depends on how they were found: the kernel of Lean checks every step
(`factProofs_right`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
-- one theorem after the other, so that the kernel can forget what it has computed for the last one
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

/-- The proofs of the facts about the judgments of the kernel, each with the place of its inference. -/
noncomputable def factProofs : List (Nat × Reasoning.Proof) := read_proofs% ["
FactNoRest: (cases 0 (cases 1 (never 2)))
FactRestDomain: (cases 0 (cases 1 LiterallyHere))
FactRestOnce: (cases 0 (cases 1 LiterallyHere))
FactApplied: (cases 0 (App #1 #2))
FactLiterallyFunction: (cases 0 (same 1 LiterallyHere))
FactLiterallyProduct: (cases 0 (same 1 LiterallyHere))
FactLiterallyLet: (cases 0 (cases 1 (same 2 LiterallyHere)))
LemmaReplacing: (Trans 1= (app (lam 0 (1 x0)) 4) (Symm (Beta 2= (2 x0) (#2 (Var #4)) (Trans #1 (Symm #1)))) (Trans 1=
 (app (lam 0 (1 x0)) 5) (App 5= (2 x0) (Lam #0 (#2 (Var #4))) #1) (first #3 (cases 4 (#6 (Beta 2= (2 x0) (#2 (Var #7))
 (Trans (Symm #1) (Symm (Symm #1)))))))))
FactCount: (induction 0 (cases 1 AtMostFirst (cases 2 (never 4))) (cases 1 (more 1 3 1 (lookup x0 3) (first (atmost
 First 5) (#3 1= 0 2= 1 (NoProductEntry #4) (Var #4) DefShowingEnd) (cases 5 AtMostFirst))) (more 1 3 1 (lookup x0 3)
 (first (atmost 8 5) (#3 1= 0 2= 1 (NoProductEntry #5) (Var #5) (first #1 (cases 6 (#7 (NoProductEntry #5) (Var
 #5))))) (AtMostNext #6)))))
FactFitsAgree: (DefAgree (cases 0 #1 (first #2 (cases 5 (#6 #1))) (first #4 (cases 5 (#6 #1)))) (cases 0 #1 (first #2
 (cases 5 (#7 #1))) (first #4 (cases 5 (#7 #1)))))
FactFitsBack: (induction 0 #0 (first (#4 0= 0 1= 0) (DefFitsProduct (DefAgree (first (FactFitsAgree #0) (cases 8 (#10
 #7))) (first (FactFitsAgree #0) (cases 8 (#9 #7)))) #6 (first (#3 #7 (first (FactFitsAgree #2) (cases 9 (#11 #8))))
 (first (#5 1= 0 2= 0 #7 (first (FactFitsAgree #2) (cases 10 (#12 #8)))) #10)))) (DefFitsEnd #2 #1 (DefAgree (first
 (FactFitsAgree #0) (cases 5 (#7 #4))) (first (FactFitsAgree #0) (cases 5 (#6 #4))))))
FactFitsThrough: (induction 0 #1 (cases 1 #0 (DefFitsProduct (DefAgree (first (eq 12 11 (pi 5 (6 x0))) (first
 (FactFitsAgree #0) (cases 11 (#12 #10))) (first (FactFitsAgree #1) (cases 12 (#13 (first (FactFitsAgree #0) (cases 15
 (#16 #10))))))) (first (FactFitsAgree #0) (cases 11 (#13 (first (FactFitsAgree #1) (cases 14 (#16 #10))))))) (#5 0= 0
 1= 0 #8) (#6 1= 0 2= 0 #10 #11 (#9 #10 (first (FactFitsAgree #3) (cases 12 (#13 #11)))))) (cases 7 (never 10)))
 (DefFitsEnd #2 (cases 1 #3 (cases 3 (never 8)) #6) (DefAgree (first (FactFitsAgree #1) (cases 6 (#7 (first
 (FactFitsAgree #0) (cases 9 (#10 #5)))))) (first (FactFitsAgree #0) (cases 6 (#8 (first (FactFitsAgree #1) (cases 9
 (#11 #5)))))))))
FactFitsShowing: (induction 0 #1 (cases 1 (first (showing 5 First) (#5 0= 0 1= 0 DefShowingEnd) (cases 7
 DefShowingEnd)) (first (showing 5 First) (#5 0= 0 1= 0 DefShowingEnd) (cases 8 (DefShowingNext (first (showing (4 11)
 9) (first #1 (cases 11 (#12 #9 (first (FactFitsAgree #3) (cases 13 (#15 #10)))))) (first (showing (6 11) 9) (#6 1= 0
 2= 0 #9 (first (FactFitsAgree #3) (cases 12 (#14 #10))) (first #1 (cases 12 (#13 #9 (first (FactFitsAgree #3) (cases
 14 (#16 #10))))))) #12)))))) (cases 1 DefShowingEnd (cases 2 (never 6))))
FactFitsProducts: (induction 0 #1 (cases 1 (cases 7 (never 8)) (DefProductsNext (first (products (4 10) 9) (first #1
 (cases 10 (#11 #8 (first (FactFitsAgree #3) (cases 12 (#14 #9)))))) (first (products (6 10) 9) (#6 1= 0 2= 0 #8
 (first (FactFitsAgree #3) (cases 11 (#13 #9))) (first #1 (cases 11 (#12 #8 (first (FactFitsAgree #3) (cases 13 (#15
 #9))))))) #11)))) (cases 1 (DefProductsEnd #3) (cases 2 (never 6))))
FactFitsDomain: (cases 1 (cases 2 (cases 0 DefFitsSame #4 (cases 3 (never 6)))))
FactFitsRest: (cases 1 (cases 2 (cases 0 DefFitsSame (#7 #4 #3) (cases 5 (never 8)))))
FactFitsHere: (cases 0 DefFitsSame #2 (cases 1 (never 4)))
FactFitsBelow: (cases 0 DefFitsSame (#5 #2 #1) (cases 3 (never 6)))
FactTyped: (induction 0 (Lam #1 (#3 1= 8 2= 1 3= 8 (Var #4))) #1)
FactTypedOpens: (cases 0 (OpensFunction (#2 #3)) OpensEnd)
FactTypedShows: (induction 0 (ShowsFunction (first (#3 1= 0 2= 1 3= 0 #5) #6)) ShowsNone)
FactTypedShowing: (induction 0 (DefShowingNext (first (#3 1= 0 2= 1 3= 0 #5) #6)) DefShowingEnd)
FactTypedAdmits: (induction 0 (cases 1 (cases 2 SuitableNone) (cases 2 (cases 6 (first (#5 1= 0 2= 1 3= 0 #9 #7 #8)
 (SuitableNext RestHere #6 (#5 1= 0 2= 1 3= 0 #9 #7 #8)))))) (cases 2 (cases 1 SuitableNone)))
FactShowsFewer: (induction 0 (cases 1 #0) (cases 1 ShowsNone (ShowsFunction (first (shows (5 10) 6 (7 10)) (first #0
 (cases 7 (#8 #5 #6))) (first (shows (5 10) 8 (7 10)) (#3 1= 0 2= 1 3= 0 #5 #6 (first #1 (cases 8 #9))) #8)))))
FactLimited: (induction 0 (LimitedBy 0= First FewerNone) (cases 1 (cases 2 (first (#4 0= 0 1= 1) (cases 7 (LimitedBy
 0= (Next 12) (FewerNext #8)))))))
FactResolves: (induction 0 (first (FactLimited #0) (cases 1 (cases 2 (ResolvesBy 2= 0 ResultingEnd)))) (cases 1 (cases
 2 (first (FactLimited #0) (cases 7 (cases 8 (first (FactLimited #3) (cases 10 (first (#4 0= 0 1= 1) (cases 12
 (ResolvesBy (ResultingNext #1 #13))))))))))))
FactInStep: (induction 0 (InStepBy 4= 2 5= 3 6= 4 AlongEnd AlongEnd AlongEnd) (first (instep (app 2 6) (app 3 6) (app
 4 6) 7) (#2 0= 0 1= 1) (cases 3 (InStepBy (AlongNext #4) (AlongNext #5) (AlongNext #6)))))
FactAwaitsTyped: (induction 0 (Var #1) #1 #2 #1 #1 #1 (cases 2 (cases 3 (App (#4 0= 0 1= 1 2= 0) #5))))
FactAwaitsCall: (induction 0 (NoProductEntry #1) NoProductConstant NoProductConstant NoProductLiteral NoProductSort
 (cases 2 NoProductFunction NoProductFunction) (cases 2 (cases 3 (first (#4 0= 0 1= 1 2= 0) NoProductApplication))))
FactAwaitsFewer: (induction 0 (AwaitsEntry #2) (cases 1 #0) (AwaitsConstant #2 #3) (cases 1 #0) (AwaitsSort #2) (cases
 3 (cases 1 #0) (AwaitsFunction #2 (FactShowsFewer #3 #1))) (cases 3 (cases 4 (first (awaits 4 First (pi 8 (11 x0)))
 (#5 0= 0 1= 1 2= 0 AtMostFirst) (AwaitsArgument (#5 0= 0 1= 1 2= 0 (AtMostNext #1)) #3 #4)))))
FactLambda: (cases 0 (cases 2 (AwaitsFunction #1 #2) (AwaitsFunction #1 #2)))
FactAtTyped: (cases 0 (first (FactFitsAgree #2) (cases 3 (#4 (FactAwaitsTyped #1)))))
FactAtCall: (cases 0 (FactAwaitsCall #1))
FactAtFewer: (cases 0 (AwaitsAt (FactAwaitsFewer #2 #1) #3))
FactAtFits: (cases 0 (AwaitsAt #2 (FactFitsThrough #3 #1)))
FactProper: (cases 0 (DefProper (FactAtTyped #0) (FactAtFewer #0 (FactCount #1 #4))))
FactProperFits: (induction 0 (DefProper (first (FactFitsAgree #1) (cases 4 (#5 (first #0 (cases 7 #8))))) (first
 (FactFitsShowing (FactFitsBack #1) #4) (first (awaitsat 0 5 1) (first #0 (cases 6 (#8 #5))) (cases 6 (FactAtFits #6
 #1))))))
FactAtArgument: (induction 0 (cases 1 (cases 2 (cases 4 (first (awaitsat 1 First 4) (first #2 (cases 7 (#9
 DefShowingEnd))) (cases 7 (AwaitsAt (AwaitsArgument #3 #1 #2) DefFitsSame))) (first (proper 1 15) (first (awaitsat 1
 First 4) (first #2 (cases 10 (#12 DefShowingEnd))) (cases 10 (FactProperFits #2 (FactFitsBack #8)))) (cases 10 (first
 (awaitsat 1 First 4) (first #2 (cases 13 (#15 DefShowingEnd))) (cases 13 (first (awaitsat 1 First 15) (first #10
 (cases 16 (#18 DefShowingEnd))) (cases 16 (AwaitsAt (AwaitsArgument #3 RestHere #10) (#9 (FactAtCall #13) #11))))))))
 (cases 8 (never 10))))))
FactProperCall: (cases 0 (FactAtCall 1= First 2= 1 (first #0 (cases 3 (#5 DefShowingEnd)))))
FactShowsAdmits: (induction 0 (cases 1 (cases 2 (first (FactLimited #2) (cases 3 (cases 4 (first (FactResolves #2)
 (cases 5 (cases 6 AdmitsNone)))))))) (first (FactLimited #2) (cases 5 (first (FactResolves #2) (cases 7 (cases 1
 (cases 2 (cases 6 (cases 8 AdmitsNone))) (cases 2 (cases 6 (cases 8 (cases 10 (cases 11 (cases 14 (first (#4 1= 0 2=
 1 3= 0 (FactProperCall #11) #16 (first #1 (cases 18 #19)) #12) (first (FactLimited #12) (cases 19 (first
 (FactResolves #12) (cases 21 (AdmitsFunction #11 #18))))))))))))))))))
FactProperCalled: (induction 0 (first (awaitsat 0 First 1) (first #0 (cases 3 (#5 DefShowingEnd))) (cases 3 (CalledBy
 FewerNone #4 SuitableNone))))
FactSuitableHere: (cases 0 (cases 1 #2))
FactSuitableRest: (cases 0 (cases 1 #3))
FactSuitableFits: (induction 0 (first (FactLimited #0) (cases 2 (cases 3 (first (FactResolves #0) (cases 4 (cases 5
 SuitableNone)))))) (cases 2 (cases 3 (cases 1 #0 (first (proper 4 15) (first (FactLimited (FactSuitableRest #0))
 (cases 11 (first (FactResolves (FactSuitableRest #0)) (cases 13 (first (FactLimited #0) (cases 15 (cases 16 (first
 (FactResolves #0) (cases 18 (cases 19 (cases 20 (first (#5 0= 0 2= 2 (#10 (FactProperCall (FactSuitableHere #0)) #6))
 (first (FactResolves (#5 0= 0 2= 2 (#10 (FactProperCall (FactSuitableHere #0)) #6))) (cases 23 (FactProperFits
 (FactSuitableHere #0) #9))))))))))))))) (cases 11 (first (fits (9 4) (16 4)) (first (FactLimited (FactSuitableRest
 #0)) (cases 14 (first (FactResolves (FactSuitableRest #0)) (cases 16 (first (FactLimited #0) (cases 18 (cases 19
 (first (FactResolves #0) (cases 21 (cases 22 (cases 23 (first (#5 0= 0 2= 2 (#10 (FactProperCall (FactSuitableHere
 #0)) #6)) (first (FactResolves (#5 0= 0 2= 2 (#10 (FactProperCall (FactSuitableHere #0)) #6))) (cases 26 (#10
 (FactProperCall (FactSuitableHere #0)) #6))))))))))))))) (first (FactLimited (FactSuitableRest #0)) (cases 15 (first
 (FactResolves (FactSuitableRest #0)) (cases 17 (first (FactLimited #0) (cases 19 (cases 20 (first (FactResolves #0)
 (cases 22 (cases 23 (cases 24 (first (#5 0= 0 2= 2 (#10 (FactProperCall (FactSuitableHere #0)) #6)) (first
 (FactResolves (#5 0= 0 2= 2 (#10 (FactProperCall (FactSuitableHere #0)) #6))) (cases 27 (SuitableNext RestHere #11
 (#5 0= 0 2= 2 #14))))))))))))))))))) (cases 8 (never 11))))))
FactAtCalled: (cases 0 (first (FactLimited #2) (cases 5 (first (FactResolves #2) (cases 7 (CalledBy #1 #3
 (FactSuitableFits #2 (FactFitsBack #4))))))))
FactConstantCalled: (first (FactLimited #2) (cases 3 (first (FactResolves #2) (cases 5 (CalledBy #4 (AwaitsConstant #0
 #1) #2)))))
FactCalledArgument: (cases 0 (cases 2 (never 4) (cases 5 (cases 6 (first (FactLimited #3) (cases 9 (first
 (FactResolves #3) (cases 11 (CalledBy (FewerNext #1) #4 (SuitableNext #5 #6 #3))))))))))
FactCalledBack: (cases 0 (cases 1 (cases 3 (cases 5 (cases 6 (first (FactLimited (FactSuitableRest #3)) (cases 10
 (first (FactResolves (FactSuitableRest #3)) (cases 12 (first (FactLimited #3) (cases 14 (cases 15 (first
 (FactResolves #3) (cases 17 (cases 18 (cases 19 (CalledBy (first #1 (cases 21 #22)) (AwaitsArgument #2 #5 #6)
 (FactSuitableRest #3))))))))))))))))))
FactConstantAdmits: (cases 0 (cases 2 (never 4) (cases 1 (cases 3 (first (FactLimited #3) (cases 5 (cases 6 (first
 (FactResolves #3) (cases 7 (cases 8 AdmitsNone)))))))) (first (FactLimited #3) (cases 6 (first (FactResolves #3)
 (cases 8 (cases 1 (cases 3 (cases 7 (cases 9 AdmitsNone))) (cases 3 (cases 7 (cases 9 (cases 11 (cases 12 (cases 15
 (first (FactLimited (FactSuitableRest #3)) (cases 19 (first (FactResolves (FactSuitableRest #3)) (cases 21
 (AdmitsConstant #0))))))))))))))))))
FactAdmits: (cases 0 (cases 1 (cases 3 (never 5) (cases 6 (cases 2 (cases 4 (first (FactLimited #4) (cases 7 (cases 8
 (first (FactResolves #4) (cases 9 (cases 10 AdmitsNone)))))))) (first (FactLimited #4) (cases 8 (first (FactResolves
 #4) (cases 10 (FactShowsAdmits #6 #2 #4)))))))))
FactDisplaysOnce: (induction 0 (cases 1 (first (FactName #2 #3) (cases 4 LiterallyHere))) (cases 1 (cases 3 (cases 6
 (first (#4 0= 0 1= 0 #5) (cases 7 LiterallyHere))))))
FactWorthArgument: (cases 0 (cases 1 (cases 3 (never 5) (cases 6 (cases 7 (first (FactLimited #4) (cases 10 (first
 (FactResolves #4) (cases 12 (WorthCalled (FactCalledArgument #1)))))))))) (cases 1 (WorthValued #2)))
FactWorthBack: (cases 0 (cases 1 (cases 2 (cases 4 (cases 6 (cases 7 (first (FactLimited (FactSuitableRest #4)) (cases
 11 (first (FactResolves (FactSuitableRest #4)) (cases 13 (first (FactLimited #4) (cases 15 (cases 16 (first
 (FactResolves #4) (cases 18 (cases 19 (cases 20 (WorthCalled (FactCalledBack #1)))))))))))))))))) (WorthValued
 (ValuedArgument #1)))
FactAwaitsDisplays: (induction 0 (cases 1 (never 3) (first (FactName #2 #3) (cases 5 LiterallyHere))) (cases 3 (cases
 1 (never 5) (cases 6 (cases 7 (first (#4 0= 0 1= 0 #5) (cases 10 LiterallyHere)))))))
FactMadeSuits: (induction 0 (cases 1 (cases 2 (first (FactName #3 #5) (cases 8 (first (FactName #4 #6) (cases 9
 #7)))))) (cases 1 (cases 2 (cases 6 (first (#4 0= 0 1= 1 2= 2 #5 #7) (cases 8 (cases 9 #10)))))))
FactMadeWorth: (induction 0 (cases 1 (ValuedConstructor #3 #4 #2)) (cases 1 (cases 6 (first (valuedat 5 (Argument 9
 4)) (#4 0= 0 1= 1 2= 2 #5 (FieldSuitParameter #6 #2)) (ValuedArgument #7)))))
FactWorthSuits: (induction 0 (cases 2 (cases 4 (first (FactLimited #7) (cases 8 (first (FactResolves #7) (cases 10
 (cases 1 (cases 3 (cases 6 (never 14) (cases 5 (cases 7 (cases 9 (cases 11 SuitableNone)))) (first (FactName #12 #14)
 (cases 16 #7)))) (cases 3 (cases 13 (cases 6 (never 15) (cases 16 (cases 17 (first (FactAwaitsDisplays #12 #15)
 (cases 20 #7))))))))))))) (first (FactMadeSuits #3 #1 #4) (cases 5 #6))))
FactSuitsWorth: (cases 0 (first (FactLimited #2) (cases 4 (first (FactResolves #2) (cases 6 (WorthValued
 (FactMadeWorth #3 #1 (FieldSuitFormer #2))))))))
FactAlongWorth: (induction 0 #1 (first (#3 0= 0 1= 0 2= 2 3= 0 4= 0 #1) (cases 4 (cases 5 (cases 7 (never 9) (cases 10
 (cases 11 (first (FactWorthArgument (#3 0= 0 1= 0 2= 2 3= 0 4= 0 #1)) #14))))) (cases 5 (first (FactWorthArgument (#3
 0= 0 1= 0 2= 2 3= 0 4= 0 #1)) #7)))))
FactAlongFirst: (induction 0 #1 (first (#3 0= 0 1= 0 2= 2 3= 0 4= 0 (FactWorthBack #1)) #4))
FactAlongBack: (induction 0 #1 (first (#3 0= 0 1= 0 2= 2 3= 0 4= 0 (FactWorthBack #1)) #4))
FactAlongTyped: (induction 0 (cases 2 (cases 3 #1)) (cases 2 (cases 3 (cases 6 (cases 7 (cases 9 (first (FactLimited
 (FactSuitableRest #2)) (cases 13 (first (FactResolves (FactSuitableRest #2)) (cases 15 (first (FactLimited #2) (cases
 17 (cases 18 (first (FactResolves #2) (cases 20 (cases 21 (cases 22 (#5 0= 0 1= 0 2= 2 3= 0 4= 0 (App #1 #11)
 (FactSuitableRest #2) #10))))))))))))))))))
FactAlongEnd: (induction 0 (cases 1 (ExchangesBy 5= (Argument 6 NoArgument) (AlongNext AlongEnd) (ExactlyNext #1)))
 (cases 1 (first (exchanges (app 3 6) (app 0 9) (Next 13) (app 1 9) (app 4 6)) (#3 0= 0 1= 0 2= 2 3= 0 4= 0 #4) (cases
 5 (cases 7 (cases 6 (ExchangesBy (AlongNext #6) (ExactlyNext #7))))))))
FactResulting: (first (FactLimited #3) (cases 5 (first (FactResolves #3) (cases 7 (first (agree 12 6) (first #4 (cases
 9 (#10 #8 #3 #1))) (cases 9 (#10 (FactAlongTyped #0 #2 #3 #8))))))))
FactPeeled: (induction 0 (cases 1 PairsSame) (cases 1 (first (#3 0= 0 1= 1 2= 0 #4) #5)))
FactHit: (induction 0 (first (instep 5 1 4 6) (first (FactLimited #2) (cases 4 (first (FactResolves #2) (cases 6
 (FactInStep #1))))) (cases 4 (first (FactLimited #2) (cases 8 (first (FactResolves #2) (cases 10 (HitBy #0 #1 #2 #6
 #6 #5 #11 (FactAlongTyped #7 #3 #2 #11)))))))) (first (hit 11 5 4 1 6) (first (FactLimited #2) (cases 6 (first
 (FactResolves #2) (cases 8 (first (#5 0= 0 1= 1 2= 1 3= 3 4= 1 #1 #2 (Symm (Trans (Symm #3) (Symm (Symm #3)))))
 (cases 10 (first (FactLimited #13) (cases 19 (first (FactResolves #13) (cases 21 (#5 0= 0 1= 1 2= 1 3= 3 4= 1 #1 #2
 #3))))))))))) (cases 6 (first (FactLimited #2) (cases 15 (first (FactResolves #2) (cases 17 (first (#5 0= 0 1= 1 2= 1
 3= 3 4= 1 #1 #2 (Symm (Trans (Symm #3) (Symm (Symm #3))))) (cases 19 (first (FactLimited #9) (cases 28 (first
 (FactResolves #9) (cases 30 (first (FactLimited #22) (cases 32 (first (FactResolves #22) (cases 34 (HitBy
 (InCaseFurther #7) #8 #9 #10 #11 #12 #13 #14))))))))))))))))))
FactHitNext: (cases 0 (cases 5 (cases 6 (first (FactLimited #3) (cases 11 (first (FactResolves #3) (cases 13 (HitBy #1
 #2 #3 #4 #9 #10 #7 #8))))))))
FactDoesFits: (induction 0 (DoesTake (cases 5 (cases 6 (cases 1 (first (fits (14 10) (14 10)) (first (does (app 0 10)
 (14 10) (7 10)) (first #0 (cases 9 (#10 #5 #6))) DefFitsSame) (first (first (does (app 0 10) (14 10) (7 10)) (first
 #0 (cases 10 (#11 #5 #6))) (App #2 #7)) (first (does (app 0 10) (14 10) (7 10)) (first #0 (cases 11 (#12 #5 #6))) (#4
 3= 0 4= 0 5= 2 #5 #6 #9 #10)))) (first (FactFitsBack #10) (first (FactProperFits #5 #12) (cases 13 (first (first
 (does (app 0 10) (17 10) (7 10)) (first #0 (cases 16 (#17 #13 RestHere))) (#11 (FactProperCall #5) #14)) (first
 (first (does (app 0 10) (17 10) (7 10)) (first #0 (cases 17 (#18 #13 RestHere))) (App #2 #7)) (first (does (app 0 10)
 (17 10) (7 10)) (first #0 (cases 18 (#19 #13 RestHere))) (#4 3= 0 4= 0 5= 2 #13 RestHere (#11 (FactProperCall #5)
 #14) #17))))))) (cases 10 (never 12)))))) (cases 3 (cases 7 (cases 9 (first (FactLimited #9) (cases 10 (cases 11
 (first (FactResolves #9) (cases 12 (cases 13 (DoesGoto #3 #4 (Trans #2 (Symm (first (FactFitsAgree #1) (cases 14 (#15
 (Symm (first #0 (cases 17 #20)))))))) (DefAgree (first (FactFitsAgree #1) (cases 15 (#16 (first (agree 8 1) (first #0
 (cases 18 #22)) (cases 18 (#19 #14)))))) (first (agree 8 1) (first #0 (cases 15 #19)) (cases 15 (#17 (first
 (FactFitsAgree #1) (cases 18 (#20 #14))))))))))))))))) (cases 3 (cases 6 (cases 8 (first (FactLimited #8) (cases 9
 (cases 10 (first (FactResolves #8) (cases 11 (cases 12 (DoesCast #3 #4 (Trans #2 (Symm (first (FactFitsAgree #1)
 (cases 17 (#18 (Symm (first #0 (cases 20 (#23 (DefAgree (first (FactFitsAgree #1) (cases 25 (#27 (first #13 (cases 28
 (#29 #24)))))) (first #13 (cases 25 (#27 (first (FactFitsAgree #1) (cases 28 (#29 #24))))))) #14 #15
 #16))))))))))))))))))) (DoesIs #3 (Trans #2 (Symm (first (FactFitsAgree #1) (cases 5 (#6 (Symm (first #0 (cases 8
 #10))))))))) (cases 3 (cases 5 (cases 9 (cases 11 (first (FactLimited #11) (cases 13 (cases 14 (first (FactResolves
 #11) (cases 15 (cases 16 (DoesLook #3 #4 #5 (DefAgree (first (FactFitsAgree #1) (cases 19 (#20 (first (agree (11 28)
 1) (first #0 (cases 22 (#26 #17))) (cases 22 (#23 #18)))))) (first (agree (11 28) 1) (first #0 (cases 19 (#23 #17)))
 (cases 19 (#21 (first (FactFitsAgree #1) (cases 22 (#24 #18))))))) (DefJumpCases (first (limited 30) (FactLimited 0=
 33 (first (suited 34 34 33 32) (first (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 22 #25)) (cases
 22 (#23 #21))) (cases 22 #23)) (cases 22 (#24 (first (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases
 25 #28)) (cases 25 (#26 #21))) (cases 25 (#27 #19 #20))) #20)))) (cases 22 (first (resolves 33 30) (FactResolves
 (first (suited 34 34 33 32) (first (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 24 #27)) (cases 24
 (#25 #21))) (cases 24 #25)) (cases 24 (#26 (first (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 27
 #30)) (cases 27 (#28 #21))) (cases 27 (#29 #19 #20))) #20)))) (cases 24 (DefJumpAt (Trans #2 (Symm (first
 (FactFitsAgree #1) (cases 26 (#27 (Symm (first (jumpat 0 (10 28) 1) (first (jumpcases 0 9 7 8 1 (fun (10 x0))) (first
 #0 (cases 29 #34)) (cases 29 (#30 #17 #18 #19 #20 #21))) (cases 29 #30)))))))) (first (jumpat 0 (10 28) 1) (first
 (jumpcases 0 9 7 8 1 (fun (10 x0))) (first #0 (cases 26 #31)) (cases 26 (#27 #17 #18 #19 #20 #21))) (cases 26
 #28)))))))) (first #0 (cases 18 (#24 #17)))))))))))))) (cases 3 (cases 4 (cases 5 (cases 6 (cases 8 (cases 9 (cases
 11 (cases 12 (first (eq 3 (app (app 28 9) 10) 29) (first (FactLimited #8) (cases 20 (cases 21 (first (FactResolves
 #8) (cases 22 (cases 23 (first (FactResolves #11) (cases 24 (cases 25 (Trans (first #18 (cases 26 (#28 (first
 (FactFitsAgree #1) (cases 29 (#31 #2)))))) (Symm (Symm #17)))))))))))) (first (agree 29 4) (first (FactLimited #8)
 (cases 21 (cases 22 (first (FactResolves #8) (cases 23 (cases 24 (first (FactResolves #11) (cases 25 (cases 26
 (DefAgree (first (FactFitsAgree #1) (cases 28 (#29 (first #18 (cases 31 (#32 #27)))))) (first #18 (cases 28 (#30
 (first (FactFitsAgree #1) (cases 31 (#33 #27)))))))))))))))) (first (FactLimited #8) (cases 22 (cases 23 (first
 (FactResolves #8) (cases 24 (cases 25 (first (FactResolves #11) (cases 26 (cases 27 (DoesOperate #3 #4 (Operates #12
 #13 #14 #15 #16 #20 #21))))))))))))))))))))))
FactDoesEnds: (induction 0 (first (noargument (Argument 3 NoArgument)) (first #1 (cases 6 (#7 (ExpectsArgument
 ExpectsNone)))) (cases 6)) (cases 4 (cases 8 (cases 10 (first (FactLimited #10) (cases 11 (cases 12 (first
 (FactResolves #10) (cases 13 (cases 14 (DoesGoto #4 #5 (Trans #3 (Symm (first #2 (cases 15 (#16 (Symm (first #0
 (cases 18 #21)))))))) (DefAgree (first #2 (cases 16 (#17 (first (agree 8 1) (first #0 (cases 19 #23)) (cases 19 (#20
 #15)))))) (first (agree 8 1) (first #0 (cases 16 #20)) (cases 16 (#18 (first #2 (cases 19 (#21 #15)))))))))))))))))
 (cases 4 (cases 7 (cases 9 (first (FactLimited #9) (cases 10 (cases 11 (first (FactResolves #9) (cases 12 (cases 13
 (DoesCast #4 #5 (Trans #3 (Symm (first #2 (cases 18 (#19 (Symm (first #0 (cases 21 (#24 (DefAgree (first #2 (cases 26
 (#28 (first #14 (cases 29 (#30 #25)))))) (first #14 (cases 26 (#28 (first #2 (cases 29 (#30 #25))))))) #15 #16
 #17))))))))))))))))))) (DoesIs #4 (Trans #3 (Symm (first #2 (cases 6 (#7 (Symm (first #0 (cases 9 #11))))))))) (cases
 4 (cases 6 (cases 10 (cases 12 (first (FactLimited #12) (cases 14 (cases 15 (first (FactResolves #12) (cases 16
 (cases 17 (DoesLook #4 #5 #6 (DefAgree (first #2 (cases 20 (#21 (first (agree (11 28) 1) (first #0 (cases 23 (#27
 #18))) (cases 23 (#24 #19)))))) (first (agree (11 28) 1) (first #0 (cases 20 (#24 #18))) (cases 20 (#22 (first #2
 (cases 23 (#25 #19))))))) (DefJumpCases (first (limited 30) (FactLimited 0= 33 (first (suited 34 34 33 32) (first
 (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 23 #26)) (cases 23 (#24 #22))) (cases 23 #24)) (cases
 23 (#25 (first (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 26 #29)) (cases 26 (#27 #22))) (cases
 26 (#28 #20 #21))) #21)))) (cases 23 (first (resolves 33 30) (FactResolves (first (suited 34 34 33 32) (first
 (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 25 #28)) (cases 25 (#26 #22))) (cases 25 #26)) (cases
 25 (#27 (first (soundcase 34 33 32 8) (first (goodcases 9 8) (first #0 (cases 28 #31)) (cases 28 (#29 #22))) (cases
 28 (#30 #20 #21))) #21)))) (cases 25 (DefJumpAt (Trans #3 (Symm (first #2 (cases 27 (#28 (Symm (first (jumpat 0 (10
 28) 1) (first (jumpcases 0 9 7 8 1 (fun (10 x0))) (first #0 (cases 30 #35)) (cases 30 (#31 #18 #19 #20 #21 #22)))
 (cases 30 #31)))))))) (first (jumpat 0 (10 28) 1) (first (jumpcases 0 9 7 8 1 (fun (10 x0))) (first #0 (cases 27
 #32)) (cases 27 (#28 #18 #19 #20 #21 #22))) (cases 27 #29)))))))) (first #0 (cases 19 (#25 #18)))))))))))))) (cases 4
 (cases 5 (cases 6 (cases 7 (cases 9 (cases 10 (cases 12 (cases 13 (first (eq 3 (app (app 28 9) 10) 29) (first
 (FactLimited #9) (cases 21 (cases 22 (first (FactResolves #9) (cases 23 (cases 24 (first (FactResolves #12) (cases 25
 (cases 26 (Trans (first #19 (cases 27 (#29 (first #2 (cases 30 (#32 #3)))))) (Symm (Symm #18)))))))))))) (first
 (agree 29 4) (first (FactLimited #9) (cases 22 (cases 23 (first (FactResolves #9) (cases 24 (cases 25 (first
 (FactResolves #12) (cases 26 (cases 27 (DefAgree (first #2 (cases 29 (#30 (first #19 (cases 32 (#33 #28)))))) (first
 #19 (cases 29 (#31 (first #2 (cases 32 (#34 #28)))))))))))))))) (first (FactLimited #9) (cases 23 (cases 24 (first
 (FactResolves #9) (cases 25 (cases 26 (first (FactResolves #12) (cases 27 (cases 28 (DoesOperate #4 #5 (Operates #13
 #14 #15 #16 #17 #21 #22))))))))))))))))))))))
FactNumeralsOnce: (cases 0 (cases 1 (first (FactName #2 #3) (cases 4 LiterallyHere))))
FactNumbers: (cases 0 NoProductConstant)
FactSuccessor: (cases 0 (first (says (ConstructorOf (Member 0 First) (Next First)) (Says (pi (Const (Member 0 First))
 (Const (Member 0 First))) Primitive)) (ConstructorMember #1 (MemberConstructor 5= (Constructor (Const (Member 0
 First)) (Constructor (pi (Const (Member 0 First)) (Const (Member 0 First))) (Complete Done))) 6= (Constructor (Const
 (Member 0 First)) (Constructor (pi (Const (Member 0 First)) (Const (Member 0 First))) (Complete Done))) (InsideType
 InsideWhere) AfterNone (NthNext NthFirst))) (Constant #2 (FactSame #2))))
FactSuccessorWorth: (cases 0 (cases 1 (cases 3 (cases 4 (cases 6 (cases 7 (cases 8 (cases 9 (cases 10 (cases 5 (never
 13) (first (says (ConstructorOf (Member 0 First) (Next First)) (Says (pi (Const (Member 0 First)) (Const (Member 0
 First))) Primitive)) (first (FactLimited (FactSuitableRest #6)) (cases 15 (cases 16 (first (FactResolves
 (FactSuitableRest #6)) (cases 17 (cases 18 (first (FactLimited #6) (cases 19 (cases 20 (cases 21 (first (FactResolves
 #6) (cases 22 (cases 23 (cases 24 (cases 25 (ConstructorMember #2 (MemberConstructor 5= (Constructor (Const (Member 0
 First)) (Constructor (pi (Const (Member 0 First)) (Const (Member 0 First))) (Complete Done))) 6= (Constructor (Const
 (Member 0 First)) (Constructor (pi (Const (Member 0 First)) (Const (Member 0 First))) (Complete Done))) (InsideType
 InsideWhere) AfterNone (NthNext NthFirst)))))))))))))))))) (first (FactLimited (FactSuitableRest #6)) (cases 16
 (cases 17 (first (FactResolves (FactSuitableRest #6)) (cases 18 (cases 19 (first (FactLimited #6) (cases 20 (cases 21
 (cases 22 (first (FactResolves #6) (cases 23 (cases 24 (cases 25 (cases 26 (first (FactName #13 #15) (cases 27
 #9)))))))))))))))))))))))))) (cases 3 (first (says (ConstructorOf (Member 0 First) (Next First)) (Says (pi (Const
 (Member 0 First)) (Const (Member 0 First))) Primitive)) (first (FactName #2 #4) (cases 7 (cases 6 (cases 8 (cases 9
 (cases 10 (cases 11 (first (FactLimited (FactSuitableRest #8)) (cases 14 (cases 15 (first (FactResolves
 (FactSuitableRest #8)) (cases 16 (cases 17 (first (FactLimited #8) (cases 18 (cases 19 (cases 20 (first (FactResolves
 #8) (cases 21 (cases 22 (cases 23 (cases 24 (ConstructorMember #2 (MemberConstructor 5= (Constructor (Const (Member 0
 First)) (Constructor (pi (Const (Member 0 First)) (Const (Member 0 First))) (Complete Done))) 6= (Constructor (Const
 (Member 0 First)) (Constructor (pi (Const (Member 0 First)) (Const (Member 0 First))) (Complete Done))) (InsideType
 InsideWhere) AfterNone (NthNext NthFirst))))))))))))))))))))))))) (first (FactName #2 #4) (cases 8 (cases 6 (cases 9
 (cases 10 (cases 11 (cases 12 (first (FactLimited (FactSuitableRest #9)) (cases 15 (cases 16 (first (FactResolves
 (FactSuitableRest #9)) (cases 17 (cases 18 (first (FactLimited #9) (cases 19 (cases 20 (cases 21 (first (FactResolves
 #9) (cases 22 (cases 23 (cases 24 (cases 25 (first (FactName #5 #7) (cases 26 #11))))))))))))))))))))))))))))
FactOperate: (cases 0 (cases 1 (cases 6 (first (FactName #13 #14) (cases 15 (Trans 1= (app (app 22 (lit (Number 2 9)))
 (lit (Number 2 10))) (Trans 1= (app (app 22 4) 5) (first #12 (cases 16 (#17 #11))) (first #12 (cases 16 (#17 (App
 (App #8 #2) #3))))) (Symm (first #5 (cases 16 (#17 (Symm (first #4 (cases 19 (#20 #7))))))))))))))
FactRemainder: (induction 0 (cases 1 (first (FactNumeralsOnce #2 #9) (cases 23 (first (FactNumeralsOnce #2 #16) (cases
 24 (first (eq 3 (app (app 35 5) 6) 8) (first #3 (cases 25 (#26 (first #22 (cases 28 (#29 #21)))))) (first (eq (app
 (app 35 5) 6) (app (app 35 (lit (Number 2 11))) (lit (Number 2 13))) 8) (first #3 (cases 26 (#27 (first #22 (cases 29
 (#30 (App (App #18 #4) #5))))))) (first (eq 3 (app (app 35 (lit (Number 2 11))) (lit (Number 2 13))) 8) (Trans (first
 #3 (cases 27 (#28 (first #22 (cases 30 (#31 #21)))))) (Symm (Symm #26))) (first (eq (app (app 24 3) 4) (app (app 24
 (app (app 35 (lit (Number 2 11))) (lit (Number 2 13)))) (lit (Number 2 12))) 1) (first #15 (cases 28 (#29 (App (App
 #11 #27) #6)))) (first (eq (app (app 24 (app (app 35 (lit (Number 2 11))) (lit (Number 2 13)))) (lit (Number 2 12)))
 (lit (Number 2 14)) 1) (first #8 (cases 29 (#30 (ComputesResidue #2 #10 #17 #7)))) (Trans (Trans (first #15 (cases 30
 (#31 #14))) #28) (Symm (Symm #29))))))))))))))
"]

/-- Whether the entries of one portion prove the inferences that they name. -/
noncomputable def factPortion (k : Nat) : Bool := showsPortion factProofs 4 k

kernel_checks factPortions : factPortion below 19

/-- **Every entry proves the inference that it names.** -/
theorem factProofs_right : ∀ e ∈ factProofs, reasoning.shows rules limitAt e = true :=
  Reasoning.shown_of_portions 4 19 (by decide +kernel) factPortions

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
