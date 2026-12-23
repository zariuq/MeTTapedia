module

public import Mettapedia.Logic.TierZero.Adequacy.SystemStrategies

/-!
# Asking the computed proof programs

A nullary proposal is obtained from the signature of a proof operation.
The checker still has to compare its conclusion with the request.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.SystemStrategies

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.ProofPlans.ProofStrategy
open JudgmentsWithProofs

/-- Try an inference at a given position if its proof operation requires
no fields. Any unconstrained sort parameters are tried at the given sort. -/
def nullary {H : Sorts} {name : String} (d : ParametricDecode.Declarations H)
    (fresh : H name = none) {V : Type} [DecidableEq V]
    {B : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.Frame
      (ParametricSource.objects d V)}
    (q : GuardedPremises.Query (ParametricSource.relations d) B) (a : Ty (withSort H name) V)
    (i : FamilyFormation.Position d) : Option (ProofInSteps fresh q) := do
  let site ← (siteAt d i).toOption
  let L := (pageOf d).withEqualities
  let o : L.Site := .inl site
  if proved : (L.conclusion o).head.index.isLeft = true then
    let op := L.useAt fresh (shownInSteps d) (spellingInSteps d) o proved
    if empty : (op.subst (fun _ => a)).arity Constructor.fields = [] then
      return L.proofBy fresh (shownInSteps d) (spellingInSteps d) o proved
        (fun _ => a) empty .nil
    else none
  else none

namespace Dedukti
open DeduktiLogicSource (H Judged)
open DeduktiLogicSource.SimpleTypes

def request : GuardedPremises.Query Judged (names (V := Empty) String) :=
  ⟨[],[],typed (sort type) (sort kind)⟩

def candidates (positions : List (FamilyFormation.Position signature)) :=
  positions.filterMap (nullary signature no_proofs request ((Page.proofSort H "Proof").at Empty))

def universeSite : FamilyFormation.Position signature := ⟨1,by decide +kernel⟩
def propSite : FamilyFormation.Position signature := ⟨10,by decide +kernel⟩

/-- Type has type Kind. A proposal for a different judgment costs one
extra check, even though the same witness is eventually found. -/
theorem priority :
    let verify := test Empty [] (.srt .type) (.srt .kind)
    (scan verify (candidates [universeSite,propSite])).1 = 1 ∧
    (scan verify (candidates [propSite,universeSite])).1 = 2 ∧
    (scan verify (candidates [propSite,universeSite])).2.isSome = true := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem wrong_universe :
    (scan (test Empty [] (.srt .type) (.srt .type)) (candidates [universeSite])).2.isSome = false := by
  kernel_rfl

/-- No hint about the position of the universe inference. -/
def discover (A : Mettapedia.GSLT.LanguageDef.LF.Term) :=
  scan (test Empty [] (.srt .type) A) (candidates (List.finRange signature.rules.length))

theorem from_page :
    (discover (.srt .kind)).2.isSome = true ∧
    (discover (.srt .type)).2.isSome = false := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

end Dedukti

namespace LeanCoreSearch
open LeanPages.Core

abbrev Vocabulary :=
  CollectionSplices.extend ((pageOf signature).vocabulary no_proofs (shownOf signature) (spelling signature))

abbrev proofType := (Page.proofSort H "Proof").at Empty

abbrev QueryProof :=
  Mettapedia.OSLF.Binding.Term
    (ParametricSource.ParameterTerms Vocabulary (checkerFrame signature no_proofs (names (V := Empty))))
    [proofType] proofType

def question (A : Lean4Lean.VExpr) (p : QueryProof) : Bool :=
  test Empty [] (.sort .zero) (.sort .zero) A [sameLevel levelZero levelZero] p

def byLevel : QueryProof := .var .zero

def sortSite : FamilyFormation.Site signature :=
  (siteAt signature ⟨3,by decide +kernel⟩).toOption.get (by decide +kernel)

def bySort : QueryProof :=
  (pageOf signature).proofBy no_proofs (shownOf signature) (spelling signature) sortSite
    (by change ((pageOf signature).conclusion sortSite).head.index.isLeft = true; kernel_rfl)
    (fun _ => proofType) (shown := [([],proofType)]) (by kernel_rfl)
    (.cons (.var .zero) .nil)

/-- A bare variable supplies the level hypothesis. Only the SortEq
inference above it supplies the type of the sort. -/
theorem priority :
    let verify := question (.sort (.succ .zero))
    (scan verify [byLevel,bySort]).1 = 2 ∧
    (scan verify [bySort,byLevel]).1 = 1 ∧
    (scan verify [bySort]).2.isSome = true := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem wrong_universe : (scan (question (.sort .zero)) [bySort]).2.isSome = false := by
  kernel_rfl

/-- Apply any proof operation that records exactly one subproof
and no other data. Its input is the available level hypothesis.
Testing the result distinguishes a level proof from other evidence. -/
def fromHypothesis (i : FamilyFormation.Position signature) : Option QueryProof := do
  let site ← (siteAt signature i).toOption
  let L := pageOf signature
  if proved : (L.conclusion site).head.index.isLeft = true then
    let op := L.useAt no_proofs (shownOf signature) (spelling signature) site proved
    if fields : (op.subst (fun _ => proofType)).arity Constructor.fields = [([],proofType)] then
      return L.proofBy no_proofs (shownOf signature) (spelling signature) site proved
        (fun _ => proofType) fields (.cons (.var .zero) .nil)
    else none
  else none

def discover (A : Lean4Lean.VExpr) :=
  scan (question A) ((List.finRange signature.rules.length).filterMap fromHypothesis)

theorem from_page :
    (discover (.sort (.succ .zero))).2.isSome = true ∧
    (discover (.sort .zero)).2.isSome = false := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

end LeanCoreSearch

end Mettapedia.Logic.TierZero.Adequacy.SystemStrategies
