import Mettapedia.Logic.HOL.SuccessorOrderTransforms

/-!
# Retained induction for successor-closure arithmetic

The result stays universally quantified inside the induction motive. This
allows the successor step to use the predecessor result supplied by closure
elimination. Separation, injectivity and induction remain explicit inputs.

## References

- G. Peano, *Arithmetices principia, nova methodo exposita*, Fratres Bocca, 1889.
- A. Church, *A Formulation of the Simple Theory of Types*, Journal of Symbolic
  Logic 5(2):56–68, 1940.
- P. B. Andrews, *An Introduction to Mathematical Logic and Type Theory: To
  Truth Through Proof* (2nd ed.), Kluwer, 2002.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Logic.HOL.SuccessorOrder

universe u v
variable {Base : Type u} {Const : Ty Base → Type v} {Γ Ξ : Ctx Base} {number : Ty Base}
    (successor : ClosedTerm Const (number ⇒ number)) (zero : ClosedTerm Const number)

/-- Cast a weakened-and-prepended proof to a target formula while preserving
function-extensionality freedom. -/
private def weakenPrepend1 {assumptions : List (Formula Const Γ)} {φ₀ : Formula Const Γ}
    {φ : Formula Const (number :: Γ)} (head : Formula Const (number :: Γ))
    (hφ : HOL.rename Rename.weaken φ₀ = φ) (proof : ProofSyntax Const assumptions φ₀) :
    ProofSyntax Const (head :: weakenHyps assumptions) φ :=
  ProofSyntax.castIndices rfl hφ ((ProofSyntax.rename Rename.weaken proof).prepend head)

private theorem weakenPrepend1_free {assumptions : List (Formula Const Γ)} {φ₀ : Formula Const Γ}
    {φ : Formula Const (number :: Γ)} (head : Formula Const (number :: Γ))
    (hφ : HOL.rename Rename.weaken φ₀ = φ) {proof : ProofSyntax Const assumptions φ₀}
    (free : proof.FunctionExtensionalityFree) :
    (weakenPrepend1 head hφ proof).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr <|
    (ProofSyntax.functionExtensionalityFree_mono _ _).mpr <|
      (ProofSyntax.functionExtensionalityFree_rename _ _).mpr free

private def weakenPrepend2 {assumptions : List (Formula Const Γ)} {φ₀ : Formula Const Γ}
    {φ : Formula Const (number :: Γ)} (h₁ h₂ : Formula Const (number :: Γ))
    (hφ : HOL.rename Rename.weaken φ₀ = φ) (proof : ProofSyntax Const assumptions φ₀) :
    ProofSyntax Const (h₂ :: h₁ :: weakenHyps assumptions) φ :=
  ProofSyntax.castIndices rfl hφ (((ProofSyntax.rename Rename.weaken proof).prepend h₁).prepend h₂)

private theorem weakenPrepend2_free {assumptions : List (Formula Const Γ)} {φ₀ : Formula Const Γ}
    {φ : Formula Const (number :: Γ)} (h₁ h₂ : Formula Const (number :: Γ))
    (hφ : HOL.rename Rename.weaken φ₀ = φ) {proof : ProofSyntax Const assumptions φ₀}
    (free : proof.FunctionExtensionalityFree) :
    (weakenPrepend2 h₁ h₂ hφ proof).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr <|
    (ProofSyntax.functionExtensionalityFree_mono _ _).mpr <|
      (ProofSyntax.functionExtensionalityFree_mono _ _).mpr <|
        (ProofSyntax.functionExtensionalityFree_rename _ _).mpr free

private theorem separation_rename (images : Rename Base Γ Ξ) :
    HOL.rename images (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor)) =
      NaturalNumeralProofs.separation (weakenCtx Ξ zero) (weakenCtx Ξ successor) := by
  simp only [NaturalNumeralProofs.separation, HOL.rename, Rename.lift, ExtDerivation.rename_weaken, rename_weakenCtx]

private theorem injectivity_rename (images : Rename Base Γ Ξ) :
    HOL.rename images (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)) =
      NaturalNumeralProofs.injectivity (weakenCtx Ξ successor) := by
  simp only [NaturalNumeralProofs.injectivity, HOL.rename, Rename.lift, ExtDerivation.rename_weaken, rename_weakenCtx]

private theorem induction_rename (images : Rename Base Γ Ξ) :
    HOL.rename images (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)) =
      NaturalRecursionProofs.inductionPrinciple (weakenCtx Ξ zero) (weakenCtx Ξ successor) := by
  simp only [NaturalRecursionProofs.inductionPrinciple, HOL.rename, Rename.lift,
    ExtDerivation.rename_weaken, rename_weakenCtx]

def inductionAt {assumptions : List (Formula Const Γ)}
    (predicate : Term Const Γ (number ⇒ .prop)) (point : Term Const Γ number)
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (start : ProofSyntax Const assumptions (.app predicate (weakenCtx Γ zero)))
    (step : ProofSyntax Const assumptions (successorClosed successor predicate)) :
    ProofSyntax Const assumptions (.app predicate point) := by
  have every := ProofSyntax.impE (NaturalRecursionProofs.inductionInstance
    (weakenCtx Γ zero) (weakenCtx Γ successor) predicate principle) (.andI start step)
  apply ProofSyntax.castIndices rfl ?_ (.allE point every)
  simp only [instantiate, HOL.subst, Subst.single, PredicateFixedPoint.subst_single_weaken]

theorem inductionAt_free {assumptions : List (Formula Const Γ)}
    (predicate : Term Const Γ (number ⇒ .prop)) (point : Term Const Γ number)
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (start : ProofSyntax Const assumptions (.app predicate (weakenCtx Γ zero)))
    (step : ProofSyntax Const assumptions (successorClosed successor predicate))
    (principleFree : principle.FunctionExtensionalityFree)
    (startFree : start.FunctionExtensionalityFree) (stepFree : step.FunctionExtensionalityFree) :
    (inductionAt successor zero predicate point principle start step).FunctionExtensionalityFree := by
  unfold inductionAt
  apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
  exact ⟨(ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr principleFree,
    startFree, stepFree⟩

/-- Generic induction wrapper over a lambda-abstracted motive `predicate` whose
beta-reductions at `Γ` and `number :: Γ` are supplied, factoring the common
base/step beta-conversion scaffold of `sumBound` and `sumUnique`. -/
private def inductionOverProgram {assumptions : List (Formula Const Γ)}
    (predicate : Term Const Γ (number ⇒ .prop))
    (predicate' : Term Const (number :: Γ) (number ⇒ .prop))
    (hpred : weaken predicate = predicate')
    (body : Term Const Γ number → Formula Const Γ)
    (body' : Term Const (number :: Γ) number → Formula Const (number :: Γ))
    (beta : ∀ (x : Term Const Γ number),
      ProofSyntax Const assumptions (.eq (.app predicate x) (body x)))
    (beta' : ∀ (hyps : List (Formula Const (number :: Γ))) (x : Term Const (number :: Γ) number),
      ProofSyntax Const hyps (.eq (.app predicate' x) (body' x)))
    (point : Term Const Γ number)
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (baseProof : ProofSyntax Const assumptions (body (weakenCtx Γ zero)))
    (stepProof : ∀ (hyps : List (Formula Const (number :: Γ))),
      hyps = Term.app (weaken predicate) (.var .vz) :: weakenHyps assumptions →
      ProofSyntax Const hyps (body' (.var .vz)) →
      ProofSyntax Const hyps (body' (.app (weakenCtx _ successor) (.var .vz)))) :
    ProofSyntax Const assumptions (body point) :=
  let start : ProofSyntax Const assumptions (.app predicate (weakenCtx Γ zero)) :=
    .impE (.eqPropER (beta (weakenCtx Γ zero))) baseProof
  let closed : ProofSyntax Const assumptions (successorClosed successor predicate) :=
    ProofSyntax.allI <| ProofSyntax.impI <| by
      let antecedent := Term.app (weaken predicate) (.var .vz)
      let hyps := antecedent :: weakenHyps assumptions
      have given : ProofSyntax Const hyps (.app predicate' (.var .vz)) :=
        ProofSyntax.castIndices rfl (congrArg (Term.app · (.var .vz)) hpred) (.hyp (Δ := hyps) 0)
      have prev : ProofSyntax Const hyps (body' (.var .vz)) :=
        .impE (.eqPropEL (beta' hyps (.var .vz))) given
      have next : ProofSyntax Const hyps (body' (.app (weakenCtx _ successor) (.var .vz))) :=
        stepProof hyps rfl prev
      exact ProofSyntax.castIndices rfl
        (congrArg (Term.app · (.app (weakenCtx _ successor) (.var .vz))) hpred.symm)
        (.impE (.eqPropER (beta' hyps (.app (weakenCtx _ successor) (.var .vz)))) next)
  .impE (.eqPropEL (beta point)) (inductionAt successor zero predicate point principle start closed)

private theorem inductionOverProgram_free {assumptions : List (Formula Const Γ)}
    (predicate : Term Const Γ (number ⇒ .prop))
    (predicate' : Term Const (number :: Γ) (number ⇒ .prop))
    (hpred : weaken predicate = predicate')
    (body : Term Const Γ number → Formula Const Γ)
    (body' : Term Const (number :: Γ) number → Formula Const (number :: Γ))
    (beta : ∀ (x : Term Const Γ number),
      ProofSyntax Const assumptions (.eq (.app predicate x) (body x)))
    (beta' : ∀ (hyps : List (Formula Const (number :: Γ))) (x : Term Const (number :: Γ) number),
      ProofSyntax Const hyps (.eq (.app predicate' x) (body' x)))
    (point : Term Const Γ number)
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (baseProof : ProofSyntax Const assumptions (body (weakenCtx Γ zero)))
    (stepProof : ∀ (hyps : List (Formula Const (number :: Γ))),
      hyps = Term.app (weaken predicate) (.var .vz) :: weakenHyps assumptions →
      ProofSyntax Const hyps (body' (.var .vz)) →
      ProofSyntax Const hyps (body' (.app (weakenCtx _ successor) (.var .vz))))
    (betaFree : ∀ x, (beta x).FunctionExtensionalityFree)
    (beta'Free : ∀ hyps x, (beta' hyps x).FunctionExtensionalityFree)
    (principleFree : principle.FunctionExtensionalityFree)
    (baseFree : baseProof.FunctionExtensionalityFree)
    (stepFree : ∀ hyps hhyps prev, prev.FunctionExtensionalityFree →
      (stepProof hyps hhyps prev).FunctionExtensionalityFree) :
    (inductionOverProgram successor zero predicate predicate' hpred body body' beta beta' point
      principle baseProof stepProof).FunctionExtensionalityFree := by
  unfold inductionOverProgram
  refine ⟨betaFree point, inductionAt_free _ _ _ _ _ _ _ principleFree ⟨betaFree _, baseFree⟩ ?_⟩
  apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
  refine ⟨beta'Free _ _, stepFree _ rfl _ ⟨beta'Free _ _,
    (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr trivial⟩⟩

/-! ## Lower bound on successor sums (`sumBound`) -/

def sumBoundBody (first offset : Term Const Γ number) : Formula Const Γ :=
  .all (.imp (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken first)) (weaken offset)) (.var .vz))
    (.not (.app (.app (weakenCtx _ (less successor)) (.var .vz)) (weaken first))))

theorem sumBoundBody_subst (images : Subst Const Γ Ξ) (first offset : Term Const Γ number) :
    HOL.subst images (sumBoundBody successor zero first offset) =
      sumBoundBody successor zero (HOL.subst images first) (HOL.subst images offset) := by
  simp only [sumBoundBody, HOL.subst, subst_weakenCtx, subst_weaken, Subst.lift]

theorem sumBoundBody_rename (images : Rename Base Γ Ξ) (first offset : Term Const Γ number) :
    HOL.rename images (sumBoundBody successor zero first offset) =
      sumBoundBody successor zero (HOL.rename images first) (HOL.rename images offset) := by
  simp only [sumBoundBody, HOL.rename, rename_weakenCtx, ExtDerivation.rename_weaken, Rename.lift]

def sumBoundProgram (offset : Term Const Γ number) : Term Const Γ (number ⇒ .prop) :=
  .lam (sumBoundBody successor zero (.var .vz) (weaken offset))

theorem sumBoundProgram_rename (images : Rename Base Γ Ξ) (offset : Term Const Γ number) :
    HOL.rename images (sumBoundProgram successor zero offset) =
      sumBoundProgram successor zero (HOL.rename images offset) := by
  simp only [sumBoundProgram, HOL.rename, sumBoundBody_rename, ExtDerivation.rename_weaken, Rename.lift]

def sumBoundProgram_beta {assumptions : List (Formula Const Γ)} (first offset : Term Const Γ number) :
    ProofSyntax Const assumptions (.eq (.app (sumBoundProgram successor zero offset) first)
      (sumBoundBody successor zero first offset)) := by
  apply ProofSyntax.castIndices rfl ?_
    (.beta first (sumBoundBody successor zero (.var .vz) (weaken offset)))
  simp only [instantiate, sumBoundBody_subst, HOL.subst, Subst.single, PredicateFixedPoint.subst_single_weaken]
  rfl

theorem sumBoundProgram_beta_free {assumptions : List (Formula Const Γ)} (first offset : Term Const Γ number) :
    (sumBoundProgram_beta successor zero (assumptions := assumptions) first offset).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr trivial

def sumBoundAt {assumptions : List (Formula Const Γ)} (first offset result : Term Const Γ number)
    (bound : ProofSyntax Const assumptions (sumBoundBody successor zero first offset)) :
    ProofSyntax Const assumptions (.imp
      (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) offset) result)
      (.not (.app (.app (weakenCtx Γ (less successor)) result) first))) := by
  apply ProofSyntax.castIndices rfl ?_ (.allE result bound)
  simp only [instantiate, HOL.subst, Subst.single, subst_weakenCtx, PredicateFixedPoint.subst_single_weaken]

theorem sumBoundAt_free {assumptions : List (Formula Const Γ)} (first offset result : Term Const Γ number)
    (bound : ProofSyntax Const assumptions (sumBoundBody successor zero first offset))
    (free : bound.FunctionExtensionalityFree) :
    (sumBoundAt successor zero first offset result bound).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr free

def sumBoundBase {assumptions : List (Formula Const Γ)} (offset : Term Const Γ number)
    (separate : ProofSyntax Const assumptions
      (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor))) :
    ProofSyntax Const assumptions (sumBoundBody successor zero (weakenCtx Γ zero) offset) :=
  ProofSyntax.allI <| ProofSyntax.impI <| ProofSyntax.notI <|
    lessZeroRefute successor zero (.var .vz)
      (weakenPrepend2 _ _ (separation_rename successor zero Rename.weaken) separate) (.hyp 0)

theorem sumBoundBase_free {assumptions : List (Formula Const Γ)} (offset : Term Const Γ number)
    (separate : ProofSyntax Const assumptions
      (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (free : separate.FunctionExtensionalityFree) :
    (sumBoundBase successor zero offset separate).FunctionExtensionalityFree :=
  lessZeroRefute_free _ _ _ _ _ (weakenPrepend2_free _ _ _ free) trivial

def sumBoundSuccessorRefute {assumptions : List (Formula Const Γ)} (first offset result : Term Const Γ number)
    (bound : ProofSyntax Const assumptions (sumBoundBody successor zero first offset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (present : ProofSyntax Const assumptions
      (.app (.app (.app (weakenCtx Γ (sum zero successor)) (.app (weakenCtx Γ successor) first)) offset) result))
    (smaller : ProofSyntax Const assumptions
      (.app (.app (weakenCtx Γ (less successor)) result) (.app (weakenCtx Γ successor) first))) :
    ProofSyntax Const assumptions .bot := by
  apply ProofSyntax.exE (sumLeftSuccessor successor zero first offset result present)
  let body : Formula Const (number :: Γ) :=
    .and (.eq (weaken result) (.app (weakenCtx _ successor) (.var .vz)))
      (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken first)) (weaken offset)) (.var .vz))
  let hyps := body :: weakenHyps assumptions
  have given : ProofSyntax Const hyps body := .hyp 0
  have bound' : ProofSyntax Const hyps (sumBoundBody successor zero (weaken first) (weaken offset)) :=
    weakenPrepend1 body (sumBoundBody_rename successor zero Rename.weaken first offset) bound
  have injective' : ProofSyntax Const hyps (NaturalNumeralProofs.injectivity (weakenCtx (number :: Γ) successor)) :=
    weakenPrepend1 body (injectivity_rename successor Rename.weaken) injective
  have smaller' : ProofSyntax Const hyps
      (.app (.app (weakenCtx _ (less successor)) (weaken result)) (.app (weakenCtx _ successor) (weaken first))) :=
    weakenPrepend1 body (by simp only [HOL.rename, weaken, rename_weakenCtx]) smaller
  have atSuccessor : ProofSyntax Const hyps (.app (.app (weakenCtx _ (less successor))
      (.app (weakenCtx _ successor) (.var .vz))) (.app (weakenCtx _ successor) (weaken first))) :=
    .impE (.eqPropEL (.eqApp (.app (weakenCtx _ successor) (weaken first))
      (.eqAppArg (weakenCtx _ (less successor)) (.andEL given)))) smaller'
  exact .notE (.impE (sumBoundAt successor zero (weaken first) (weaken offset) (.var .vz) bound') (.andER given))
    (lessSuccessorCancel successor (.var .vz) (weaken first) injective' atSuccessor)

theorem sumBoundSuccessorRefute_free {assumptions : List (Formula Const Γ)} (first offset result : Term Const Γ number)
    (bound : ProofSyntax Const assumptions (sumBoundBody successor zero first offset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (present : ProofSyntax Const assumptions
      (.app (.app (.app (weakenCtx Γ (sum zero successor)) (.app (weakenCtx Γ successor) first)) offset) result))
    (smaller : ProofSyntax Const assumptions
      (.app (.app (weakenCtx Γ (less successor)) result) (.app (weakenCtx Γ successor) first)))
    (boundFree : bound.FunctionExtensionalityFree) (injectiveFree : injective.FunctionExtensionalityFree)
    (presentFree : present.FunctionExtensionalityFree) (smallerFree : smaller.FunctionExtensionalityFree) :
    (sumBoundSuccessorRefute successor zero first offset result bound injective present smaller).FunctionExtensionalityFree :=
  ⟨sumLeftSuccessor_free _ _ _ _ _ _ presentFree,
    ⟨sumBoundAt_free _ _ _ _ _ _ (weakenPrepend1_free _ _ boundFree), trivial⟩,
    lessSuccessorCancel_free _ _ _ _ _ (weakenPrepend1_free _ _ injectiveFree)
      ⟨trivial, weakenPrepend1_free _ _ smallerFree⟩⟩

def sumBoundStep {assumptions : List (Formula Const Γ)} (first offset : Term Const Γ number)
    (bound : ProofSyntax Const assumptions (sumBoundBody successor zero first offset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor))) :
    ProofSyntax Const assumptions (sumBoundBody successor zero (.app (weakenCtx Γ successor) first) offset) :=
  ProofSyntax.allI <| ProofSyntax.impI <| ProofSyntax.notI <| by
    let first' : Term Const (number :: Γ) number := weaken first
    let offset' : Term Const (number :: Γ) number := weaken offset
    let sumClaim := Term.app (.app (.app (weakenCtx _ (sum zero successor))
      (.app (weakenCtx _ successor) first')) offset') (.var .vz)
    let lessClaim := Term.app (.app (weakenCtx _ (less successor)) (.var .vz)) (.app (weakenCtx _ successor) first')
    let hyps := lessClaim :: sumClaim :: weakenHyps assumptions
    have bound' : ProofSyntax Const hyps (sumBoundBody successor zero first' offset') :=
      weakenPrepend2 sumClaim lessClaim (sumBoundBody_rename successor zero Rename.weaken first offset) bound
    have injective' : ProofSyntax Const hyps (NaturalNumeralProofs.injectivity (weakenCtx (number :: Γ) successor)) :=
      weakenPrepend2 sumClaim lessClaim (injectivity_rename successor Rename.weaken) injective
    apply ProofSyntax.castIndices ?_ rfl
      (sumBoundSuccessorRefute successor zero first' offset' (.var .vz) bound' injective' (.hyp 1) (.hyp 0))
    simp only [hyps, sumClaim, lessClaim, first', offset', weaken, HOL.rename, rename_weakenCtx]

theorem sumBoundStep_free {assumptions : List (Formula Const Γ)} (first offset : Term Const Γ number)
    (bound : ProofSyntax Const assumptions (sumBoundBody successor zero first offset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (boundFree : bound.FunctionExtensionalityFree) (injectiveFree : injective.FunctionExtensionalityFree) :
    (sumBoundStep successor zero first offset bound injective).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr <|
    sumBoundSuccessorRefute_free _ _ _ _ _ _ _ _ _
      (weakenPrepend2_free _ _ _ boundFree) (weakenPrepend2_free _ _ _ injectiveFree) trivial trivial

def sumBound {assumptions : List (Formula Const Γ)} (first offset : Term Const Γ number)
    (separate : ProofSyntax Const assumptions
      (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor))) :
    ProofSyntax Const assumptions (sumBoundBody successor zero first offset) :=
  inductionOverProgram successor zero
    (sumBoundProgram successor zero offset) (sumBoundProgram successor zero (weaken offset))
    (sumBoundProgram_rename successor zero Rename.weaken offset)
    (fun x => sumBoundBody successor zero x offset)
    (fun x => sumBoundBody successor zero x (weaken offset))
    (fun x => sumBoundProgram_beta successor zero x offset)
    (fun _ x => sumBoundProgram_beta successor zero x (weaken offset))
    first principle (sumBoundBase successor zero offset separate)
    (fun _ hhyps prev =>
      sumBoundStep successor zero (.var .vz) (weaken offset) prev
        (hhyps ▸ weakenPrepend1 _ (injectivity_rename successor Rename.weaken) injective))

theorem sumBound_free {assumptions : List (Formula Const Γ)} (first offset : Term Const Γ number)
    (separate : ProofSyntax Const assumptions
      (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (separateFree : separate.FunctionExtensionalityFree) (injectiveFree : injective.FunctionExtensionalityFree)
    (principleFree : principle.FunctionExtensionalityFree) :
    (sumBound successor zero first offset separate injective principle).FunctionExtensionalityFree :=
  inductionOverProgram_free _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => sumBoundProgram_beta_free _ _ _ _)
    (fun _ _ => sumBoundProgram_beta_free _ _ _ _)
    principleFree (sumBoundBase_free _ _ _ _ separateFree)
    (fun _ hhyps _ hprev => by
      cases hhyps
      exact sumBoundStep_free _ _ _ _ _ _ hprev (weakenPrepend1_free _ _ injectiveFree))

#print axioms inductionAt_free
#print axioms sumBoundBase
#print axioms sumBoundSuccessorRefute
#print axioms sumBoundSuccessorRefute_free
#print axioms sumBoundStep_free
#print axioms sumBound
#print axioms sumBound_free

/-! ## Offset uniqueness for successor sums (`sumUnique`) -/

def sumUniqueBody (first leftOffset rightOffset : Term Const Γ number) : Formula Const Γ :=
  .all (.imp (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken first)) (weaken leftOffset)) (.var .vz))
    (.imp (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken first)) (weaken rightOffset)) (.var .vz))
      (.eq (weaken leftOffset) (weaken rightOffset))))

theorem sumUniqueBody_subst (images : Subst Const Γ Ξ) (first leftOffset rightOffset : Term Const Γ number) :
    HOL.subst images (sumUniqueBody successor zero first leftOffset rightOffset) =
      sumUniqueBody successor zero (HOL.subst images first) (HOL.subst images leftOffset) (HOL.subst images rightOffset) := by
  simp only [sumUniqueBody, HOL.subst, subst_weakenCtx, subst_weaken, Subst.lift]

theorem sumUniqueBody_rename (images : Rename Base Γ Ξ) (first leftOffset rightOffset : Term Const Γ number) :
    HOL.rename images (sumUniqueBody successor zero first leftOffset rightOffset) =
      sumUniqueBody successor zero (HOL.rename images first) (HOL.rename images leftOffset) (HOL.rename images rightOffset) := by
  simp only [sumUniqueBody, HOL.rename, rename_weakenCtx, ExtDerivation.rename_weaken, Rename.lift]

def sumUniqueProgram (leftOffset rightOffset : Term Const Γ number) : Term Const Γ (number ⇒ .prop) :=
  .lam (sumUniqueBody successor zero (.var .vz) (weaken leftOffset) (weaken rightOffset))

theorem sumUniqueProgram_rename (images : Rename Base Γ Ξ) (leftOffset rightOffset : Term Const Γ number) :
    HOL.rename images (sumUniqueProgram successor zero leftOffset rightOffset) =
      sumUniqueProgram successor zero (HOL.rename images leftOffset) (HOL.rename images rightOffset) := by
  simp only [sumUniqueProgram, HOL.rename, sumUniqueBody_rename, ExtDerivation.rename_weaken, Rename.lift]

def sumUniqueProgram_beta {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset : Term Const Γ number) :
    ProofSyntax Const assumptions (.eq (.app (sumUniqueProgram successor zero leftOffset rightOffset) first)
      (sumUniqueBody successor zero first leftOffset rightOffset)) := by
  apply ProofSyntax.castIndices rfl ?_
    (.beta first (sumUniqueBody successor zero (.var .vz) (weaken leftOffset) (weaken rightOffset)))
  simp only [instantiate, sumUniqueBody_subst, HOL.subst, Subst.single, PredicateFixedPoint.subst_single_weaken]
  rfl

theorem sumUniqueProgram_beta_free {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset : Term Const Γ number) :
    (sumUniqueProgram_beta successor zero (assumptions := assumptions) first leftOffset rightOffset).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr trivial

def sumUniqueAt {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset result : Term Const Γ number)
    (unique : ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset)) :
    ProofSyntax Const assumptions (.imp
      (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) leftOffset) result)
      (.imp (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) rightOffset) result)
        (.eq leftOffset rightOffset))) := by
  apply ProofSyntax.castIndices rfl ?_ (.allE result unique)
  simp only [instantiate, HOL.subst, Subst.single, subst_weakenCtx, PredicateFixedPoint.subst_single_weaken]

theorem sumUniqueAt_free {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset result : Term Const Γ number)
    (unique : ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset))
    (free : unique.FunctionExtensionalityFree) :
    (sumUniqueAt successor zero first leftOffset rightOffset result unique).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr free

def sumUniqueBase {assumptions : List (Formula Const Γ)} (leftOffset rightOffset : Term Const Γ number) :
    ProofSyntax Const assumptions (sumUniqueBody successor zero (weakenCtx Γ zero) leftOffset rightOffset) :=
  ProofSyntax.allI <| ProofSyntax.impI <| ProofSyntax.impI <|
    .eqTrans (sumZeroReflect successor zero (weaken leftOffset) (.var .vz) (.hyp 1))
      (.eqSymm (sumZeroReflect successor zero (weaken rightOffset) (.var .vz) (.hyp 0)))

theorem sumUniqueBase_free {assumptions : List (Formula Const Γ)} (leftOffset rightOffset : Term Const Γ number) :
    (sumUniqueBase successor zero (assumptions := assumptions) leftOffset rightOffset).FunctionExtensionalityFree :=
  ⟨sumZeroReflect_free _ _ _ _ _ trivial, sumZeroReflect_free _ _ _ _ _ trivial⟩

#print axioms sumUniqueBase_free

def sumUniqueSuccessorPoint {assumptions : List (Formula Const Γ)}
    (first leftOffset rightOffset result : Term Const Γ number)
    (unique : ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (left : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor))
      (.app (weakenCtx Γ successor) first)) leftOffset) result))
    (right : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor))
      (.app (weakenCtx Γ successor) first)) rightOffset) result)) :
    ProofSyntax Const assumptions (.eq leftOffset rightOffset) := by
  apply ProofSyntax.exE (sumLeftSuccessor successor zero first leftOffset result left)
  let leftBody : Formula Const (number :: Γ) :=
    .and (.eq (weaken result) (.app (weakenCtx _ successor) (.var .vz)))
      (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken first)) (weaken leftOffset)) (.var .vz))
  let leftHyps := leftBody :: weakenHyps assumptions
  have leftGiven : ProofSyntax Const leftHyps leftBody := .hyp 0
  have right' : ProofSyntax Const leftHyps (.app (.app (.app (weakenCtx _ (sum zero successor))
      (.app (weakenCtx _ successor) (weaken first))) (weaken rightOffset)) (weaken result)) :=
    weakenPrepend1 leftBody (by simp only [HOL.rename, weaken, rename_weakenCtx]) right
  have unique' : ProofSyntax Const leftHyps
      (sumUniqueBody successor zero (weaken first) (weaken leftOffset) (weaken rightOffset)) :=
    weakenPrepend1 leftBody (sumUniqueBody_rename successor zero Rename.weaken first leftOffset rightOffset) unique
  have injective' : ProofSyntax Const leftHyps
      (NaturalNumeralProofs.injectivity (weakenCtx (number :: Γ) successor)) :=
    weakenPrepend1 leftBody (injectivity_rename successor Rename.weaken) injective
  apply ProofSyntax.exE (sumLeftSuccessor successor zero (weaken first) (weaken rightOffset) (weaken result) right')
  let rightBody : Formula Const (number :: number :: Γ) :=
    .and (.eq (weaken (weaken result)) (.app (weakenCtx _ successor) (.var .vz)))
      (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken (weaken first)))
        (weaken (weaken rightOffset))) (.var .vz))
  let hyps := rightBody :: weakenHyps leftHyps
  have rightGiven : ProofSyntax Const hyps rightBody := .hyp 0
  have leftGiven' : ProofSyntax Const hyps
      (.and (.eq (weaken (weaken result)) (.app (weakenCtx _ successor) (.var (.vs .vz))))
        (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken (weaken first)))
          (weaken (weaken leftOffset))) (.var (.vs .vz)))) :=
    weakenPrepend1 rightBody (by simp only [leftBody, HOL.rename, rename_weakenCtx, Rename.weaken, weaken]) leftGiven
  have unique'' : ProofSyntax Const hyps
      (sumUniqueBody successor zero (weaken (weaken first)) (weaken (weaken leftOffset))
        (weaken (weaken rightOffset))) :=
    weakenPrepend1 rightBody (sumUniqueBody_rename successor zero Rename.weaken (weaken first) (weaken leftOffset) (weaken rightOffset)) unique'
  have injective'' : ProofSyntax Const hyps
      (NaturalNumeralProofs.injectivity (weakenCtx (number :: number :: Γ) successor)) :=
    weakenPrepend1 rightBody (injectivity_rename successor Rename.weaken) injective'
  have samePredecessor : ProofSyntax Const hyps (.eq (.var (.vs .vz)) (.var .vz)) :=
    .impE (.eqPropEL (NaturalNumeralProofs.successorEquality (weakenCtx _ successor)
      (.var (.vs .vz)) (.var .vz) injective''))
      (.eqTrans (.eqSymm (.andEL leftGiven')) (.andEL rightGiven))
  have rightAtLeft : ProofSyntax Const hyps
      (.app (.app (.app (weakenCtx _ (sum zero successor)) (weaken (weaken first)))
        (weaken (weaken rightOffset))) (.var (.vs .vz))) :=
    .impE (.eqPropER (.eqAppArg (.app (.app (weakenCtx _ (sum zero successor)) (weaken (weaken first)))
      (weaken (weaken rightOffset))) samePredecessor)) (.andER rightGiven)
  exact .impE (.impE (sumUniqueAt successor zero (weaken (weaken first)) (weaken (weaken leftOffset))
    (weaken (weaken rightOffset)) (.var (.vs .vz)) unique'') (.andER leftGiven')) rightAtLeft

theorem sumUniqueSuccessorPoint_free {assumptions : List (Formula Const Γ)}
    (first leftOffset rightOffset result : Term Const Γ number)
    (unique : ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (left : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor))
      (.app (weakenCtx Γ successor) first)) leftOffset) result))
    (right : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor))
      (.app (weakenCtx Γ successor) first)) rightOffset) result))
    (uniqueFree : unique.FunctionExtensionalityFree) (injectiveFree : injective.FunctionExtensionalityFree)
    (leftFree : left.FunctionExtensionalityFree) (rightFree : right.FunctionExtensionalityFree) :
    (sumUniqueSuccessorPoint successor zero first leftOffset rightOffset result unique injective left right).FunctionExtensionalityFree :=
  ⟨sumLeftSuccessor_free _ _ _ _ _ _ leftFree,
    sumLeftSuccessor_free _ _ _ _ _ _ (weakenPrepend1_free _ _ rightFree),
    ⟨⟨sumUniqueAt_free _ _ _ _ _ _ _ (weakenPrepend1_free _ _ (weakenPrepend1_free _ _ uniqueFree)),
      weakenPrepend1_free _ _ trivial⟩,
     ⟨NaturalNumeralProofs.successorEquality_free _ _ _ _ (weakenPrepend1_free _ _ (weakenPrepend1_free _ _ injectiveFree)),
      ⟨weakenPrepend1_free _ _ trivial, trivial⟩⟩,
     trivial⟩⟩

#print axioms sumUniqueSuccessorPoint
#print axioms sumUniqueSuccessorPoint_free

def sumUniqueStep {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset : Term Const Γ number)
    (unique : ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor))) :
    ProofSyntax Const assumptions (sumUniqueBody successor zero (.app (weakenCtx Γ successor) first)
      leftOffset rightOffset) :=
  ProofSyntax.allI <| ProofSyntax.impI <| ProofSyntax.impI <| by
    let first' : Term Const (number :: Γ) number := weaken first
    let leftOffset' : Term Const (number :: Γ) number := weaken leftOffset
    let rightOffset' : Term Const (number :: Γ) number := weaken rightOffset
    let leftClaim := Term.app (.app (.app (weakenCtx _ (sum zero successor))
      (.app (weakenCtx _ successor) first')) leftOffset') (.var .vz)
    let rightClaim := Term.app (.app (.app (weakenCtx _ (sum zero successor))
      (.app (weakenCtx _ successor) first')) rightOffset') (.var .vz)
    let hyps := rightClaim :: leftClaim :: weakenHyps assumptions
    have unique' : ProofSyntax Const hyps (sumUniqueBody successor zero first' leftOffset' rightOffset') :=
      weakenPrepend2 leftClaim rightClaim (sumUniqueBody_rename successor zero Rename.weaken first leftOffset rightOffset) unique
    have injective' : ProofSyntax Const hyps
        (NaturalNumeralProofs.injectivity (weakenCtx (number :: Γ) successor)) :=
      weakenPrepend2 leftClaim rightClaim (injectivity_rename successor Rename.weaken) injective
    apply ProofSyntax.castIndices ?_ rfl
      (sumUniqueSuccessorPoint successor zero first' leftOffset' rightOffset' (.var .vz) unique' injective' (.hyp 1) (.hyp 0))
    simp only [hyps, leftClaim, rightClaim, first', leftOffset', rightOffset', weaken, HOL.rename, rename_weakenCtx]

theorem sumUniqueStep_free {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset : Term Const Γ number)
    (unique : ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (uniqueFree : unique.FunctionExtensionalityFree) (injectiveFree : injective.FunctionExtensionalityFree) :
    (sumUniqueStep successor zero first leftOffset rightOffset unique injective).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr <|
    sumUniqueSuccessorPoint_free _ _ _ _ _ _ _ _ _ _
      (weakenPrepend2_free _ _ _ uniqueFree) (weakenPrepend2_free _ _ _ injectiveFree) trivial trivial

def sumUnique {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset : Term Const Γ number)
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor))) :
    ProofSyntax Const assumptions (sumUniqueBody successor zero first leftOffset rightOffset) :=
  inductionOverProgram successor zero
    (sumUniqueProgram successor zero leftOffset rightOffset)
    (sumUniqueProgram successor zero (weaken leftOffset) (weaken rightOffset))
    (sumUniqueProgram_rename successor zero Rename.weaken leftOffset rightOffset)
    (fun x => sumUniqueBody successor zero x leftOffset rightOffset)
    (fun x => sumUniqueBody successor zero x (weaken leftOffset) (weaken rightOffset))
    (fun x => sumUniqueProgram_beta successor zero x leftOffset rightOffset)
    (fun _ x => sumUniqueProgram_beta successor zero x (weaken leftOffset) (weaken rightOffset))
    first principle (sumUniqueBase successor zero leftOffset rightOffset)
    (fun _ hhyps prev =>
      sumUniqueStep successor zero (.var .vz) (weaken leftOffset) (weaken rightOffset) prev
        (hhyps ▸ weakenPrepend1 _ (injectivity_rename successor Rename.weaken) injective))

theorem sumUnique_free {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset : Term Const Γ number)
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (injectiveFree : injective.FunctionExtensionalityFree) (principleFree : principle.FunctionExtensionalityFree) :
    (sumUnique successor zero first leftOffset rightOffset injective principle).FunctionExtensionalityFree :=
  inductionOverProgram_free _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ => sumUniqueProgram_beta_free _ _ _ _ _)
    (fun _ _ => sumUniqueProgram_beta_free _ _ _ _ _)
    principleFree (sumUniqueBase_free _ _ _ _)
    (fun _ hhyps _ hprev => by
      cases hhyps
      exact sumUniqueStep_free _ _ _ _ _ _ _ hprev (weakenPrepend1_free _ _ injectiveFree))

def sumExcludesLeft {assumptions : List (Formula Const Γ)} (first offset result : Term Const Γ number)
    (separate : ProofSyntax Const assumptions
      (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (present : ProofSyntax Const assumptions
      (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) offset) result)) :
    ProofSyntax Const assumptions (.not (.app (.app (weakenCtx Γ (less successor)) result) first)) :=
  .impE (sumBoundAt successor zero first offset result (sumBound successor zero first offset separate injective principle)) present

theorem sumExcludesLeft_free {assumptions : List (Formula Const Γ)} (first offset result : Term Const Γ number)
    (separate : ProofSyntax Const assumptions
      (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (present : ProofSyntax Const assumptions
      (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) offset) result))
    (separateFree : separate.FunctionExtensionalityFree) (injectiveFree : injective.FunctionExtensionalityFree)
    (principleFree : principle.FunctionExtensionalityFree) (presentFree : present.FunctionExtensionalityFree) :
    (sumExcludesLeft successor zero first offset result separate injective principle present).FunctionExtensionalityFree :=
  ⟨sumBoundAt_free _ _ _ _ _ _ (sumBound_free _ _ _ _ _ _ _ separateFree injectiveFree principleFree), presentFree⟩

def sumOffsetUnique {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset result : Term Const Γ number)
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (left : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) leftOffset) result))
    (right : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) rightOffset) result)) :
    ProofSyntax Const assumptions (.eq leftOffset rightOffset) :=
  .impE (.impE (sumUniqueAt successor zero first leftOffset rightOffset result
    (sumUnique successor zero first leftOffset rightOffset injective principle)) left) right

theorem sumOffsetUnique_free {assumptions : List (Formula Const Γ)} (first leftOffset rightOffset result : Term Const Γ number)
    (injective : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor)))
    (principle : ProofSyntax Const assumptions
      (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor)))
    (left : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) leftOffset) result))
    (right : ProofSyntax Const assumptions (.app (.app (.app (weakenCtx Γ (sum zero successor)) first) rightOffset) result))
    (injectiveFree : injective.FunctionExtensionalityFree) (principleFree : principle.FunctionExtensionalityFree)
    (leftFree : left.FunctionExtensionalityFree) (rightFree : right.FunctionExtensionalityFree) :
    (sumOffsetUnique successor zero first leftOffset rightOffset result injective principle left right).FunctionExtensionalityFree :=
  ⟨⟨sumUniqueAt_free _ _ _ _ _ _ _ (sumUnique_free _ _ _ _ _ _ _ injectiveFree principleFree), leftFree⟩, rightFree⟩

#print axioms sumUnique
#print axioms sumUnique_free
#print axioms sumExcludesLeft
#print axioms sumExcludesLeft_free
#print axioms sumOffsetUnique
#print axioms sumOffsetUnique_free

/-- Retained arithmetic inputs shared by recursive position proofs. -/
structure PeanoEvidence (assumptions : List (Formula Const Γ)) where
  separation : ProofSyntax Const assumptions
    (NaturalNumeralProofs.separation (weakenCtx Γ zero) (weakenCtx Γ successor))
  injectivity : ProofSyntax Const assumptions (NaturalNumeralProofs.injectivity (weakenCtx Γ successor))
  induction : ProofSyntax Const assumptions
    (NaturalRecursionProofs.inductionPrinciple (weakenCtx Γ zero) (weakenCtx Γ successor))

namespace PeanoEvidence
variable {successor zero} {assumptions : List (Formula Const Γ)}

def Free (evidence : PeanoEvidence successor zero assumptions) : Prop :=
  evidence.separation.FunctionExtensionalityFree ∧ evidence.injectivity.FunctionExtensionalityFree ∧
    evidence.induction.FunctionExtensionalityFree

def prepend (evidence : PeanoEvidence successor zero assumptions) (formula : Formula Const Γ) :
    PeanoEvidence successor zero (formula :: assumptions) where
  separation := evidence.separation.prepend formula
  injectivity := evidence.injectivity.prepend formula
  induction := evidence.induction.prepend formula

theorem prepend_free (evidence : PeanoEvidence successor zero assumptions) (formula : Formula Const Γ)
    (free : evidence.Free) : (evidence.prepend formula).Free :=
  ⟨(ProofSyntax.functionExtensionalityFree_mono _ _).mpr free.1,
    (ProofSyntax.functionExtensionalityFree_mono _ _).mpr free.2.1,
    (ProofSyntax.functionExtensionalityFree_mono _ _).mpr free.2.2⟩

def rename (evidence : PeanoEvidence successor zero assumptions) (images : Rename Base Γ Ξ) :
    PeanoEvidence successor zero (assumptions.map (HOL.rename images)) where
  separation := ProofSyntax.castIndices rfl (separation_rename successor zero images)
    (ProofSyntax.rename images evidence.separation)
  injectivity := ProofSyntax.castIndices rfl (injectivity_rename successor images)
    (ProofSyntax.rename images evidence.injectivity)
  induction := ProofSyntax.castIndices rfl (induction_rename successor zero images)
    (ProofSyntax.rename images evidence.induction)

theorem rename_free (evidence : PeanoEvidence successor zero assumptions) (images : Rename Base Γ Ξ)
    (free : evidence.Free) : (evidence.rename images).Free := by
  simpa only [Free, rename, ProofSyntax.functionExtensionalityFree_castIndices,
    ProofSyntax.functionExtensionalityFree_rename] using free

end PeanoEvidence

#print axioms PeanoEvidence.rename_free

end Mettapedia.Logic.HOL.SuccessorOrder
