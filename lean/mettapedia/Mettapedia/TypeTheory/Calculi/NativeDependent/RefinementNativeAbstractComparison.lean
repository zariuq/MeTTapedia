module

public import Mettapedia.TypeTheory.ContextualPiEta
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementNativeAbstractScope
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementJudgmentInterpretation
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementAbstractJudgmentInterpretation

/-!
# The native refinement interpreter as a local-model instance

Primitive declarations keep their exact supplied meanings and complete
mixed parameter scopes. Mutual structural recursion compares all authored
types, terms and predicates, including guarded refinement, higher-order
propositions and full dependent sum motives. Context and substitution
evaluation are then compared through actual guarded assembly. Declaration
realization transfers only after these comparisons have been proved.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.NativeDependent.Refinement

open _root_.CategoryTheory
open ContextualModelTelescopes NativeLocalTypeFormers
open ContextualProductComparison (selfExtend)
open Mettapedia.GSLT.Topos
open DisplayedPresheafComprehension
open External (bindResult)

universe u v x y
variable {S : Symbols.{v}} {C : Type u} [Category.{u} C]

namespace ModelData

private theorem compareBindings {Input : Type x} {Output : Type y}
    {first second : Option Input} {left right : Input → Option Output}
    (inputs : first = second) (continuations : ∀ value, left value = right value) :
    bindResult first left = bindResult second right := by
  cases inputs
  exact congrArg (bindResult first) (funext continuations)

/-- Header conversion retains the exact primitive family, section and
predicate. The independent parser is not a field of these data. -/
noncomputable def toAbstract (model : ModelData S C) :
    Abstract.ModelData S (NativeModel C) (PresheafNativePredicateModel.model C) where
  typeParameters symbol := NativeAbstractScope.toGeneric (model.typeParameters symbol)
  typeFamily := model.typeFamily
  termParameters symbol := NativeAbstractScope.toGeneric (model.termParameters symbol)
  termType := model.termType
  termValue := model.termValue
  predicateParameters symbol := NativeAbstractScope.toGeneric (model.predicateParameters symbol)
  predicateValue := model.predicateValue

private theorem lambda_compare (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (body : Option (NativeValue ((NativeModel C).toCwf.ext P A))) :
    Abstract.ModelData.lambda? (PresheafNativePredicateModel.model C) A B body =
      model.lambda? A B body := rfl

private theorem application_compare (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (function argument : Option (NativeValue P)) :
    Abstract.ModelData.application? (PresheafNativePredicateModel.model C) A B function argument =
      model.application? A B function argument := rfl

private theorem pair_compare (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (first second : Option (NativeValue P)) :
    Abstract.ModelData.pair? (PresheafNativePredicateModel.model C) A B first second =
      model.pair? A B first second := rfl

private theorem first_compare (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (pair : Option (NativeValue P)) :
    Abstract.ModelData.first? (PresheafNativePredicateModel.model C) A B pair =
      model.first? A B pair := rfl

private theorem second_compare (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (pair : Option (NativeValue P)) :
    Abstract.ModelData.second? (PresheafNativePredicateModel.model C) A B pair =
      model.second? A B pair := rfl

section SumComparison

attribute [local irreducible] NativeLocalSumElimination.stableSums
  ContextualSumComprehension.pack ContextualSumComprehension.eliminate

private theorem sumEliminate_compare (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (M : NativeType ((NativeModel C).toCwf.ext P (model.sums.operations.sigma A B)))
    (branch : Option (NativeValue ((NativeModel C).toCwf.ext
      ((NativeModel C).toCwf.ext P A) B))) (pair : Option (NativeValue P)) :
    Abstract.ModelData.sumEliminate? (PresheafNativePredicateModel.model C) A B M branch pair =
      model.sumEliminate? A B M branch pair := rfl

end SumComparison

set_option backward.isDefEq.respectTransparency false in
/-- The local guard is equivalent to actual section membership at every
world, so the two checkers retain exactly the same inhabitant. -/
theorem refine_compare {P : Cᵒᵖ ⥤ Type u} (A : NativeType P)
    (predicate : Subfunctor (totalSpace A.decoded)) (result : Option (NativeValue P)) :
    Abstract.ModelData.refine? (PresheafNativePredicateModel.model C) A predicate result =
      refine? A predicate result := by
  classical
  change bindResult (check? result A) (fun value =>
      if guard : predicate.preimage (selfExtend (NativeModel C).toCwf value) = ⊤ then
        some (⟨PresheafNativeStableRefinement.chosen A predicate,
          PresheafNativeStableRefinement.intro A predicate value
            ((PresheafNativePredicateCapabilities.section_guard_iff A predicate value).mp guard)⟩ : NativeValue P)
      else none) =
    bindResult (check? result A) (fun value =>
      if satisfies : ∀ world (base : P.obj world),
          (⟨base, value.val { obj := world, val := base }⟩ : (totalSpace A.decoded).obj world) ∈ predicate.obj world then
        some (⟨PresheafNativeStableRefinement.chosen A predicate,
          PresheafNativeStableRefinement.intro A predicate value satisfies⟩ : NativeValue P) else none)
  apply congrArg (bindResult (check? result A))
  funext value
  by_cases guard : predicate.preimage (selfExtend (NativeModel C).toCwf value) = ⊤
  · have satisfies := (PresheafNativePredicateCapabilities.section_guard_iff A predicate value).mp guard
    rw [dite_eq_left guard, dite_eq_left satisfies]
  · have absent : ¬ ∀ world (base : P.obj world),
        (⟨base, value.val { obj := world, val := base }⟩ : (totalSpace A.decoded).obj world) ∈ predicate.obj world := by
      intro satisfies
      exact guard ((PresheafNativePredicateCapabilities.section_guard_iff A predicate value).mpr satisfies)
    rw [dite_eq_right guard, dite_eq_right absent]

private theorem forget_compare {P : Cᵒᵖ ⥤ Type u} (A : NativeType P)
    (predicate : Subfunctor (totalSpace A.decoded)) (result : Option (NativeValue P)) :
    Abstract.ModelData.forget? (PresheafNativePredicateModel.model C) A predicate result =
      forget? A predicate result := rfl

set_option backward.isDefEq.respectTransparency false in
mutual

theorem evaluateType_compare (model : ModelData S C) : {n : Nat} →
    (type : TypeExpr S n) → (scope : Scope C n) →
      model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) type =
        model.evaluateType scope type
  | _, .family symbol arguments, scope => by
      change bindResult ((NativeAbstractScope.toGenericData (model.typeParameters symbol).2).assemble?
        (fun index => model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) (arguments index)))
        (fun arguments => some (model.familyAt symbol arguments)) = _
      have argumentReads : (fun index => model.toAbstract.evaluateTerm
          (NativeAbstractScope.toGeneric scope) (arguments index)) =
          (fun index => model.evaluateTerm scope (arguments index)) := by
        funext index
        exact evaluateTerm_compare model (arguments index) scope
      rw [argumentReads, NativeAbstractScope.assembly_compare]
      rfl
  | _, .propositions, scope => rfl
  | _, .pi domain body, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => some (model.products.pi A B))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      rfl
  | _, .sigma domain body, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => some (model.sums.operations.sigma A B))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      rfl
  | _, .comprehension domain predicate, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluatePredicate
          ((NativeAbstractScope.toGeneric scope).snoc A) predicate)
          (fun φ => some (PresheafNativeStableRefinement.chosen A φ))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluatePredicate_compare model predicate (scope.snoc A))
      intro predicate
      rfl

theorem evaluateTerm_compare (model : ModelData S C) : {n : Nat} →
    (term : TermExpr S n) → (scope : Scope C n) →
      model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) term =
        model.evaluateTerm scope term
  | _, .var index, scope => by
      change some ((NativeAbstractScope.toGenericData scope.2).lookup index) = some (scope.2.lookup index)
      rw [NativeAbstractScope.lookup_compare]
  | _, .primitive symbol arguments, scope => by
      change bindResult ((NativeAbstractScope.toGenericData (model.termParameters symbol).2).assemble?
        (fun index => model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) (arguments index)))
        (fun arguments => some (model.primitiveAt symbol arguments)) = _
      have argumentReads : (fun index => model.toAbstract.evaluateTerm
          (NativeAbstractScope.toGeneric scope) (arguments index)) =
          (fun index => model.evaluateTerm scope (arguments index)) := by
        funext index
        exact evaluateTerm_compare model (arguments index) scope
      rw [argumentReads, NativeAbstractScope.assembly_compare]
      rfl
  | _, .lam domain body term, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => Abstract.ModelData.lambda? (PresheafNativePredicateModel.model C) A B
            (model.toAbstract.evaluateTerm ((NativeAbstractScope.toGeneric scope).snoc A) term))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      exact (congrArg (Abstract.ModelData.lambda? (PresheafNativePredicateModel.model C) A B)
        (evaluateTerm_compare model term (scope.snoc A))).trans (lambda_compare model A B _)
  | _, .app domain body function argument, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => Abstract.ModelData.application? (PresheafNativePredicateModel.model C) A B
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) function)
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) argument))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      rw [evaluateTerm_compare model function, evaluateTerm_compare model argument, application_compare]
  | _, .pair domain body first second, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => Abstract.ModelData.pair? (PresheafNativePredicateModel.model C) A B
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) first)
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) second))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      rw [evaluateTerm_compare model first, evaluateTerm_compare model second, pair_compare]
  | _, .fst domain body pair, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => Abstract.ModelData.first? (PresheafNativePredicateModel.model C) A B
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) pair))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      rw [evaluateTerm_compare model pair, first_compare]
  | _, .snd domain body pair, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body)
          (fun B => Abstract.ModelData.second? (PresheafNativePredicateModel.model C) A B
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) pair))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      rw [evaluateTerm_compare model pair, second_compare]
  | _, .sigmaElim domain body motive branch pair, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluateType
          ((NativeAbstractScope.toGeneric scope).snoc A) body) (fun B =>
          bindResult (model.toAbstract.evaluateType
            ((NativeAbstractScope.toGeneric scope).snoc (model.sums.operations.sigma A B)) motive)
            (fun M => Abstract.ModelData.sumEliminate? (PresheafNativePredicateModel.model C) A B M
              (model.toAbstract.evaluateTerm (((NativeAbstractScope.toGeneric scope).snoc A).snoc B) branch)
              (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) pair)))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluateType_compare model body (scope.snoc A))
      intro B
      apply compareBindings
        (evaluateType_compare model motive (scope.snoc (model.sums.operations.sigma A B)))
      intro M
      exact (congrArg₂ (Abstract.ModelData.sumEliminate? (PresheafNativePredicateModel.model C) A B M)
        (evaluateTerm_compare model branch ((scope.snoc A).snoc B))
        (evaluateTerm_compare model pair scope)).trans (sumEliminate_compare model A B M _ _)
  | _, .quote predicate, scope => by
      change bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) predicate)
        (fun φ => some (⟨PresheafNativePropositionReadout.nativeOmega scope.1,
          PresheafNativePropositionReadout.nativeQuote φ⟩ : NativeValue scope.1)) = _
      rw [evaluatePredicate_compare model predicate]
      rfl
  | _, .refine domain predicate term, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluatePredicate
          ((NativeAbstractScope.toGeneric scope).snoc A) predicate)
          (fun φ => Abstract.ModelData.refine? (PresheafNativePredicateModel.model C) A φ
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) term))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluatePredicate_compare model predicate (scope.snoc A))
      intro φ
      rw [evaluateTerm_compare model term, refine_compare]
  | _, .forget domain predicate term, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluatePredicate
          ((NativeAbstractScope.toGeneric scope).snoc A) predicate)
          (fun φ => Abstract.ModelData.forget? (PresheafNativePredicateModel.model C) A φ
            (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) term))) = _
      rw [evaluateType_compare model domain scope]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluatePredicate_compare model predicate (scope.snoc A))
      intro φ
      rw [evaluateTerm_compare model term, forget_compare]

theorem evaluatePredicate_compare (model : ModelData S C) : {n : Nat} →
    (predicate : PropExpr S n) → (scope : Scope C n) →
      model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) predicate =
        model.evaluatePredicate scope predicate
  | _, .atom symbol arguments, scope => by
      change bindResult ((NativeAbstractScope.toGenericData (model.predicateParameters symbol).2).assemble?
        (fun index => model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) (arguments index)))
        (fun arguments => some (model.predicateAt symbol arguments)) = _
      have argumentReads : (fun index => model.toAbstract.evaluateTerm
          (NativeAbstractScope.toGeneric scope) (arguments index)) =
          (fun index => model.evaluateTerm scope (arguments index)) := by
        funext index
        exact evaluateTerm_compare model (arguments index) scope
      rw [argumentReads, NativeAbstractScope.assembly_compare]
      rfl
  | _, .truth, scope => rfl
  | _, .falsehood, scope => rfl
  | _, .and first second, scope => by
      change bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) first)
        (fun φ => bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) second)
          (fun ψ => some (φ ⊓ ψ))) = _
      rw [evaluatePredicate_compare model first]
      apply congrArg (bindResult (model.evaluatePredicate scope first))
      funext φ
      rw [evaluatePredicate_compare model second]
      rfl
  | _, .or first second, scope => by
      change bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) first)
        (fun φ => bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) second)
          (fun ψ => some (φ ⊔ ψ))) = _
      rw [evaluatePredicate_compare model first]
      apply congrArg (bindResult (model.evaluatePredicate scope first))
      funext φ
      rw [evaluatePredicate_compare model second]
      rfl
  | _, .implies first second, scope => by
      change bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) first)
        (fun φ => bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) second)
          (fun ψ => some (φ ⇨ ψ))) = _
      rw [evaluatePredicate_compare model first]
      apply congrArg (bindResult (model.evaluatePredicate scope first))
      funext φ
      rw [evaluatePredicate_compare model second]
      apply congrArg (bindResult (model.evaluatePredicate scope second))
      funext ψ
      exact congrArg some (himpPointwise_eq_himp φ ψ).symm
  | _, .all domain predicate, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluatePredicate
          ((NativeAbstractScope.toGeneric scope).snoc A) predicate)
          (fun φ => some (forallAlong ((NativeModel C).toCwf.wk A) φ))) = _
      rw [evaluateType_compare model domain]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluatePredicate_compare model predicate (scope.snoc A))
      intro predicate
      rfl
  | _, .exists domain predicate, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) domain)
        (fun A => bindResult (model.toAbstract.evaluatePredicate
          ((NativeAbstractScope.toGeneric scope).snoc A) predicate)
          (fun φ => some (φ.image ((NativeModel C).toCwf.wk A)))) = _
      rw [evaluateType_compare model domain]
      apply congrArg (bindResult (model.evaluateType scope domain))
      funext A
      apply compareBindings (evaluatePredicate_compare model predicate (scope.snoc A))
      intro predicate
      rfl
  | _, .holds term, scope => by
      change bindResult (check? (model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric scope) term)
        (PresheafNativePropositionReadout.nativeOmega scope.1))
        (fun term => some (PresheafNativePropositionReadout.nativeHolds term)) = _
      rw [evaluateTerm_compare model term]
      rfl
  | _, .image type, scope => by
      change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) type)
        (fun A => some ((⊤ : Subfunctor (totalSpace A.decoded)).image ((NativeModel C).toCwf.wk A))) = _
      rw [evaluateType_compare model type]
      apply congrArg (bindResult (model.evaluateType scope type))
      funext A
      exact congrArg some (Subfunctor.image_top ((NativeModel C).toCwf.wk A))

end

set_option backward.isDefEq.respectTransparency false in
theorem evaluateContext_compare (model : ModelData S C) : {n : Nat} →
    (context : ContextExpr S n) → model.toAbstract.evaluateContext context =
      (model.evaluateContext context).map NativeAbstractScope.toGeneric
  | _, .nil => rfl
  | _, .snoc previous type => by
      change bindResult (model.toAbstract.evaluateContext previous) (fun scope =>
        bindResult (model.toAbstract.evaluateType scope type) (fun A => some (scope.snoc A))) =
        (bindResult (model.evaluateContext previous) (fun scope =>
          bindResult (model.evaluateType scope type) (fun A => some (scope.snoc A)))).map
            NativeAbstractScope.toGeneric
      rw [evaluateContext_compare]
      cases previousRead : model.evaluateContext previous with
      | none => rfl
      | some scope =>
          change bindResult (model.toAbstract.evaluateType (NativeAbstractScope.toGeneric scope) type)
            (fun A => some (NativeAbstractScope.toGeneric (scope.snoc A))) =
            (bindResult (model.evaluateType scope type) (fun A => some (scope.snoc A))).map
              NativeAbstractScope.toGeneric
          rw [evaluateType_compare]
          cases model.evaluateType scope type <;> rfl
  | _, .assume previous predicate => by
      change bindResult (model.toAbstract.evaluateContext previous) (fun scope =>
        bindResult (model.toAbstract.evaluatePredicate scope predicate) (fun φ => some (scope.assume φ))) =
        (bindResult (model.evaluateContext previous) (fun scope =>
          bindResult (model.evaluatePredicate scope predicate) (fun φ => some (scope.assume φ)))).map
            NativeAbstractScope.toGeneric
      rw [evaluateContext_compare]
      cases previousRead : model.evaluateContext previous with
      | none => rfl
      | some scope =>
          change bindResult (model.toAbstract.evaluatePredicate (NativeAbstractScope.toGeneric scope) predicate)
            (fun φ => some (NativeAbstractScope.toGeneric (scope.assume φ))) =
            (bindResult (model.evaluatePredicate scope predicate) (fun φ => some (scope.assume φ))).map
              NativeAbstractScope.toGeneric
          rw [evaluatePredicate_compare]
          cases model.evaluatePredicate scope predicate <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem evaluateSubstitution_compare (model : ModelData S C) {n k : Nat}
    (source : Scope C n) (target : Scope C k) (substitution : Substitution S k n) :
    model.toAbstract.evaluateSubstitution (NativeAbstractScope.toGeneric source)
      (NativeAbstractScope.toGeneric target) substitution =
        model.evaluateSubstitution source target substitution := by
  change (NativeAbstractScope.toGenericData target.2).assemble?
    (fun index => model.toAbstract.evaluateTerm (NativeAbstractScope.toGeneric source) (substitution index)) = _
  have argumentReads : (fun index => model.toAbstract.evaluateTerm
      (NativeAbstractScope.toGeneric source) (substitution index)) =
      (fun index => model.evaluateTerm source (substitution index)) := by
    funext index
    exact model.evaluateTerm_compare (substitution index) source
  rw [argumentReads, NativeAbstractScope.assembly_compare]
  rfl

end ModelData

namespace SignatureRealization

theorem toAbstract {model : ModelData S C} {D : Signature S}
    (realization : SignatureRealization model D) :
    Abstract.SignatureRealization model.toAbstract D where
  typeHeader symbol := by
    rw [model.evaluateContext_compare, realization.typeHeader, Option.map_some]
    rfl
  termHeader symbol := by
    rw [model.evaluateContext_compare, realization.termHeader, Option.map_some]
    rfl
  predicateHeader symbol := by
    rw [model.evaluateContext_compare, realization.predicateHeader, Option.map_some]
    rfl
  termResult symbol := by
    change model.toAbstract.evaluateType
      (NativeAbstractScope.toGeneric (model.termParameters symbol)) (D.termResult symbol) = _
    rw [model.evaluateType_compare, realization.termResult]
    rfl

end SignatureRealization

namespace ModelData

private theorem context_readout_reflect (model : ModelData S C)
    {n : Nat} {context : ContextExpr S n}
    {abstractScope : NativeAbstractScope.GenericScope (C := C) n}
    (readout : model.toAbstract.evaluateContext context = some abstractScope) :
    ∃ scope, model.evaluateContext context = some scope ∧
      NativeAbstractScope.toGeneric scope = abstractScope := by
  rw [model.evaluateContext_compare] at readout
  exact Option.map_eq_some_iff.mp readout

private theorem context_readout_iff (model : ModelData S C)
    {n : Nat} {context : ContextExpr S n} {scope : Scope C n} :
    model.toAbstract.evaluateContext context = some (NativeAbstractScope.toGeneric scope) ↔
      model.evaluateContext context = some scope := by
  constructor
  · intro readout
    obtain ⟨actual, read, same⟩ := model.context_readout_reflect readout
    exact (NativeAbstractScope.scopeEquiv n).injective same ▸ read
  · intro readout
    rw [model.evaluateContext_compare, readout, Option.map_some]

set_option backward.isDefEq.respectTransparency false in
/-- Every native judgment interpretation agrees with the local-model
interpretation at the complete readout, including scope and proof value. -/
theorem interprets_toAbstract_iff (model : ModelData S C) (judgment : Judgment S) :
    Abstract.Interprets model.toAbstract judgment ↔ Interprets model judgment := by
  cases judgment with
  | context context =>
      constructor
      · rintro ⟨actual, contextRead⟩
        obtain ⟨scope, read, _⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, read⟩
      · rintro ⟨scope, contextRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, model.context_readout_iff.mpr contextRead⟩
  | type context type =>
      constructor
      · rintro ⟨actual, A, contextRead, typeRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, A, read, (model.evaluateType_compare type scope).symm.trans typeRead⟩
      · rintro ⟨scope, A, contextRead, typeRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, A, model.context_readout_iff.mpr contextRead,
          (model.evaluateType_compare type scope).trans typeRead⟩
  | term context term type =>
      constructor
      · rintro ⟨actual, A, value, contextRead, typeRead, termRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, A, value, read, (model.evaluateType_compare type scope).symm.trans typeRead,
          (model.evaluateTerm_compare term scope).symm.trans termRead⟩
      · rintro ⟨scope, A, value, contextRead, typeRead, termRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, A, value, model.context_readout_iff.mpr contextRead,
          (model.evaluateType_compare type scope).trans typeRead,
          (model.evaluateTerm_compare term scope).trans termRead⟩
  | substitution source target substitution =>
      constructor
      · rintro ⟨src, tgt, arrow, sourceRead, targetRead, substitutionRead⟩
        obtain ⟨Γ, readSource, rfl⟩ := model.context_readout_reflect sourceRead
        obtain ⟨Δ, readTarget, rfl⟩ := model.context_readout_reflect targetRead
        exact ⟨Γ, Δ, arrow, readSource, readTarget,
          (model.evaluateSubstitution_compare Γ Δ substitution).symm.trans substitutionRead⟩
      · rintro ⟨Γ, Δ, arrow, sourceRead, targetRead, substitutionRead⟩
        exact ⟨NativeAbstractScope.toGeneric Γ, NativeAbstractScope.toGeneric Δ, arrow,
          model.context_readout_iff.mpr sourceRead, model.context_readout_iff.mpr targetRead,
          (model.evaluateSubstitution_compare Γ Δ substitution).trans substitutionRead⟩
  | contextEq first second =>
      constructor
      · rintro ⟨actual, firstRead, secondRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect firstRead
        exact ⟨scope, read, model.context_readout_iff.mp secondRead⟩
      · rintro ⟨scope, firstRead, secondRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, model.context_readout_iff.mpr firstRead,
          model.context_readout_iff.mpr secondRead⟩
  | typeEq context first second =>
      constructor
      · rintro ⟨actual, A, contextRead, firstRead, secondRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, A, read, (model.evaluateType_compare first scope).symm.trans firstRead,
          (model.evaluateType_compare second scope).symm.trans secondRead⟩
      · rintro ⟨scope, A, contextRead, firstRead, secondRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, A, model.context_readout_iff.mpr contextRead,
          (model.evaluateType_compare first scope).trans firstRead,
          (model.evaluateType_compare second scope).trans secondRead⟩
  | termEq context first second type =>
      constructor
      · rintro ⟨actual, A, value, contextRead, typeRead, firstRead, secondRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, A, value, read, (model.evaluateType_compare type scope).symm.trans typeRead,
          (model.evaluateTerm_compare first scope).symm.trans firstRead,
          (model.evaluateTerm_compare second scope).symm.trans secondRead⟩
      · rintro ⟨scope, A, value, contextRead, typeRead, firstRead, secondRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, A, value, model.context_readout_iff.mpr contextRead,
          (model.evaluateType_compare type scope).trans typeRead,
          (model.evaluateTerm_compare first scope).trans firstRead,
          (model.evaluateTerm_compare second scope).trans secondRead⟩
  | substitutionEq source target first second =>
      constructor
      · rintro ⟨src, tgt, arrow, sourceRead, targetRead, firstRead, secondRead⟩
        obtain ⟨Γ, readSource, rfl⟩ := model.context_readout_reflect sourceRead
        obtain ⟨Δ, readTarget, rfl⟩ := model.context_readout_reflect targetRead
        exact ⟨Γ, Δ, arrow, readSource, readTarget,
          (model.evaluateSubstitution_compare Γ Δ first).symm.trans firstRead,
          (model.evaluateSubstitution_compare Γ Δ second).symm.trans secondRead⟩
      · rintro ⟨Γ, Δ, arrow, sourceRead, targetRead, firstRead, secondRead⟩
        exact ⟨NativeAbstractScope.toGeneric Γ, NativeAbstractScope.toGeneric Δ, arrow,
          model.context_readout_iff.mpr sourceRead, model.context_readout_iff.mpr targetRead,
          (model.evaluateSubstitution_compare Γ Δ first).trans firstRead,
          (model.evaluateSubstitution_compare Γ Δ second).trans secondRead⟩
  | predicate context predicate =>
      constructor
      · rintro ⟨actual, φ, contextRead, predicateRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, φ, read, (model.evaluatePredicate_compare predicate scope).symm.trans predicateRead⟩
      · rintro ⟨scope, φ, contextRead, predicateRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, φ, model.context_readout_iff.mpr contextRead,
          (model.evaluatePredicate_compare predicate scope).trans predicateRead⟩
  | entails context predicate =>
      constructor
      · rintro ⟨actual, contextRead, predicateRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, read, (model.evaluatePredicate_compare predicate scope).symm.trans predicateRead⟩
      · rintro ⟨scope, contextRead, predicateRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, model.context_readout_iff.mpr contextRead,
          (model.evaluatePredicate_compare predicate scope).trans predicateRead⟩
  | predicateEq context first second =>
      constructor
      · rintro ⟨actual, φ, contextRead, firstRead, secondRead⟩
        obtain ⟨scope, read, rfl⟩ := model.context_readout_reflect contextRead
        exact ⟨scope, φ, read, (model.evaluatePredicate_compare first scope).symm.trans firstRead,
          (model.evaluatePredicate_compare second scope).symm.trans secondRead⟩
      · rintro ⟨scope, φ, contextRead, firstRead, secondRead⟩
        exact ⟨NativeAbstractScope.toGeneric scope, φ, model.context_readout_iff.mpr contextRead,
          (model.evaluatePredicate_compare first scope).trans firstRead,
          (model.evaluatePredicate_compare second scope).trans secondRead⟩


open Mettapedia.TypeTheory.ContextualTypeOperations (StrictPiSubstitution PiBeta)
open Mettapedia.TypeTheory.ContextualPiEta (PiEta)

/-- The abstract interpreter uses the native product operations. -/
theorem stable_toAbstract (model : ModelData S C)
    (stable : StrictPiSubstitution model.products) :
    StrictPiSubstitution (PresheafNativePredicateModel.model C).products := stable

theorem beta_toAbstract (model : ModelData S C) (beta : PiBeta model.products) :
    PiBeta (PresheafNativePredicateModel.model C).products := beta

theorem eta_toAbstract (model : ModelData S C)
    (stable : StrictPiSubstitution model.products) (eta : PiEta model.products stable.1) :
    PiEta (PresheafNativePredicateModel.model C).products (model.stable_toAbstract stable).1 := eta

/-- Recover the native judgment from its abstract model interpretation. -/
theorem interprets_of_abstract (model : ModelData S C) {judgment : Judgment S}
    (valid : Abstract.Interprets model.toAbstract judgment) : Interprets model judgment :=
  (model.interprets_toAbstract_iff judgment).mp valid

end ModelData

/-- Interpret a native judgment in the corresponding abstract model. -/
theorem Interprets.toAbstract {model : ModelData S C} {judgment : Judgment S}
    (valid : Interprets model judgment) : Abstract.Interprets model.toAbstract judgment :=
  (model.interprets_toAbstract_iff judgment).mpr valid

end Mettapedia.TypeTheory.Calculi.NativeDependent.Refinement
