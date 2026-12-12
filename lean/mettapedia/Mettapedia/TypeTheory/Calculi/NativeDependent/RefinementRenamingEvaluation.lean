module

public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementRenamingInterpretation
public import Mettapedia.TypeTheory.Calculi.NativeDependent.RefinementPredicateCommutation

/-!
# Interpretation commutes with authored renaming

Mutual induction traverses every external type and term constructor. A
successful source evaluation commutes with an actual model renaming whose
finite variable readouts agree. Binder maps, dependent pair witnesses and
full sum motives use their earned contextual substitution equations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.NativeDependent.Refinement

open _root_.CategoryTheory
open NativeLocalTypeFormers PresheafNativePropositionReadout
open PresheafNativePropositionSubstitution PresheafNativeRefinementTermSubstitution
open PresheafNativePredicateQuantifierSubstitution
open Mettapedia.GSLT.Topos
open External (bindResult bindResult_eq_some_iff)
open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.TypeTheory.ContextualModelTelescopes
open Mettapedia.TypeTheory.ContextualSumComprehension
open Mettapedia.TypeTheory.ContextualProductComparison (selfExtend)
open Mettapedia.TypeTheory.ContextualTypeOperations

universe u v

variable {S : Symbols.{v}} {C : Type u} [Category.{u} C]

namespace ModelData

attribute [local irreducible] products sums NativeLocalSumElimination.stableSums
  NativeLocalTypeOperations.sums ContextualSumComprehension.normalize
  ContextualSumComprehension.reindexBody ContextualSumComprehension.eliminate
  TypeOver.extensionSubstitution selfExtend pack ModelRenaming.liftAlong

private theorem lam_rename_step (model : ModelData S C) (stable : StrictPiSubstitution model.products)
    {n k : Nat} (domain : TypeExpr S n) (body : TypeExpr S (n + 1)) (term : TermExpr S (n + 1))
    (Γ : Scope C k) (Δ : Scope C n)
    (mapping : Renaming n k) (modelMap : ModelRenaming Γ Δ mapping)
    (value : Value ((NativeModel C).toCwf) Δ.1)
    (A : (NativeModel C).toCwf.Ty Δ.1)
    (B : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 A))
    (bodyValue : (NativeModel C).toCwf.Tm ((NativeModel C).toCwf.ext Δ.1 A) B)
    (termRead : model.evaluateTerm (Δ.snoc A) term = some ⟨B, bodyValue⟩)
    (last : model.lambda? A B (model.evaluateTerm (Δ.snoc A) term) = some value)
    (domainRenamed : model.evaluateType Γ (domain.rename mapping) =
      some ((NativeModel C).toCwf.tySub A modelMap.arrow))
    (bodyRenamed : model.evaluateType (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (body.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
    (termRenamed : model.evaluateTerm (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (term.rename (liftRenaming mapping)) =
      some (Value.substitute (K := (NativeModel C).toCwf)
        (⟨B, bodyValue⟩ : NativeValue _) (modelMap.lift A).arrow)) :
    model.evaluateTerm Γ ((TermExpr.lam domain body term).rename mapping) =
      some (value.substitute modelMap.arrow) := by
  have target := model.evaluate_lambda Γ _ _ _ _ domainRenamed bodyRenamed _ _ termRenamed
  have commute := model.lambda?_substitution stable modelMap.arrow A B bodyValue
  rw [termRead] at last
  rw [last, Option.map_some, lambda?_supplied] at commute
  exact target.trans commute.symm

private theorem app_rename_step (model : ModelData S C) (stable : StrictPiSubstitution model.products)
    {n k : Nat} (domain : TypeExpr S n) (body : TypeExpr S (n + 1))
    (function argument : TermExpr S n)
    (Γ : Scope C k) (Δ : Scope C n)
    (mapping : Renaming n k) (modelMap : ModelRenaming Γ Δ mapping)
    (value : Value ((NativeModel C).toCwf) Δ.1)
    (A : (NativeModel C).toCwf.Ty Δ.1)
    (B : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 A))
    (f : (NativeModel C).toCwf.Tm Δ.1 (model.products.pi A B))
    (a : (NativeModel C).toCwf.Tm Δ.1 A)
    (functionRead : model.evaluateTerm Δ function = some ⟨_, f⟩)
    (argumentRead : model.evaluateTerm Δ argument = some ⟨_, a⟩)
    (last : model.application? A B (model.evaluateTerm Δ function) (model.evaluateTerm Δ argument) =
      some value)
    (domainRenamed : model.evaluateType Γ (domain.rename mapping) =
      some ((NativeModel C).toCwf.tySub A modelMap.arrow))
    (bodyRenamed : model.evaluateType (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (body.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
    (functionRenamed : model.evaluateTerm Γ (function.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf) (⟨_, f⟩ : NativeValue _) modelMap.arrow))
    (argumentRenamed : model.evaluateTerm Γ (argument.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf) (⟨_, a⟩ : NativeValue _) modelMap.arrow)) :
    model.evaluateTerm Γ ((TermExpr.app domain body function argument).rename mapping) =
      some (value.substitute modelMap.arrow) := by
  rw [model.product_value_substitute stable modelMap.arrow A B f] at functionRenamed
  have target := model.evaluate_application Γ _ _ _ _ domainRenamed bodyRenamed _ _ _ _
    functionRenamed argumentRenamed
  have commute := model.application?_substitution stable modelMap.arrow A B f a
  rw [functionRead, argumentRead] at last
  rw [last, Option.map_some, application?_supplied] at commute
  exact target.trans commute.symm

private theorem pair_rename_step (model : ModelData S C)
    {n k : Nat} (domain : TypeExpr S n) (body : TypeExpr S (n + 1))
    (first second : TermExpr S n)
    (Γ : Scope C k) (Δ : Scope C n)
    (mapping : Renaming n k) (modelMap : ModelRenaming Γ Δ mapping)
    (value : Value ((NativeModel C).toCwf) Δ.1)
    (A : (NativeModel C).toCwf.Ty Δ.1)
    (B : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 A))
    (a : (NativeModel C).toCwf.Tm Δ.1 A)
    (b : (NativeModel C).toCwf.Tm Δ.1
      ((NativeModel C).toCwf.tySub B (selfExtend (NativeModel C).toCwf a)))
    (firstRead : model.evaluateTerm Δ first = some ⟨_, a⟩)
    (secondRead : model.evaluateTerm Δ second = some ⟨_, b⟩)
    (last : model.pair? A B (model.evaluateTerm Δ first) (model.evaluateTerm Δ second) = some value)
    (domainRenamed : model.evaluateType Γ (domain.rename mapping) =
      some ((NativeModel C).toCwf.tySub A modelMap.arrow))
    (bodyRenamed : model.evaluateType (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (body.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
    (firstRenamed : model.evaluateTerm Γ (first.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf) (⟨_, a⟩ : NativeValue _) modelMap.arrow))
    (secondRenamed : model.evaluateTerm Γ (second.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf) (⟨_, b⟩ : NativeValue _) modelMap.arrow)) :
    model.evaluateTerm Γ ((TermExpr.pair domain body first second).rename mapping) =
      some (value.substitute modelMap.arrow) := by
  rw [second_value_substitute modelMap.arrow A B a b] at secondRenamed
  have target := model.evaluate_pair Γ _ _ _ _ domainRenamed bodyRenamed _ _ _ _
    firstRenamed secondRenamed
  have commute := model.pair?_substitution modelMap.arrow A B a b
  rw [firstRead, secondRead] at last
  rw [last, Option.map_some, pair?_supplied] at commute
  exact target.trans commute.symm

private theorem fst_rename_step (model : ModelData S C)
    {n k : Nat} (domain : TypeExpr S n) (body : TypeExpr S (n + 1)) (pair : TermExpr S n)
    (Γ : Scope C k) (Δ : Scope C n)
    (mapping : Renaming n k) (modelMap : ModelRenaming Γ Δ mapping)
    (value : Value ((NativeModel C).toCwf) Δ.1)
    (A : (NativeModel C).toCwf.Ty Δ.1)
    (B : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 A))
    (p : (NativeModel C).toCwf.Tm Δ.1 (model.sums.operations.sigma A B))
    (pairRead : model.evaluateTerm Δ pair = some ⟨_, p⟩)
    (last : model.first? A B (model.evaluateTerm Δ pair) = some value)
    (domainRenamed : model.evaluateType Γ (domain.rename mapping) =
      some ((NativeModel C).toCwf.tySub A modelMap.arrow))
    (bodyRenamed : model.evaluateType (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (body.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
    (pairRenamed : model.evaluateTerm Γ (pair.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf) (⟨_, p⟩ : NativeValue _) modelMap.arrow)) :
    model.evaluateTerm Γ ((TermExpr.fst domain body pair).rename mapping) =
      some (value.substitute modelMap.arrow) := by
  rw [model.sum_value_substitute modelMap.arrow A B p] at pairRenamed
  have target := model.evaluate_first Γ _ _ _ _ domainRenamed bodyRenamed _ _ pairRenamed
  have commute := model.first?_substitution modelMap.arrow A B p
  rw [pairRead] at last
  rw [last, Option.map_some, first?_supplied] at commute
  exact target.trans commute.symm

private theorem snd_rename_step (model : ModelData S C)
    {n k : Nat} (domain : TypeExpr S n) (body : TypeExpr S (n + 1)) (pair : TermExpr S n)
    (Γ : Scope C k) (Δ : Scope C n)
    (mapping : Renaming n k) (modelMap : ModelRenaming Γ Δ mapping)
    (value : Value ((NativeModel C).toCwf) Δ.1)
    (A : (NativeModel C).toCwf.Ty Δ.1)
    (B : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 A))
    (p : (NativeModel C).toCwf.Tm Δ.1 (model.sums.operations.sigma A B))
    (pairRead : model.evaluateTerm Δ pair = some ⟨_, p⟩)
    (last : model.second? A B (model.evaluateTerm Δ pair) = some value)
    (domainRenamed : model.evaluateType Γ (domain.rename mapping) =
      some ((NativeModel C).toCwf.tySub A modelMap.arrow))
    (bodyRenamed : model.evaluateType (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (body.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
    (pairRenamed : model.evaluateTerm Γ (pair.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf) (⟨_, p⟩ : NativeValue _) modelMap.arrow)) :
    model.evaluateTerm Γ ((TermExpr.snd domain body pair).rename mapping) =
      some (value.substitute modelMap.arrow) := by
  rw [model.sum_value_substitute modelMap.arrow A B p] at pairRenamed
  have target := model.evaluate_second Γ _ _ _ _ domainRenamed bodyRenamed _ _ pairRenamed
  have commute := model.second?_substitution modelMap.arrow A B p
  rw [pairRead] at last
  rw [last, Option.map_some, second?_supplied] at commute
  exact target.trans commute.symm

private theorem bindResult_elim {α : Type _} {β : Type _} {x : Option α} {f : α → Option β} {y : β}
    (h : bindResult x f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem sumEliminate?_elim (model : ModelData S C) {P : Cᵒᵖ ⥤ Type u}
    (A : NativeType P) (B : NativeType ((NativeModel C).toCwf.ext P A))
    (M : NativeType ((NativeModel C).toCwf.ext P (model.sums.operations.sigma A B)))
    (branch : Option (NativeValue ((NativeModel C).toCwf.ext ((NativeModel C).toCwf.ext P A) B)))
    (pair : Option (NativeValue P)) (value : NativeValue P)
    (h : model.sumEliminate? A B M branch pair = some value) :
    ∃ (b : (NativeModel C).toCwf.Tm ((NativeModel C).toCwf.ext ((NativeModel C).toCwf.ext P A) B)
        ((NativeModel C).toCwf.tySub M (pack model.sums A B)))
      (p : (NativeModel C).toCwf.Tm P (model.sums.operations.sigma A B)),
      branch = some ⟨_, b⟩ ∧ pair = some ⟨_, p⟩ := by
  unfold sumEliminate? at h
  cases hb : check? branch ((NativeModel C).toCwf.tySub M (pack model.sums A B)) with
  | none => simp [hb, bindResult] at h
  | some b =>
    simp only [hb, bindResult] at h
    cases hp : check? pair (model.sums.operations.sigma A B) with
    | none => simp [hp] at h
    | some p => exact ⟨b, p, (check?_eq_some_iff _ _ _).mp hb, (check?_eq_some_iff _ _ _).mp hp⟩

private theorem sigmaElim_rename_step (model : ModelData S C)
    {n k : Nat} (domain : TypeExpr S n) (body : TypeExpr S (n + 1))
    (motive : TypeExpr S (n + 1)) (branch : TermExpr S (n + 2)) (pair : TermExpr S n)
    (Γ : Scope C k) (Δ : Scope C n)
    (mapping : Renaming n k) (modelMap : ModelRenaming Γ Δ mapping)
    (value : Value ((NativeModel C).toCwf) Δ.1)
    (A : (NativeModel C).toCwf.Ty Δ.1)
    (B : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 A))
    (M : (NativeModel C).toCwf.Ty ((NativeModel C).toCwf.ext Δ.1 (model.sums.operations.sigma A B)))
    (b : (NativeModel C).toCwf.Tm ((NativeModel C).toCwf.ext ((NativeModel C).toCwf.ext Δ.1 A) B)
      ((NativeModel C).toCwf.tySub M (pack model.sums A B)))
    (p : (NativeModel C).toCwf.Tm Δ.1 (model.sums.operations.sigma A B))
    (branchRead : model.evaluateTerm ((Δ.snoc A).snoc B) branch = some ⟨_, b⟩)
    (pairRead : model.evaluateTerm Δ pair = some ⟨_, p⟩)
    (last : model.sumEliminate? A B M (model.evaluateTerm ((Δ.snoc A).snoc B) branch)
      (model.evaluateTerm Δ pair) = some value)
    (domainRenamed : model.evaluateType Γ (domain.rename mapping) =
      some ((NativeModel C).toCwf.tySub A modelMap.arrow))
    (bodyRenamed : model.evaluateType (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
      (body.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
    (motiveRenamed : model.evaluateType
      (Γ.snoc (model.sums.operations.sigma ((NativeModel C).toCwf.tySub A modelMap.arrow)
        ((NativeModel C).toCwf.tySub B
          (TypeOver.extensionSubstitution (C := (NativeModel C).toCwf) modelMap.arrow A))))
      (motive.rename (liftRenaming mapping)) =
      some ((NativeModel C).toCwf.tySub M
        (modelMap.liftAlong (model.sums.operations.sigma A B)
          (model.sums.operations.sigma ((NativeModel C).toCwf.tySub A modelMap.arrow)
            ((NativeModel C).toCwf.tySub B
              (TypeOver.extensionSubstitution (C := (NativeModel C).toCwf) modelMap.arrow A)))
          (model.sums.substitution.1 modelMap.arrow A B)).arrow))
    (branchRenamed : model.evaluateTerm
      ((Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow)).snoc
        ((NativeModel C).toCwf.tySub B (modelMap.lift A).arrow))
      (branch.rename (liftRenaming (liftRenaming mapping))) =
      some (Value.substitute (K := (NativeModel C).toCwf)
        (⟨_, b⟩ : NativeValue _) ((modelMap.lift A).lift B).arrow))
    (pairRenamed : model.evaluateTerm Γ (pair.rename mapping) =
      some (Value.substitute (K := (NativeModel C).toCwf)
        (⟨_, p⟩ : NativeValue _) modelMap.arrow)) :
    model.evaluateTerm Γ ((TermExpr.sigmaElim domain body motive branch pair).rename mapping) =
      some (value.substitute modelMap.arrow) := by
  let newSum := model.sums.operations.sigma ((NativeModel C).toCwf.tySub A modelMap.arrow)
    ((NativeModel C).toCwf.tySub B
      (TypeOver.extensionSubstitution (C := (NativeModel C).toCwf) modelMap.arrow A))
  let motiveMap := modelMap.liftAlong (model.sums.operations.sigma A B) newSum
    (model.sums.substitution.1 modelMap.arrow A B)
  have motiveArrow : motiveMap.arrow = sumReindex model.sums modelMap.arrow A B :=
    (modelMap.liftAlong_arrow _ _ _).trans
      (ContextualSumSectionSubstitution.sumReindex_eq_extensionCast
        model.sums modelMap.arrow A B).symm
  rw [motiveArrow] at motiveRenamed
  have branchValue := ContextualSumSectionSubstitution.body_value_substitution
    model.sums modelMap.arrow A B M b
  change model.evaluateTerm
    ((Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow)).snoc
      ((NativeModel C).toCwf.tySub B
        (TypeOver.extensionSubstitution (C := (NativeModel C).toCwf) modelMap.arrow A)))
    (branch.rename (liftRenaming (liftRenaming mapping))) =
    some (Value.substitute (K := (NativeModel C).toCwf)
      (⟨_, b⟩ : NativeValue _)
      (tupleReindex (C := (NativeModel C).toCwf) modelMap.arrow A B))
    at branchRenamed
  rw [branchValue] at branchRenamed
  rw [model.sum_value_substitute modelMap.arrow A B p] at pairRenamed
  have target := model.evaluate_sumElimination Γ _ _ _ _ domainRenamed bodyRenamed _ _ _ _ _ _
    motiveRenamed branchRenamed pairRenamed
  have commute := model.sumEliminate?_substitution modelMap.arrow A B M b p
  rw [branchRead, pairRead] at last
  have rhsSupplied := model.sumEliminate?_supplied
    ((NativeModel C).toCwf.tySub A modelMap.arrow)
    ((NativeModel C).toCwf.tySub B
      (TypeOver.extensionSubstitution (C := (NativeModel C).toCwf) modelMap.arrow A))
    ((NativeModel C).toCwf.tySub M (sumReindex model.sums modelMap.arrow A B))
    (reindexBody model.sums modelMap.arrow A B M b)
    (normalize model.sums modelMap.arrow ((NativeModel C).toCwf.tmSub p modelMap.arrow))
  exact target.trans (rhsSupplied.symm.trans (commute.symm.trans
    ((congrArg (Option.map (fun value => value.substitute modelMap.arrow)) last).trans (Option.map_some ..))))

set_option backward.isDefEq.respectTransparency false in
mutual

theorem evaluateType_rename (model : ModelData S C) (stable : StrictPiSubstitution model.products) :
    {n k : Nat} → (type : TypeExpr S n) → (Γ : Scope C k) → (Δ : Scope C n) →
    (mapping : Renaming n k) → (modelMap : ModelRenaming Γ Δ mapping) →
    (A : (NativeModel C).toCwf.Ty Δ.1) → model.evaluateType Δ type = some A →
    model.evaluateType Γ (type.rename mapping) = some ((NativeModel C).toCwf.tySub A modelMap.arrow)
  | _, _, .family symbol arguments, Γ, Δ, mapping, modelMap, A, evaluated => by
      rw [evaluateType] at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨actual, assembled, last⟩
      have sourceType : model.familyAt symbol actual = A :=
        Option.some.inj last
      have argumentsRead := ScopeData.assemble?_sound _ _ actual assembled
      have targetRead : ∀ index, model.evaluateTerm Γ ((arguments index).rename mapping) =
          some ((model.typeParameters symbol).2.components
            (modelMap.arrow ≫ actual) index) := by
        intro index
        rw [ScopeData.components_composition]
        exact evaluateTerm_rename model stable (arguments index) Γ Δ mapping modelMap _
          (argumentsRead index)
      rw [TypeExpr.rename, ← sourceType]
      change model.evaluateType Γ (.family symbol fun index => (arguments index).rename mapping) =
        some ((model.familyAt symbol actual).reindex modelMap.arrow)
      rw [model.familyAt_substitution]
      exact model.evaluate_family Γ _ _ _ targetRead
  | _, _, .pi domain body, Γ, Δ, mapping, modelMap, result, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => some (model.products.pi A B)) result).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have sourceType : model.products.pi A B = result := Option.some.inj last
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      rw [TypeExpr.rename, ← sourceType]
      exact (model.evaluate_pi Γ _ _ _ _ domainRenamed bodyRenamed).trans
        (congrArg some (stable.1 modelMap.arrow A B).symm)
  | _, _, .sigma domain body, Γ, Δ, mapping, modelMap, result, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => some (model.sums.operations.sigma A B)) result).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have sourceType : model.sums.operations.sigma A B = result :=
        Option.some.inj last
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      rw [TypeExpr.rename, ← sourceType]
      exact (model.evaluate_sigma Γ _ _ _ _ domainRenamed bodyRenamed).trans
        (congrArg some (model.sums.substitution.1 modelMap.arrow A B).symm)

  | _, _, .propositions, Γ, Δ, mapping, modelMap, result, evaluated => by
      have actual : nativeOmega Δ.1 = result := Option.some.inj evaluated
      rw [TypeExpr.rename, evaluateType, ← actual]
      exact congrArg some (nativeOmega_reindex modelMap.arrow).symm
  | _, _, .comprehension domain predicate, Γ, Δ, mapping, modelMap, result, evaluated => by
      rw [evaluateType] at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨A, domainRead, rest⟩
      change bindResult (model.evaluatePredicate (Δ.snoc A) predicate) _ = some result at rest
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨φ, predicateRead, last⟩
      have actual : PresheafNativeStableRefinement.chosen A φ = result := Option.some.inj last
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have predicateRenamed := evaluatePredicate_rename model stable predicate _ _
        (liftRenaming mapping) (modelMap.lift A) φ predicateRead
      have predicateRenamed' :
          model.evaluatePredicate (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
            (predicate.rename (liftRenaming mapping)) =
          some (φ.preimage (DisplayedPresheafComprehension.totalReindexMap modelMap.arrow A.decoded)) :=
        predicateRenamed.trans (congrArg (fun s => some (φ.preimage s))
          (NativeLocalTypeOperations.local_extensionSubstitution modelMap.arrow A))
      rw [TypeExpr.rename, ← actual]
      exact (model.evaluate_comprehension Γ _ _ _ _ domainRenamed predicateRenamed').trans
        (congrArg some (PresheafNativeStableRefinement.chosen_reindex modelMap.arrow A φ).symm)

theorem evaluateTerm_rename (model : ModelData S C) (stable : StrictPiSubstitution model.products) :
    {n k : Nat} → (term : TermExpr S n) → (Γ : Scope C k) → (Δ : Scope C n) →
    (mapping : Renaming n k) → (modelMap : ModelRenaming Γ Δ mapping) →
    (value : Value ((NativeModel C).toCwf) Δ.1) → model.evaluateTerm Δ term = some value →
    model.evaluateTerm Γ (term.rename mapping) = some (value.substitute modelMap.arrow)
  | _, _, .var index, Γ, Δ, mapping, modelMap, value, evaluated => by
      have actual : Δ.2.lookup index = value := Option.some.inj evaluated
      rw [TermExpr.rename, evaluateTerm, modelMap.readout, actual]
  | _, _, .primitive symbol arguments, Γ, Δ, mapping, modelMap, value, evaluated => by
      rw [evaluateTerm] at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨actual, assembled, last⟩
      have actualValue : model.primitiveAt symbol actual = value := Option.some.inj last
      have argumentsRead := ScopeData.assemble?_sound _ _ actual assembled
      have targetRead : ∀ index, model.evaluateTerm Γ ((arguments index).rename mapping) =
          some ((model.termParameters symbol).2.components
            (modelMap.arrow ≫ actual) index) := by
        intro index
        rw [ScopeData.components_composition]
        exact evaluateTerm_rename model stable (arguments index) Γ Δ mapping modelMap _
          (argumentsRead index)
      rw [TermExpr.rename, ← actualValue, model.primitiveAt_substitution]
      exact model.evaluate_primitive Γ _ _ _ targetRead
  | _, _, .lam domain body term, Γ, Δ, mapping, modelMap, value, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => model.lambda? A B (model.evaluateTerm (Δ.snoc A) term)) value).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have checked := last
      rw [lambda?] at checked
      rcases (bindResult_eq_some_iff _ _ _).mp checked with ⟨bodyValue, bodyChecked, _⟩
      have termRead := (check?_eq_some_iff _ _ _).mp bodyChecked
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      have termRenamed := evaluateTerm_rename model stable term _ _ (liftRenaming mapping)
        (modelMap.lift A) ⟨B, bodyValue⟩ termRead
      exact lam_rename_step model stable domain body term Γ Δ mapping modelMap value
        A B bodyValue termRead last domainRenamed bodyRenamed termRenamed
  | _, _, .app domain body function argument, Γ, Δ, mapping, modelMap, value, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => model.application? A B (model.evaluateTerm Δ function)
          (model.evaluateTerm Δ argument)) value).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have checked := last
      rw [application?] at checked
      rcases (bindResult_eq_some_iff _ _ _).mp checked with ⟨f, functionChecked, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨a, argumentChecked, _⟩
      have functionRead := (check?_eq_some_iff _ _ _).mp functionChecked
      have argumentRead := (check?_eq_some_iff _ _ _).mp argumentChecked
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      have functionRenamed := evaluateTerm_rename model stable function Γ Δ mapping modelMap _ functionRead
      have argumentRenamed := evaluateTerm_rename model stable argument Γ Δ mapping modelMap _ argumentRead
      exact app_rename_step model stable domain body function argument Γ Δ mapping modelMap value
        A B f a functionRead argumentRead last domainRenamed bodyRenamed functionRenamed argumentRenamed
  | _, _, .pair domain body first second, Γ, Δ, mapping, modelMap, value, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => model.pair? A B (model.evaluateTerm Δ first)
          (model.evaluateTerm Δ second)) value).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have checked := last
      rw [pair?] at checked
      rcases (bindResult_eq_some_iff _ _ _).mp checked with ⟨a, firstChecked, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨b, secondChecked, _⟩
      have firstRead := (check?_eq_some_iff _ _ _).mp firstChecked
      have secondRead := (check?_eq_some_iff _ _ _).mp secondChecked
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      have firstRenamed := evaluateTerm_rename model stable first Γ Δ mapping modelMap _ firstRead
      have secondRenamed := evaluateTerm_rename model stable second Γ Δ mapping modelMap _ secondRead
      exact pair_rename_step model domain body first second Γ Δ mapping modelMap value
        A B a b firstRead secondRead last domainRenamed bodyRenamed firstRenamed secondRenamed
  | _, _, .fst domain body pair, Γ, Δ, mapping, modelMap, value, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => model.first? A B (model.evaluateTerm Δ pair)) value).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have checked := last
      rw [first?] at checked
      rcases (bindResult_eq_some_iff _ _ _).mp checked with ⟨p, pairChecked, _⟩
      have pairRead := (check?_eq_some_iff _ _ _).mp pairChecked
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      have pairRenamed := evaluateTerm_rename model stable pair Γ Δ mapping modelMap _ pairRead
      exact fst_rename_step model domain body pair Γ Δ mapping modelMap value
        A B p pairRead last domainRenamed bodyRenamed pairRenamed
  | _, _, .snd domain body pair, Γ, Δ, mapping, modelMap, value, evaluated => by
      rcases (model.dependentAnnotations_eq_some_iff Δ domain body
        (fun A B => model.second? A B (model.evaluateTerm Δ pair)) value).mp evaluated with
        ⟨A, B, domainRead, bodyRead, last⟩
      have checked := last
      rw [second?] at checked
      rcases (bindResult_eq_some_iff _ _ _).mp checked with ⟨p, pairChecked, _⟩
      have pairRead := (check?_eq_some_iff _ _ _).mp pairChecked
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      have pairRenamed := evaluateTerm_rename model stable pair Γ Δ mapping modelMap _ pairRead
      exact snd_rename_step model domain body pair Γ Δ mapping modelMap value
        A B p pairRead last domainRenamed bodyRenamed pairRenamed
  | _, _, .sigmaElim domain body motive branch pair, Γ, Δ, mapping, modelMap, value, evaluated =>
      let h0 : bindResult (model.evaluateType Δ domain) (fun A =>
          bindResult (model.evaluateType (Δ.snoc A) body) (fun B =>
            bindResult (model.evaluateType (Δ.snoc (model.sums.operations.sigma A B)) motive)
              (fun M => model.sumEliminate? A B M
                (model.evaluateTerm ((Δ.snoc A).snoc B) branch)
                (model.evaluateTerm Δ pair)))) = some value := evaluated
      Exists.elim (bindResult_elim h0) fun A ⟨domainRead, h1⟩ =>
      Exists.elim (bindResult_elim h1) fun B ⟨bodyRead, h2⟩ =>
      Exists.elim (bindResult_elim h2) fun M ⟨motiveEvaluated, last⟩ =>
      Exists.elim (sumEliminate?_elim model A B M _ _ value last) fun b hrest =>
      Exists.elim hrest fun p ⟨branchRead, pairRead⟩ =>
      let domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      let bodyRenamed := evaluateType_rename model stable body _ _ (liftRenaming mapping)
        (modelMap.lift A) B bodyRead
      let newSum := model.sums.operations.sigma ((NativeModel C).toCwf.tySub A modelMap.arrow)
        ((NativeModel C).toCwf.tySub B
          (TypeOver.extensionSubstitution (C := (NativeModel C).toCwf) modelMap.arrow A))
      let motiveMap := modelMap.liftAlong (model.sums.operations.sigma A B) newSum
        (model.sums.substitution.1 modelMap.arrow A B)
      let motiveRenamed := evaluateType_rename model stable motive _ _ (liftRenaming mapping)
        motiveMap M motiveEvaluated
      let branchRenamed := evaluateTerm_rename model stable branch _ _
        (liftRenaming (liftRenaming mapping)) ((modelMap.lift A).lift B) _ branchRead
      let pairRenamed := evaluateTerm_rename model stable pair Γ Δ mapping modelMap _ pairRead
      sigmaElim_rename_step model domain body motive branch pair Γ Δ mapping modelMap value
        A B M b p branchRead pairRead last domainRenamed bodyRenamed motiveRenamed branchRenamed pairRenamed

  | _, _, .quote predicate, Γ, Δ, mapping, modelMap, value, evaluated => by
      change bindResult (model.evaluatePredicate Δ predicate) _ = some value at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨φ, predicateRead, last⟩
      have actual : (⟨nativeOmega Δ.1, nativeQuote φ⟩ : NativeValue Δ.1) = value := Option.some.inj last
      have predicateRenamed := evaluatePredicate_rename model stable predicate Γ Δ mapping modelMap φ predicateRead
      rw [TermExpr.rename, ← actual, quote_value_substitute]
      exact model.evaluate_quote Γ _ _ predicateRenamed
  | _, _, .refine domain predicate term, Γ, Δ, mapping, modelMap, value, evaluated => by
      rw [evaluateTerm] at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨A, domainRead, rest⟩
      change bindResult (model.evaluatePredicate (Δ.snoc A) predicate) _ = some value at rest
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨φ, predicateRead, last⟩
      rcases (refine?_eq_some_iff _ _ _ _).mp last with ⟨termValue, satisfies, termRead, actual⟩
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have predicateRenamed := evaluatePredicate_rename model stable predicate _ _
        (liftRenaming mapping) (modelMap.lift A) φ predicateRead
      have predicateRenamed' :
          model.evaluatePredicate (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
            (predicate.rename (liftRenaming mapping)) =
          some (φ.preimage (DisplayedPresheafComprehension.totalReindexMap modelMap.arrow A.decoded)) :=
        predicateRenamed.trans (congrArg (fun s => some (φ.preimage s))
          (NativeLocalTypeOperations.local_extensionSubstitution modelMap.arrow A))
      have termRenamed := evaluateTerm_rename model stable term Γ Δ mapping modelMap _ termRead
      rw [TermExpr.rename, evaluateTerm, domainRenamed, bindResult]
      change bindResult (model.evaluatePredicate (Γ.snoc _)
        (predicate.rename (liftRenaming mapping))) _ = _
      rw [predicateRenamed']
      change refine? _ _ (model.evaluateTerm Γ (term.rename mapping)) = _
      rw [termRenamed, ← actual]
      have commute := refine?_substitution modelMap.arrow A φ termValue satisfies
      rw [refine?_supplied A φ termValue satisfies, Option.map_some] at commute
      exact commute.symm
  | _, _, .forget domain predicate term, Γ, Δ, mapping, modelMap, value, evaluated => by
      rw [evaluateTerm] at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨A, domainRead, rest⟩
      change bindResult (model.evaluatePredicate (Δ.snoc A) predicate) _ = some value at rest
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨φ, predicateRead, last⟩
      have checked := last
      rw [forget?] at checked
      rcases (bindResult_eq_some_iff _ _ _).mp checked with ⟨termValue, termChecked, _⟩
      have termRead := (check?_eq_some_iff _ _ _).mp termChecked
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have predicateRenamed := evaluatePredicate_rename model stable predicate _ _
        (liftRenaming mapping) (modelMap.lift A) φ predicateRead
      have predicateRenamed' :
          model.evaluatePredicate (Γ.snoc ((NativeModel C).toCwf.tySub A modelMap.arrow))
            (predicate.rename (liftRenaming mapping)) =
          some (φ.preimage (DisplayedPresheafComprehension.totalReindexMap modelMap.arrow A.decoded)) :=
        predicateRenamed.trans (congrArg (fun s => some (φ.preimage s))
          (NativeLocalTypeOperations.local_extensionSubstitution modelMap.arrow A))
      have termRenamed := evaluateTerm_rename model stable term Γ Δ mapping modelMap _ termRead
      rw [refinement_value_substitute] at termRenamed
      rw [TermExpr.rename, evaluateTerm, domainRenamed, bindResult]
      change bindResult (model.evaluatePredicate (Γ.snoc _)
        (predicate.rename (liftRenaming mapping))) _ = _
      rw [predicateRenamed']
      change forget? _ _ (model.evaluateTerm Γ (term.rename mapping)) = _
      rw [termRenamed]
      have commute := forget?_substitution modelMap.arrow A φ termValue
      rw [termRead] at last
      rw [last, Option.map_some] at commute
      exact commute.symm

theorem evaluatePredicate_rename (model : ModelData S C) (stable : StrictPiSubstitution model.products) :
    {n k : Nat} → (predicate : PropExpr S n) → (Γ : Scope C k) → (Δ : Scope C n) →
    (mapping : Renaming n k) → (modelMap : ModelRenaming Γ Δ mapping) →
    (φ : Subfunctor Δ.1) → model.evaluatePredicate Δ predicate = some φ →
    model.evaluatePredicate Γ (predicate.rename mapping) = some (φ.preimage modelMap.arrow)
  | _, _, .atom symbol arguments, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult ((model.predicateParameters symbol).2.assemble?
        (fun index => model.evaluateTerm Δ (arguments index))) _ = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨actual, assembled, last⟩
      have source : model.predicateAt symbol actual = result := Option.some.inj last
      have argumentsRead := ScopeData.assemble?_sound _ _ actual assembled
      have targetRead : ∀ index, model.evaluateTerm Γ ((arguments index).rename mapping) =
          some ((model.predicateParameters symbol).2.components (modelMap.arrow ≫ actual) index) := by
        intro index
        rw [ScopeData.components_composition]
        exact evaluateTerm_rename model stable (arguments index) Γ Δ mapping modelMap _ (argumentsRead index)
      rw [PropExpr.rename, ← source, model.predicateAt_substitution]
      exact model.evaluate_predicateAtom Γ _ _ _ targetRead
  | _, _, .truth, Γ, Δ, mapping, modelMap, result, evaluated => by
      have source : (⊤ : Subfunctor Δ.1) = result := Option.some.inj evaluated
      rw [← source]
      rfl
  | _, _, .falsehood, Γ, Δ, mapping, modelMap, result, evaluated => by
      have source : (⊥ : Subfunctor Δ.1) = result := Option.some.inj evaluated
      rw [← source]
      rfl
  | _, _, .and first second, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (model.evaluatePredicate Δ first) (fun first =>
        bindResult (model.evaluatePredicate Δ second) (fun second => some (first ⊓ second))) = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨φ, firstRead, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨ψ, secondRead, last⟩
      have firstRenamed := evaluatePredicate_rename model stable first Γ Δ mapping modelMap φ firstRead
      have secondRenamed := evaluatePredicate_rename model stable second Γ Δ mapping modelMap ψ secondRead
      have target := model.evaluate_and Γ _ _ _ _ firstRenamed secondRenamed
      rw [PropExpr.rename]
      have source : φ ⊓ ψ = result := Option.some.inj last
      rw [← source]
      exact target
  | _, _, .or first second, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (model.evaluatePredicate Δ first) (fun first =>
        bindResult (model.evaluatePredicate Δ second) (fun second => some (first ⊔ second))) = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨φ, firstRead, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨ψ, secondRead, last⟩
      have firstRenamed := evaluatePredicate_rename model stable first Γ Δ mapping modelMap φ firstRead
      have secondRenamed := evaluatePredicate_rename model stable second Γ Δ mapping modelMap ψ secondRead
      have target := model.evaluate_or Γ _ _ _ _ firstRenamed secondRenamed
      rw [PropExpr.rename]
      have source : φ ⊔ ψ = result := Option.some.inj last
      rw [← source]
      exact target
  | _, _, .implies first second, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (model.evaluatePredicate Δ first) (fun first =>
        bindResult (model.evaluatePredicate Δ second) (fun second => some (himpPointwise first second))) = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨φ, firstRead, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨ψ, secondRead, last⟩
      have firstRenamed := evaluatePredicate_rename model stable first Γ Δ mapping modelMap φ firstRead
      have secondRenamed := evaluatePredicate_rename model stable second Γ Δ mapping modelMap ψ secondRead
      have target := model.evaluate_implies Γ _ _ _ _ firstRenamed secondRenamed
      rw [PropExpr.rename]
      have source : himpPointwise φ ψ = result := Option.some.inj last
      rw [← source, himpPointwise_eq_himp, preimage_himp, ← himpPointwise_eq_himp]
      exact target
  | _, _, .all domain predicate, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (model.evaluateType Δ domain) (fun A =>
        bindResult (model.evaluatePredicate (Δ.snoc A) predicate)
          (fun φ => some (forallAlong ((NativeModel C).toCwf.wk A) φ))) = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨A, domainRead, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨φ, predicateRead, last⟩
      have source : forallAlong ((NativeModel C).toCwf.wk A) φ = result := Option.some.inj last
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have predicateRenamed := evaluatePredicate_rename model stable predicate _ _
        (liftRenaming mapping) (modelMap.lift A) φ predicateRead
      have target := model.evaluate_all Γ _ _ _ _ domainRenamed predicateRenamed
      have comparison := nativeForall_substitution modelMap.arrow A φ
      rw [PropExpr.rename, ← source]
      exact target.trans (congrArg some comparison).symm
  | _, _, .exists domain predicate, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (model.evaluateType Δ domain) (fun A =>
        bindResult (model.evaluatePredicate (Δ.snoc A) predicate)
          (fun φ => some (φ.image ((NativeModel C).toCwf.wk A)))) = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨A, domainRead, rest⟩
      rcases (bindResult_eq_some_iff _ _ _).mp rest with ⟨φ, predicateRead, last⟩
      have source : φ.image ((NativeModel C).toCwf.wk A) = result := Option.some.inj last
      have domainRenamed := evaluateType_rename model stable domain Γ Δ mapping modelMap A domainRead
      have predicateRenamed := evaluatePredicate_rename model stable predicate _ _
        (liftRenaming mapping) (modelMap.lift A) φ predicateRead
      have target := model.evaluate_exists Γ _ _ _ _ domainRenamed predicateRenamed
      have comparison := nativeExists_substitution modelMap.arrow A φ
      rw [PropExpr.rename, ← source]
      exact target.trans (congrArg some comparison).symm
  | _, _, .holds term, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (check? (model.evaluateTerm Δ term) (nativeOmega Δ.1)) _ = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨value, checked, last⟩
      have termRead := (check?_eq_some_iff _ _ _).mp checked
      have termRenamed := evaluateTerm_rename model stable term Γ Δ mapping modelMap _ termRead
      rw [proposition_value_substitute] at termRenamed
      have source : nativeHolds value = result := Option.some.inj last
      rw [PropExpr.rename, ← source, ← nativeHolds_substituteNative]
      exact model.evaluate_holds Γ _ _ termRenamed
  | _, _, .image type, Γ, Δ, mapping, modelMap, result, evaluated => by
      change bindResult (model.evaluateType Δ type) _ = some result at evaluated
      rcases (bindResult_eq_some_iff _ _ _).mp evaluated with ⟨A, typeRead, last⟩
      have source : Subfunctor.range ((NativeModel C).toCwf.wk A) = result := Option.some.inj last
      have typeRenamed := evaluateType_rename model stable type Γ Δ mapping modelMap A typeRead
      have target := model.evaluate_image Γ _ _ typeRenamed
      have comparison := nativeImage_substitution modelMap.arrow A
      rw [PropExpr.rename, ← source]
      exact target.trans (congrArg some comparison).symm

end

end ModelData

end Mettapedia.TypeTheory.Calculi.NativeDependent.Refinement
