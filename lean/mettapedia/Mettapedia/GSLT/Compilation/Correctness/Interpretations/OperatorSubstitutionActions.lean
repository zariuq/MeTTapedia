module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionAuthored
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.BindingSignatureInterpretation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveInterpretationComposition

/-!
# Registered actions of operator declarations

An authored expression can replace a constructor by a closed native
function. A source view may itself permute the fields of the current
registered declaration. Abstracting in the registered order compensates
for that permutation when the resulting function is applied.

The finite obligation list includes the entire source signature. It
provides the primitive obligations for a typed interpretation of
constants, independently of any observations or rules of a stage.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open ConstantExpansion (Bodies expand expandCtx TypedInterpretation)
open FormationSensitive (ContextFormation Judgment Typing)
open TelescopeAbstraction (closeTerm closeType applyClosed applyClosed_beta)
open ConversionCoherence (StepStar)
open LanguageDef.ModuleSource
open FamilyReading.Receiving (templates)
open IndCompiler.Contextual (Program)
open SourceOperands (value values)

variable {n k : Nat} {e e' e'' : Entry} {images later : Bodies Tower.Head}
  {d : ConstructorNames.Interpretation} {Γ : Context n}

/-- Check each registered declaration at the expanded closed type.
The check covers type families and unchanged symbols as well as edited
operations. -/
def signatureChecks (e : Entry) (images : Bodies Tower.Head) : List Check :=
  (program e).profiles.map fun row => .field .nil (images row.1) (expand images row.2.type)

theorem signature_iff :
    Valid e' (signatureChecks e images) ↔ TypedInterpretation (rules e) (rules e') images := by
  constructor
  · intro valid
    refine ⟨fun h => h,fun h => h,fun h => h,fun h => h,rfl,?_,?_⟩
    · intro name A known
      change (DependentFormation.extend Tower.rules e.registration.profiles).constantType name =
        some A at known
      unfold DependentFormation.extend at known
      dsimp only at known
      cases found : e.registration.profiles.lookup name with
      | none => rw [found] at known; contradiction
      | some p =>
        rw [found] at known
        obtain rfl := Option.some.inj known
        obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
        have member : (name,p) ∈ (program e).profiles := by
          change (name,p) ∈ e.registration.profiles
          rw [eq]; simp
        have checked := valid _ (List.mem_map_of_mem member)
        exact ((DependentFormation.answers_iff ..).mp checked).typing
    · intro k x y impossible
      exact impossible.elim
  · intro typed q mem
    obtain ⟨row,present,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp present
    exact (DependentFormation.answers_iff ..).mpr
      ⟨FormationSensitive.ContextFormation.nil,typed.constant ((program e).registered i)⟩

theorem signature_composition (first : Valid e' (signatureChecks e images))
    (second : Valid e'' (signatureChecks e' later)) :
    Valid e'' (signatureChecks e (ConstantExpansion.andThen images later)) :=
  signature_iff.mpr ((signature_iff.mp first).andThen (signature_iff.mp second))

/-- The source field list and the dependent telescope are taken from
the same position of the same view. -/
theorem field_count {label : String}
    (found : ConstructorNames.lookup e.view .operation label = some d) :
    d.source.fields.length = d.before.arity := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (ConstructorNames.available found).1
  obtain ⟨_,_,_,_,_,_,seen⟩ := e.lookup_source i
  have layout := ConstructorNames.common_image seen
  have source := (ConstructorNames.selected seen).1
  rw [source]
  have size : ∀ {xs ys : List String} {name : DeclName} {a : ConstructorNames.Image},
      ConstructorNames.layout name xs ys = some a → xs.length = a.source := by
    intro xs ys name a ok
    unfold ConstructorNames.layout at ok
    split at ok
    · cases ok; rfl
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      rfl
  exact size layout

/-- Abstract over the registered telescope. The declaration body
expects arguments in the order of its original visible fields. -/
def closeImage (images : Bodies Tower.Head) (d : ConstructorNames.Interpretation) (body : Term d.before.arity) :
    Term 0 :=
  closeTerm (expandCtx images d.after.arguments) (rename d.change.slots body)

private theorem expandProduct (images : Bodies Tower.Head) (Γ : Context n) (A : Term n) :
    expand images (closeType Γ A) = closeType (expandCtx images Γ) (expand images A) := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact ih _

/-- A check at the open formal arguments produces the closed typing
required by the registered signature, including dependent result types. -/
theorem closeImage_typed {body : Term d.before.arity}
    (generic : Typing (rules e') (expandCtx images d.before.arguments) body
      (expand images d.before.result))
    (formed : ContextFormation (rules e') (expandCtx images d.after.arguments)) :
    Typing (rules e') .nil (closeImage images d body) (expand images d.after.type) := by
  have renames : CtxRen (expandCtx images d.before.arguments)
      (expandCtx images d.after.arguments) d.change.slots := by
    intro i
    rw [ConstantExpansion.expandCtx_lookup,ConstantExpansion.expandCtx_lookup,
      d.change.fields,ConstantExpansion.expand_rename]
  have shifted := generic.renameTyping renames
  rw [← ConstantExpansion.expand_rename,d.change.result] at shifted
  rw [LanguageDef.DependentSignatures.Profile.type,expandProduct]
  refine FormationCheckedTelescopePrograms.close_typed (DependentFormation.regular e'.registration)
    ?_ formed shifted
  intro u v left right
  cases left with
  | sort l =>
    cases right with
    | sort r => exact ⟨_,.sort (.max l r),.sorts l r⟩

/-- Applying the installed interpretation cancels exactly the checked
permutation. Neither duplication nor deletion is constrained in the
open body itself. -/
theorem closeImage_beta {body : Term d.before.arity}
    (chosen : images d.name = closeImage images d body)
    (args : Assignment d.before.arity n) :
    BetaSteps (expand images (ConstructorNames.apply d args))
      (subst (fun i => expand images (args i)) body) := by
  rw [ConstructorNames.apply,LanguageDef.DependentSignatures.ConstructorImage.interpreted,
    LanguageDef.DependentSignatures.Profile.apply,
    BindingSignatureEmbedding.ClosedOperators.expand_applyClosed images _
      (expandCtx images d.after.arguments),expand,chosen,closeImage]
  have reduced := applyClosed_beta (expandCtx images d.after.arguments)
    (d.change.move fun i => expand images (args i)) (rename d.change.slots body)
  rw [d.change.substitute] at reduced
  exact reduced

theorem beta_in_entry (e : Entry) {x y : Term n} (steps : BetaSteps x y) :
    StepStar (rules e) x y := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih =>
    refine .tail ih ?_
    have moved := step.mapHead (sourceEq := fun _ _ => False) (sourceRoot := .empty)
      (targetEq := (rules e).headEq)
      (targetRoot := (rules e).computation) (fun x => x)
      (fun impossible => False.elim impossible) (fun impossible => False.elim impossible)
    simpa only [Tm.mapHead_id] using moved

variable {A P : Program} {r : ModuleGrammar.Reader} {op : Rule} {label : String} {term : Atom}
  {names : Binders} {args : List Atom} {fields : List (SourceOperands.Member n)}
  {raw : Term d.before.arity} {σ : Assignment d.before.arity n}

/-- A source application is read using its lexical constructor view.
Its fields can already have been reduced by earlier applications of
other templates. Those reductions lift through the entire open body,
including every copy of a field and every new binder. -/
theorem registered_image_of_beta
    (formed : A.root.Formed)
    (found : ConstructorNames.lookup A.root.entry.view .operation (Pattern.literalHead label) = some d)
    (parsed : templates r P d.source.fields label term = .ok op)
    (direct : directImage P.root op.image)
    (opened : expression P.root.entry (fun _ => none) op.image = some raw)
    (checked : Valid P.root.entry (signatureChecks A.root.entry images))
    (chosen : images d.name = closeImage images d (rename Fin.rev raw))
    (context : ContextFormation (rules A.root.entry) Γ)
    (input : FormationSensitive.CtxMor (rules A.root.entry) d.before.arguments Γ σ)
    (displayed : args.all (directOperand P.root))
    (seen : values P.root n names args = .ok fields)
    (matched : List.Forall₂ BetaSteps (forward (fun i => expand images (σ i))) (fields.map Prod.snd)) :
    ∃ a p t, imageAt names op args = .ok a ∧ value P.root n names a = .ok (p,t) ∧
      BetaSteps (expand images (ConstructorNames.apply d σ)) t ∧
      Judgment (rules P.root.entry) (expandCtx images Γ) t
        (expand images (subst σ d.before.result)) := by
  have arity := (template_source parsed).2.1.trans (field_count found)
  obtain ⟨symbol,k,image,scope⟩ := op
  change k = d.before.arity at arity
  subst k
  let op : Rule := ⟨symbol,d.before.arity,image,scope⟩
  have generic : OpenBody P.root.entry op (rename Fin.rev raw) :=
    ⟨raw,directImage_denotes direct opened,rfl⟩
  let pureBeta := { rules P.root.entry with headEq := fun _ _ => False, computation := .empty }
  have length : (fields.map Prod.snd).length = d.before.arity := by
    rw [← matched.length_eq]
    simp [forward]
  obtain ⟨τ,assigned⟩ : ∃ τ : Assignment d.before.arity n, fields.map Prod.snd = forward τ := by
    exact ⟨_,(vector_iff ..).mp (by unfold vector; rw [dite_eq_left length])⟩
  rw [assigned] at matched
  have inner := AlgebraicParallel.stepStar_substitute (rules := pureBeta)
    (advanceEntries (R := pureBeta) matched) (rename Fin.rev raw)
  obtain ⟨a,p,t,made,read,steps⟩ := generic.imageAt pureBeta (directImage_display direct)
    (fun x mem => directOperand_sound (List.all_eq_true.mp displayed x mem)) seen assigned
  have path : BetaSteps (expand images (ConstructorNames.apply d σ)) t :=
    (closeImage_beta chosen σ).trans (inner.trans steps)
  have selected : constructor A.root.entry (Pattern.literalHead label) = some d := by
    simp [constructor,found]
  have known := declared_head formed.constants (position := none) (current := A.root.entry)
    rfl selected Γ
  have source : Judgment (rules A.root.entry) Γ (ConstructorNames.apply d σ)
      (subst σ d.before.result) :=
    ⟨context,(ConstructorNames.typed d known input).typing⟩
  exact ⟨a,p,t,made,read,path,preserves ((signature_iff.mp checked).judgment source)
    (beta_in_entry _ path)⟩

/-- A source application is read using its lexical constructor view.
Its interpretation is a closed replacement in the registered signature.
The surface image reaches the same term by pure higher-order reduction,
typed at the expanded dependent result of the original application. -/
theorem registered_image
    (formed : A.root.Formed)
    (found : ConstructorNames.lookup A.root.entry.view .operation (Pattern.literalHead label) = some d)
    (parsed : templates r P d.source.fields label term = .ok op)
    (direct : directImage P.root op.image)
    (opened : expression P.root.entry (fun _ => none) op.image = some raw)
    (checked : Valid P.root.entry (signatureChecks A.root.entry images))
    (chosen : images d.name = closeImage images d (rename Fin.rev raw))
    (context : ContextFormation (rules A.root.entry) Γ)
    (input : FormationSensitive.CtxMor (rules A.root.entry) d.before.arguments Γ σ)
    (displayed : args.all (directOperand P.root))
    (seen : values P.root n names args = .ok fields)
    (matched : fields.map Prod.snd = forward (fun i => expand images (σ i))) :
    ∃ a p t, imageAt names op args = .ok a ∧ value P.root n names a = .ok (p,t) ∧
      BetaSteps (expand images (ConstructorNames.apply d σ)) t ∧
      Judgment (rules P.root.entry) (expandCtx images Γ) t
        (expand images (subst σ d.before.result)) := by
  apply registered_image_of_beta formed found parsed direct opened checked chosen context input
    displayed seen
  rw [matched]
  exact List.forall₂_iff_get.mpr ⟨rfl,fun _ _ _ => .refl⟩

#print axioms signature_iff
#print axioms signature_composition
#print axioms closeImage_typed
#print axioms closeImage_beta
#print axioms registered_image_of_beta
#print axioms registered_image

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
