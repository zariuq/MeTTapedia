module

public import Mettapedia.GSLT.Compilation.Correctness.CoreRewritesBinders
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredReadOfTyping
public import Mettapedia.GSLT.Compilation.Correctness.RightElaborationOfTyping
public import Mettapedia.OSLF.MeTTaIL.GeneralEquationCanonical
public import Mettapedia.OSLF.Framework.DerivedModalities

/-!
# Adequacy of scoped congruence rules from source typing

Compiling an input pattern visits exactly the source metavariables in order.
Consequently the binder class can be tested on a rewrite before any redex
sort is selected. The occurrence theorem concerns successful elaborations:
an arbitrary structure with a manually supplied list of occurrences need
not record the variables visited by the reader.

`transform_adequate_of_binder_typing` replaces a hypothesis of successful
compilation by source conditions. A step premise opens a telescope and
relates two metavariables at its result sort. Its target may be a new
variable. Both endpoints elaborate at their own addresses because the full
spine of a telescope supplies every bound variable at its own sort.

The fragment has constructor-headed inputs without rests and canonical
object outputs with vector collections only. Constructor labels and
vector carriers are unambiguous. The theorem quantifies over ambient
contexts, including open terms.

The reduction span of answered calls yields the OSLF possibility and
universal forward modalities for any predicate on the next pattern.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration
open SchemaElaboration RawInstantiation
open ScopedStepInference (Authored)

variable {language : LanguageDef.Source} {rule : RewriteRule} {spec : RuleBindingSpec}

private theorem wrap_names {parameter : TermParam} {binders : List TypeExpr} {ty : TypeExpr}
    (scope : ParameterScope parameter binders ty) (body : Pattern) :
    (scope.wrap body).freeFvarNames = body.freeFvarNames := by
  cases scope <;> rfl

private theorem argument_names (compile : InputCompiler language rule spec)
    (children : ∀ locals path source sort compiled,
      compile locals path source sort = some compiled →
        compiled.inputOccurrences.map inputName = source.freeFvarNames)
    (locals : List TypeExpr) (path : List Nat) :
    ∀ sources offset parameters
      (args : CompiledConstructorArguments language rule spec locals parameters sources),
      compileConstructorArguments? compile locals path offset parameters sources = some args →
        args.inputOccurrences.map inputName = Pattern.freeFvarNamesList sources := by
  refine compileConstructorArguments?_observes compile locals path
    (fun _ _ sources args => args.inputOccurrences.map inputName = Pattern.freeFvarNamesList sources) ?_ ?_
  · intro offset
    rfl
  · intro offset parameter parameters source sources body head tail _ headFound tailNames
    have headNames := children _ _ _ _ head headFound
    have wraps : source.freeFvarNames = body.body.freeFvarNames :=
      (congrArg Pattern.freeFvarNames body.source_readback.symm).trans (wrap_names body.scope _)
    change (head.inputOccurrences ++ tail.inputOccurrences).map inputName =
      source.freeFvarNames ++ Pattern.freeFvarNamesList sources
    rw [List.map_append, headNames, tailNames, wraps]

private theorem element_names (compile : InputCompiler language rule spec)
    (children : ∀ locals path source sort compiled,
      compile locals path source sort = some compiled →
        compiled.inputOccurrences.map inputName = source.freeFvarNames)
    (locals : List TypeExpr) (path : List Nat) (sort : TypeExpr) :
    ∀ sources offset (elements : CompiledVectorElements language rule spec locals sources sort),
      compileVectorElements? compile locals path offset sort sources = some elements →
        elements.inputOccurrences.map inputName = Pattern.freeFvarNamesList sources := by
  refine compileVectorElements?_observes compile locals path sort
    (fun _ sources args => args.inputOccurrences.map inputName = Pattern.freeFvarNamesList sources) ?_ ?_
  · intro offset
    rfl
  · intro offset source sources head tail headFound tailNames
    change (head.inputOccurrences ++ tail.inputOccurrences).map inputName =
      source.freeFvarNames ++ Pattern.freeFvarNamesList sources
    rw [List.map_append, children _ _ _ _ head headFound, tailNames]

theorem compiled_input_names (site : RulePatternSite) (fuel : Nat) :
    ∀ locals path source sort (compiled : CompiledSchema language rule spec locals source sort),
      compileSchemaWithFuel? language rule spec site fuel locals path source sort = some compiled →
        compiled.inputOccurrences.map inputName = source.freeFvarNames := by
  refine InputAssemblyInvariant.walk
    (observe := fun _ _ source _ compiled =>
      compiled.inputOccurrences.map inputName = source.freeFvarNames) ?_ fuel
  refine {
    bound := fun _ _ _ _ _ _ => rfl
    free := fun _ _ _ _ _ => rfl
    constructor := fun compile children locals path _ sources _ _ args found =>
      argument_names compile children locals path sources 0 _ args found
    abstraction := fun _ _ _ _ _ _ ih => ih
    multiAbstraction := fun _ _ _ _ _ _ _ ih => ih
    vector := ?_
    namedVector := ?_ }
  · intro compile children locals path sources sort elements found
    rw [Pattern.freeFvarNames, Option.toList_none, List.append_nil]
    exact element_names compile children locals path sort sources 0 elements found
  · intro compile children locals path sources _ selected elements found
    rw [Pattern.freeFvarNames, Option.toList_none, List.append_nil]
    exact element_names compile children locals path selected.elementSort sources 0 elements found

variable {n : Fin language.rewrites.length} {ty : TypeExpr}

theorem left_input_names {source : Authored language n ty}
    (read : Authored.read language n ty = some source) :
    source.left.compiled.inputOccurrences.map inputName = (language.rewrites.get n).left.freeFvarNames := by
  have found := elaborateAuthoredSchema?_compilation source.left (read_sides read).1
  have same := compiled_input_names .left _ _ _ _ _ _ found
  exact same.trans ((congrArg Pattern.freeFvarNames
    (source.left.comparison_eq (authored := (language.rewrites.get n).left) rfl)).trans
      (GeneralEquationCanonical.erase_support _).2.1)

theorem leftReads_eq_contains {source : Authored language n ty}
    (read : Authored.read language n ty = some source) (name : String) :
    leftReads source name = (language.rewrites.get n).left.freeFvarNames.contains name := by
  rw [← left_input_names read]
  apply Bool.eq_iff_iff.mpr
  simp [leftReads]

open Match (captureDepth)
open CaptureBindingSpec (captureSpine)

/-- Every premise reads one input at the scope of its capture and produces
a fresh output at the same scope. The two premise ports use that scope
in order. All names here are those of the source declaration. -/
def sourceBinderPremise (r : RewriteRule) (binding : RuleBindingSpec)
    (k : Fin r.premises.length) : Bool :=
  match binderEndpoints (r.premises.get k) with
  | some (binders, x, y) =>
    let spine := some (captureSpine binders.length binders.length)
    r.left.freeFvarNames.contains x && captureDepth x 0 r.left == some binders.length &&
      DeclaredInstantiation.bindingArguments? r binding binders.length x == spine &&
      RuleBinding.dependencies? binding x == some binders &&
      RuleBinding.dependencies? binding y == some binders &&
      RuleBinding.arguments? r binding x (.premise k.val 0 0) [] == spine &&
      RuleBinding.arguments? r binding y (.premise k.val 0 1) [] == spine &&
      !(r.left.freeFvarNames.contains y) && (r.typeContext.map Prod.fst).contains y
  | none => false

/-- A source test independent of the compiled rule, its result sort, and
the choice of an ambient context. -/
def sourceBinderRule (r : RewriteRule) : Bool :=
  match r.bindings with
  | none => false
  | some binding =>
    let supplied := fun name => r.left.freeFvarNames.contains name || (binderTargets r).contains name
    (List.finRange r.premises.length).all (sourceBinderPremise r binding) &&
      decide (binderTargets r).Nodup &&
      r.right.freeFvarNames.all supplied &&
      r.right.hasCanonicalBinderMetadata &&
      r.typeContext.all (fun entry => supplied entry.1)

theorem binderPremise_eq_source {source : Authored language n ty}
    (read : Authored.read language n ty = some source) (k : Fin (language.rewrites.get n).premises.length) :
    binderPremise source k = sourceBinderPremise (language.rewrites.get n) source.left.spec k := by
  unfold binderPremise sourceBinderPremise
  cases binderEndpoints ((language.rewrites.get n).premises.get k) with
  | none => rfl
  | some pair =>
    obtain ⟨binders, x, y⟩ := pair
    simp only [leftReads_eq_contains read, Bool.and_assoc, Bool.and_self, Bool.and_left_comm]

theorem binderRule_eq_source {source : Authored language n ty}
    (read : Authored.read language n ty = some source) :
    binderRule source = sourceBinderRule (language.rewrites.get n) := by
  unfold binderRule sourceBinderRule
  rw [source.left.attached]
  simp only [funext (binderPremise_eq_source read), leftReads_eq_contains read]

theorem inClass_of_source (rules : ∀ r ∈ language.rewrites, sourceBinderRule r = true)
    (n : Fin language.rewrites.length) (ty : TypeExpr)
    (read : (Authored.read language n ty).isSome = true) :
    binderRule ((Authored.read language n ty).get read) = true :=
  (binderRule_eq_source (Option.some_get read).symm).trans (rules _ (List.get_mem _ _))

namespace BinderControls

theorem reads_repeated_arguments_in_order :
    pairSite.left.compiled.inputOccurrences.map inputName = ["M", "M"] :=
  left_input_names (Option.some_get pair_reads).symm

theorem source_accepts_lam : sourceBinderRule lamRule = true := by decide +kernel

theorem source_refuses_compound_premise : sourceBinderRule outsideRule = false := by decide +kernel

end BinderControls

#print axioms compiled_input_names
#print axioms left_input_names
#print axioms leftReads_eq_contains
#print axioms binderRule_eq_source
#print axioms inClass_of_source
#print axioms BinderControls.reads_repeated_arguments_in_order
#print axioms BinderControls.source_accepts_lam
#print axioms BinderControls.source_refuses_compound_premise

section BinderTyping

open Mettapedia.OSLF.Binding

open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (ArgumentsTyped)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck
open Mettapedia.GSLT.Compilation.Correctness.AuthoredReadOfTyping
open Mettapedia.GSLT.Compilation.Correctness.RightElaborationOfTyping
open Mettapedia.GSLT.Compilation.Correctness.LeftElaborationAtFiring
  (compiled_source_object)
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReading_of_declared)
open TargetReification (CanonicalObject)

/-- The arguments of a premise endpoint name all its binders, innermost first. -/
theorem full_spine_typed (bs : List TypeExpr) :
    ArgumentsTyped bs (captureSpine bs.length bs.length) bs := by
  refine List.forall₂_iff_get.mpr ⟨by simp, ?_⟩
  intro i h hi
  exact ⟨i, by simp [captureSpine, List.get_eq_getElem], by simp [hi]⟩

private theorem endpoint_elaborates {site : RulePatternSite} {x : String} {bs : List TypeExpr}
    (attached : (language.rewrites.get n).bindings = some spec)
    (admitted : admittedFor (language.rewrites.get n) spec = true)
    (declared : dependencySortsDeclared language spec = true)
    (atSite : sitePattern? (language.rewrites.get n) site = some (.fvar x))
    (atBinders : siteBinders? (language.rewrites.get n) site = some bs)
    (typed : FreeTypeContext.ofList (instanceContext (language.rewrites.get n)) x = some ty)
    (deps : dependencies? spec x = some bs)
    (args : arguments? (language.rewrites.get n) spec x site [] = some (captureSpine bs.length bs.length)) :
    (elaborateAuthoredOutput? language n site ty).isSome = true := by
  obtain ⟨occ, found⟩ := Option.isSome_iff_exists.mp
    (free_complete attached admitted declared typed deps args (full_spine_typed bs))
  have compiled : ((outputAssembly language (language.rewrites.get n) spec site).walk
      (sourceHeight (.fvar x)) bs [] (.fvar x) ty).isSome = true := by
    simp only [sourceHeight, Assembly.walk, Assembly.step, outputAssembly, found, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.isSome_some]
  obtain ⟨value, read⟩ := Option.isSome_iff_exists.mp compiled
  have checked := instanceContext_sound typed
  have check : GeneralPremise.SchemaTyping.checkSchemaType
      (GeneralPremise.SchemaTyping.declaredDomains language (language.rewrites.get n) bs) language
      (FreeTypeContext.ofList (language.rewrites.get n).typeContext) bs
        (Pattern.fvar x).eraseBinderMetadata ty = true := by
    simp only [GeneralPremise.SchemaTyping.checkSchemaType, Pattern.eraseBinderMetadata, Bool.and_true,
      beq_iff_eq]
    exact checked
  unfold elaborateAuthoredOutput?
  simp only [attached, admitted, declared, atSite, atBinders, Option.bind_eq_bind, Option.bind_some,
    dite_true, check]
  split
  · rename_i missing
    simp only [Pattern.eraseBinderMetadata] at missing
    rw [read] at missing
    cases missing
  · rfl

/-- A scoped premise relates two names at its stated sort. The binding
declaration supplies the telescope and its arguments, checked by the class. -/
def endpointSorts (r : RewriteRule) : Syntax.Premise → Bool
  | .scopedStep ⟨_, result, .fvar x, .fvar y⟩ =>
    let lookup := FreeTypeContext.ofList (instanceContext r)
    lookup x == some result && lookup y == some result
  | _ => false

theorem premise_reads_of_sorts {k : Fin (language.rewrites.get n).premises.length}
    (attached : (language.rewrites.get n).bindings = some spec)
    (admitted : admittedFor (language.rewrites.get n) spec = true)
    (declared : dependencySortsDeclared language spec = true)
    (shape : sourceBinderPremise (language.rewrites.get n) spec k = true)
    (sorted : endpointSorts (language.rewrites.get n) ((language.rewrites.get n).premises.get k) = true) :
    (ScopedStepInference.Premise.read language n k).isSome = true := by
  generalize premiseIs : (language.rewrites.get n).premises.get k = premise at sorted
  unfold endpointSorts at sorted
  split at sorted
  · rename_i bs result x y
    have lookup : (language.rewrites.get n).premises[k.val]? =
        some (.scopedStep ⟨bs, result, .fvar x, .fvar y⟩) := by
      rw [List.getElem?_eq_getElem k.isLt]
      exact congrArg some premiseIs
    simp only [sourceBinderPremise, premiseIs, binderEndpoints, Bool.and_eq_true, beq_iff_eq] at shape
    obtain ⟨⟨⟨⟨⟨⟨-, dx⟩, dy⟩, ax⟩, ay⟩, -⟩, -⟩ := shape
    simp only [Bool.and_eq_true, beq_iff_eq] at sorted
    refine (premise_read_isSome_iff k).mpr ⟨_, lookup, ?_, ?_⟩
    · exact endpoint_elaborates attached admitted declared (by simp only [sitePattern?, lookup]; rfl)
        (siteBinders?_scopedStep _ _ _ lookup _ (by decide)) sorted.1 dx ax
    · exact endpoint_elaborates attached admitted declared (by simp only [sitePattern?, lookup]; rfl)
        (siteBinders?_scopedStep _ _ _ lookup _ (by decide)) sorted.2 dy ay
  · cases sorted

/-- Source checks at the sort of a redex. The left side captures
variables and the right side may also read results of premises.
In particular no condition requires *all* variables to occur on the left. -/
def binderTypingAt (language : LanguageDef.Source) (r : RewriteRule) (binding : RuleBindingSpec)
    (scope : BinderScope) (sort : TypeExpr) : Bool :=
  checkScopedHasType language (captureContext scope (instanceContext r)) [] r.left sort &&
  checkLeftOccurrences r binding scope &&
  checkDeclaredHasType language r binding [] [] r.right sort &&
  r.premises.all (endpointSorts r)

/-- A typed input that matches an object elaborates at the object's sort.
Only the occurrence and input parts of the declaration typing are needed. -/
theorem input_reads_of_typing {scope : BinderScope}
    (attached : (language.rewrites.get n).bindings = some spec)
    (admitted : admittedFor (language.rewrites.get n) spec = true)
    (declared : dependencySortsDeclared language spec = true)
    (typed : binderTypingAt language (language.rewrites.get n) spec scope ty = true)
    (noRest : restNames (language.rewrites.get n).left = [])
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s)
    (fires : ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ []) :
    (elaborateAuthoredSchema? language n .left ty).isSome = true := by
  simp only [binderTypingAt, Bool.and_eq_true] at typed
  have left := checkScopedHasType_sound typed.1.1.1
  have occurrences := checkLeftOccurrences_iff.mp typed.1.1.2
  obtain ⟨bindings, matched⟩ := List.exists_mem_of_ne_nil _ fires
  unfold ReferenceStep.matchRule at matched
  rw [ruleReading_of_declared attached] at matched
  have accepted := LeftElaborationAtFiring.walk_complete attached admitted declared occurrences
    (sourceHeight (language.rewrites.get n).left.eraseBinderMetadata) [] 0 [] (language.rewrites.get n).left s
    bindings rfl canonical (le_refl _) left noRest (depthCoherent_left _) matched
  obtain ⟨compiled, compiledFound⟩ := Option.isSome_iff_exists.mp accepted
  have object := compiled_source_object .left _ _ _ _ _ compiled compiledFound
  have checked : checkHasType language (FreeTypeContext.ofList (language.rewrites.get n).typeContext) []
      (language.rewrites.get n).left.eraseBinderMetadata ty = true :=
    checkHasType_complete_of_object
      ((left.forget fun bound name type lookup =>
        instanceContext_sound (captureContext_sound bound name type lookup)).forget.eraseBinderMetadata) object
  simp only [elaborateAuthoredSchema?, attached, admitted, declared, checked, compiledFound,
    Option.bind_eq_bind, Option.bind_some, sitePattern?, dite_true, Option.pure_def, Option.isSome_some]

/-- At every type at which the reference rule matches, the input, output and
each scoped premise of a well-typed binder rule all elaborate. -/
theorem binder_reads_of_typing {scope : BinderScope}
    (attached : (language.rewrites.get n).bindings = some spec)
    (admitted : admittedFor (language.rewrites.get n) spec = true)
    (declared : dependencySortsDeclared language spec = true)
    (labels : (language.terms.map (·.label)).Nodup)
    (carriers : ∀ declaration ∈ language.terms,
      (vectorConstructorCandidates language declaration.category).length ≤ 1)
    (shape : sourceBinderRule (language.rewrites.get n) = true)
    (typed : binderTypingAt language (language.rewrites.get n) spec scope ty = true)
    (noRest : restNames (language.rewrites.get n).left = [])
    (object : isObjectPattern (language.rewrites.get n).right.eraseBinderMetadata = true)
    (vectors : bagFree (language.rewrites.get n).right = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s)
    (fires : ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ []) :
    (Authored.read language n ty).isSome = true := by
  refine authored_read_isSome_iff.mpr ⟨input_reads_of_typing attached admitted declared typed noRest canonical fires,
    ?_, ?_⟩
  · simp only [binderTypingAt, Bool.and_eq_true] at typed
    simp only [sourceBinderRule, attached, Bool.and_eq_true] at shape
    exact right_elaborates_of_typing attached admitted declared labels carriers
      (checkDeclaredHasType_sound typed.1.2) shape.1.2 object vectors
  · intro k
    simp only [sourceBinderRule, attached, Bool.and_eq_true] at shape
    simp only [binderTypingAt, Bool.and_eq_true] at typed
    exact premise_reads_of_sorts attached admitted declared
      (List.all_eq_true.mp shape.1.1.1.1 k (List.mem_finRange k))
      (List.all_eq_true.mp typed.2 _ (List.get_mem _ k))

/-- Read the input scope from each variable's first occurrence at the
selected sort. Occurrence arguments may permute that scope. -/
def inputScope (language : LanguageDef.Source) (r : RewriteRule) (sort : TypeExpr) : BinderScope :=
  Mettapedia.GSLT.LanguageDef.EquationSortInference.scopeOf
    (Mettapedia.GSLT.LanguageDef.EquationSortInference.occurrences language [] sort r.left)

/-- Every constructor-headed rewrite is sorted at the sorts of its head. -/
def typedBinderRule (language : LanguageDef.Source) (r : RewriteRule) : Bool :=
  match r.bindings, r.left with
  | some binding, .apply label _ =>
    admittedFor r binding && dependencySortsDeclared language binding &&
    decide (restNames r.left = []) && isObjectPattern r.right.eraseBinderMetadata && bagFree r.right &&
    !(redexSorts language label).isEmpty &&
    (redexSorts language label).all fun sort =>
      binderTypingAt language r binding (inputScope language r sort) sort
  | _, _ => false

/-- All checks depend only on the source language. -/
def typedBinderLanguage (language : LanguageDef.Source) : Bool :=
  decide (language.terms.map (·.label)).Nodup &&
  (language.terms.all fun declaration =>
    decide ((vectorConstructorCandidates language declaration.category).length ≤ 1)) &&
  (language.rewrites.all fun r => sourceBinderRule r && typedBinderRule language r)

theorem reads_of_typed_language
    (typed : typedBinderLanguage language = true)
    (n : Fin language.rewrites.length) (ty : TypeExpr) (Γ : List TypeExpr) (s : Term (signatureOf language) Γ ty)
    (canonical : CanonicalObject s)
    (fires : ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ []) :
    (Authored.read language n ty).isSome = true := by
  simp only [typedBinderLanguage, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at typed
  obtain ⟨shape, checked⟩ := typed.2 _ (List.get_mem _ n)
  unfold typedBinderRule at checked
  split at checked
  · rename_i binding label args attached left
    obtain ⟨_, erased⟩ := apply_of_matchRule left fires
    have sort := mem_redexSorts (erase_apply s erased)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
    obtain ⟨⟨⟨⟨⟨⟨admitted, declared⟩, noRest⟩, object⟩, vectors⟩, -⟩, types⟩ := checked
    exact binder_reads_of_typing attached admitted declared typed.1.1 typed.1.2 shape
      (types ty sort) noRest object vectors canonical fires
  · cases checked

open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open ScopedStepInference (claim)

/-- The source checks suffice for the underlying presentation as well as
its execution by calls. -/
theorem holds_adequate_of_binder_typing {relEnv : Engine.RelationEnv}
    (typed : typedBinderLanguage language = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf language) Γ ty, (presentation language).Holds
      (claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p := by
  refine holds_adequate_binder_of_reads (inClass_of_source ?_) (reads_of_typed_language typed) canonical p
  intro r member
  simp only [typedBinderLanguage, Bool.and_eq_true, List.all_eq_true] at typed
  exact (typed.2 r member).1

/-- The compiled calls give precisely the reference steps in every ambient
context. The hypothesis concerns the authored language alone. -/
theorem transform_adequate_of_binder_typing {relEnv : Engine.RelationEnv}
    (typed : typedBinderLanguage language = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf language) Γ ty, ((presentation language).firings (label language)).calls.leastModel
      (claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) () ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p :=
  (exists_congr fun _ => and_congr (transform_iff_holds language _) Iff.rfl).trans
    (holds_adequate_of_binder_typing typed canonical p)

/-- Inverting a contextual occurrence requires distinct arguments even if
the target happens to be closed. This places no restriction on applying
an already known abstraction. -/
theorem no_recovery_of_repeated_argument (dependencies : List TypeExpr) (ambient depth : Nat)
    (arguments : List Pattern) (target : Pattern) (repeated : ¬arguments.Nodup) :
    recoverValue? dependencies ambient depth arguments target = none := by
  cases found : recoverValue? dependencies ambient depth arguments target with
  | none => rfl
  | some value =>
    obtain ⟨_, _, ⟨indices, spine, _⟩, _⟩ := recoverValue?_instance found
    obtain ⟨rfl, _, distinct⟩ := variableSpine?_arguments spine
    have injective : Function.Injective Pattern.bvar := fun _ _ h => Pattern.bvar.inj h
    exact absurd (distinct.map injective) repeated

/-! ## Observing all the answers at one type and context -/

open Mettapedia.OSLF.Framework.DerivedModalities

/-- An edge retains the typed terms on both sides of an answered call.
Its endpoints are observed in the syntax of the reference relation. -/
structure AnsweredStep (language : LanguageDef.Source) (Γ : List TypeExpr) (ty : TypeExpr) where
  source : Term (signatureOf language) Γ ty
  target : Term (signatureOf language) Γ ty
  canonical : CanonicalObject source
  answered : ((presentation language).firings (label language)).calls.leastModel
    (claim (F := objectFrame (signatureOf language))
      (includeTerm (noMetas (signatureOf language)) source)
      (includeTerm (noMetas (signatureOf language)) target)) ()

def answerSpan (language : LanguageDef.Source) (Γ : List TypeExpr) (ty : TypeExpr) : ReductionSpan Pattern where
  Edge := AnsweredStep language Γ ty
  source e := erase e.source
  target e := erase e.target

/-- Every predicate on the next state gives the same possibility test
on the compiled calls and the reference step. -/
theorem diamond_iff_reference (relEnv : Engine.RelationEnv)
    (typed : typedBinderLanguage language = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s)
    (φ : Pattern → Prop) :
    derivedDiamond (answerSpan language Γ ty) φ (erase s) ↔
      ∃ p, ReferenceStep.Fixed.Step relEnv language (erase s) p ∧ φ p := by
  constructor
  · rintro ⟨e, atSource, holds⟩
    change erase e.source = erase s at atSource
    refine ⟨erase e.target, ?_, holds⟩
    rw [← atSource]
    exact (transform_adequate_of_binder_typing typed e.canonical _).mp ⟨e.target, e.answered, rfl⟩
  · rintro ⟨p, step, holds⟩
    obtain ⟨t, answered, rfl⟩ := (transform_adequate_of_binder_typing typed canonical p).mpr step
    exact ⟨(⟨s, t, canonical, answered⟩ : AnsweredStep language Γ ty), rfl, holds⟩

/-- The universal quantifier ranges over outgoing edges, even when the
interpreter can choose between several answers. -/
theorem forward_box_iff_reference (relEnv : Engine.RelationEnv)
    (typed : typedBinderLanguage language = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s)
    (φ : Pattern → Prop) :
    derivedForwardBox (answerSpan language Γ ty) φ (erase s) ↔
      ∀ p, ReferenceStep.Fixed.Step relEnv language (erase s) p → φ p := by
  constructor
  · intro all p step
    obtain ⟨t, answered, rfl⟩ := (transform_adequate_of_binder_typing typed canonical p).mpr step
    exact all (⟨s, t, canonical, answered⟩ : AnsweredStep language Γ ty) rfl
  · intro all e atSource
    change erase e.source = erase s at atSource
    apply all (erase e.target)
    rw [← atSource]
    exact (transform_adequate_of_binder_typing typed e.canonical _).mp ⟨e.target, e.answered, rfl⟩


namespace BinderControls

theorem typed_language : typedBinderLanguage binderLanguage = true := by decide +kernel

/-- Distinguishing the new name from the ambient one changes the possibility
of a step, even with the same surrounding syntax. -/
theorem fresh_opening_distinguishes_arguments (relEnv : Engine.RelationEnv) :
    ¬ derivedDiamond (answerSpan binderLanguage [Controls.T] Controls.T) (· = lamCPattern)
        (erase lamGxy) ∧
    derivedDiamond (answerSpan binderLanguage [Controls.T] Controls.T) (· = lamCPattern)
        (erase lamGyy) := by
  rw [diamond_iff_reference relEnv typed_language lamGxy_canonical.1,
      diamond_iff_reference relEnv typed_language lamGyy_canonical.1,
      lamGxy_canonical.2, lamGyy_canonical.2]
  obtain ⟨stuck, step⟩ := lamGxy_reference relEnv
  exact ⟨fun ⟨p, fires, _⟩ => stuck p fires, ⟨lamCPattern, step, rfl⟩⟩

/-- The result of the premise is available under the binder. -/
theorem typed_lam_fires (relEnv : Engine.RelationEnv) :
    ∃ t : Term (signatureOf binderLanguage) [] Controls.T,
      ((presentation binderLanguage).firings (label binderLanguage)).calls.leastModel
        (claim (F := objectFrame (signatureOf binderLanguage))
          (includeTerm (noMetas (signatureOf binderLanguage)) lamF)
          (includeTerm (noMetas (signatureOf binderLanguage)) t)) () ∧ erase t = lamXPattern := by
  apply (transform_adequate_of_binder_typing (relEnv := relEnv) typed_language lamF_canonical.1 _).mpr
  rw [lamF_canonical.2]
  exact lamF_reference relEnv

/-- Changing only the premise sort leaves the dependency spines in the
binder class. The typing test must still reject the changed declaration. -/
def wrongPremise : RewriteRule :=
  { lamRule with premises := [.scopedStep ⟨[Controls.T], .base "Other", .fvar "M", .fvar "M'"⟩] }

theorem wrong_premise_rejected :
    sourceBinderRule wrongPremise = true ∧
    typedBinderRule binderLanguage wrongPremise = false :=
  by decide +kernel

theorem wrong_result_sort :
    binderTypingAt binderLanguage lamRule lamSpec (inputScope binderLanguage lamRule Controls.T)
        (.base "Wrong") = false :=
  by decide +kernel

end BinderControls

#print axioms binder_reads_of_typing
#print axioms holds_adequate_of_binder_typing
#print axioms no_recovery_of_repeated_argument
#print axioms transform_adequate_of_binder_typing
#print axioms BinderControls.typed_language
#print axioms BinderControls.typed_lam_fires
#print axioms diamond_iff_reference
#print axioms forward_box_iff_reference
#print axioms BinderControls.fresh_opening_distinguishes_arguments
#print axioms BinderControls.wrong_premise_rejected
#print axioms BinderControls.wrong_result_sort

end BinderTyping

#print axioms full_spine_typed
#print axioms premise_reads_of_sorts

end Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
