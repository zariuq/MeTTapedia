module

public import Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader

import all Mettapedia.GSLT.Compilation.EvaluationMixedBindingReader
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Decidable source checks for the mixed binding reader

The checks inspect constructor parameter lists, authored occurrence
addresses, sorts of variables on the guest sides and the source's declared
strict order. They do not execute the generated module reader.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.ModuleSource
open LanguageDef.WellSorted (parameterType? FreeTypeContext)
open LanguageDef.SchemaSortInference (pairOccurrences)
open Uniform.WellFormedCheck (ruleSorts)

def baseField : TermParam → Bool
  | .simple _ (.base _) => true
  | _ => false

private theorem base_field {p : TermParam} : baseField p = true ↔ ∃ n ty, p = .simple n (.base ty) := by
  cases p with
  | simple n ty => cases ty <;> simp [baseField]
  | abstractionNamed | multiAbstractionNamed => simp [baseField]

def oneBinder : List TermParam → Bool
  | [p] => slotDepth p == 1 && (match parameterType? p with | some (.arrow ..) => true | _ => false)
  | _ => false

private theorem binder_field (ps : List TermParam) : oneBinder ps = true ↔
    ∃ p a b, ps = [p] ∧ slotDepth p = 1 ∧ parameterType? p = some (.arrow a b) := by
  cases ps with
  | nil => simp [oneBinder]
  | cons p rest =>
    cases rest with
    | cons => simp [oneBinder]
    | nil =>
      cases h : parameterType? p with
      | none => simp [oneBinder,h]
      | some ty => cases ty <;> simp [oneBinder,h]

def constructorCheck (g : GrammarRule) := g.params.all baseField || oneBinder g.params

theorem constructorCheck_iff (g : GrammarRule) : constructorCheck g = true ↔ ReadableConstructor g := by
  simp only [constructorCheck,ReadableConstructor,Bool.or_eq_true,List.all_eq_true,base_field,binder_field]

mutual
  def locatedCheck (l : LanguageDef.Source) : Pattern → Bool
    | .fvar _ | .bvar _ => true
    | .apply h xs => (l.terms.any fun g => g.label == h) && locatedArguments l xs
    | .lambda _ t | .multiLambda _ _ t => locatedCheck l t
    | .subst t u => locatedCheck l t && locatedCheck l u
    | .collection .. => false
  def locatedArguments (l : LanguageDef.Source) : List Pattern → Bool
    | [] => true
    | x :: xs => locatedCheck l x && locatedArguments l xs
end

mutual
  private theorem checked_location (l : LanguageDef.Source) : ∀ t, locatedCheck l t = true → LocatedSyntax l t
    | .fvar x,_ => .fvar x
    | .bvar i,_ => .bvar i
    | .lambda b t,h => .lam b (checked_location l t h)
    | .multiLambda n ns t,h => .multi n ns (checked_location l t h)
    | .subst t u,h => .subst (checked_location l t (Bool.and_eq_true_iff.mp h).1)
        (checked_location l u (Bool.and_eq_true_iff.mp h).2)
    | .collection ..,h => by contradiction
    | .apply name xs,h => by
      obtain ⟨header,args⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨g,found,same⟩ := List.any_eq_true.mp header
      exact eq_of_beq same ▸ LocatedSyntax.app g found xs (checked_arguments l xs args)
  private theorem checked_arguments (l : LanguageDef.Source) : ∀ xs, locatedArguments l xs = true → ∀ t ∈ xs, LocatedSyntax l t
    | [],_,_,h => nomatch h
    | x :: xs,h,t,mem => by
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      have first := checked_location l x head
      rcases List.mem_cons.mp mem with same | later
      · exact same ▸ first
      · exact checked_arguments l xs tail t later
end

theorem locatedCheck_iff (l : LanguageDef.Source) (t : Pattern) : locatedCheck l t = true ↔ LocatedSyntax l t := by
  refine ⟨checked_location l t,?_⟩
  intro formed
  induction formed with
  | fvar | bvar => rfl
  | lam _ _ ih => exact ih
  | multi _ _ _ ih => exact ih
  | subst _ _ left right => exact Bool.and_eq_true_iff.mpr ⟨left,right⟩
  | app g member xs _ ih =>
    refine Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨g,member,beq_self_eq_true _⟩,?_⟩
    clear * - ih
    induction xs with
    | nil => rfl
    | cons x xs rec_ =>
      exact Bool.and_eq_true_iff.mpr ⟨ih _ List.mem_cons_self,rec_ (fun y mem => ih _ (List.mem_cons_of_mem _ mem))⟩

def sourceForm (l : LanguageDef.Source) (t : Pattern) :=
  etaLong l [] 0 t == t && bindNames [] t == t && explicitSubst t == t

private theorem source_form (l : LanguageDef.Source) (t : Pattern) : sourceForm l t = true ↔ RepresentedGuest l t := by
  simp [sourceForm,RepresentedGuest,and_assoc]

def variableSorts (l : LanguageDef.Source) (r : RewriteRule) (ty : String) : Bool :=
  ((r.left.freeFvarNames ++ r.right.freeFvarNames).all fun x => (FreeTypeContext.ofList r.typeContext x).isSome) &&
    (pairOccurrences l r.left r.right (.base ty)).all fun e => FreeTypeContext.ofList r.typeContext e.name == some e.sort

private theorem variable_sorts (l : LanguageDef.Source) (r : RewriteRule) (ty : String) :
    variableSorts l r ty = true ↔ SuppliedSorts l r ty := by
  simp only [variableSorts,SuppliedSorts,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]

def checkedRoots (l : LanguageDef.Source) (r : RewriteRule) := (ruleSorts l r).all fun
  | .base name => l.typeNames.contains name && variableSorts l r name
  | _ => true

private theorem checked_roots (l : LanguageDef.Source) (r : RewriteRule) : checkedRoots l r = true ↔
    ∀ root, .base root ∈ ruleSorts l r → root ∈ l.typeNames ∧ SuppliedSorts l r root := by
  rw [checkedRoots,List.all_eq_true]
  constructor
  · intro test root at_
    exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (test (.base root) at_)).1,
      (variable_sorts ..).mp (Bool.and_eq_true_iff.mp (test (.base root) at_)).2⟩
  · intro test ty at_
    cases ty with
    | base root => exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (test _ at_).1,(variable_sorts ..).mpr (test _ at_).2⟩
    | _ => rfl

def sourceBinding (l : LanguageDef.Source) (r : RewriteRule) : Bool := match r.bindings with
  | none => Match.binderFree r.left && Match.binderFree r.right
  | some d => admittedFor r d && dependencySortsDeclared l d && r.eraseBinderMetadata == r

def ruleCheck (l : LanguageDef.Source) (r : RewriteRule) : Bool :=
  locatedCheck l r.left && locatedCheck l r.right && sourceForm l r.left && sourceForm l r.right &&
    checkedRoots l r && sourceBinding l r

theorem ruleCheck_iff (l : LanguageDef.Source) (r : RewriteRule) : ruleCheck l r = true ↔ ReadableRule l r := by
  simp only [ruleCheck,Bool.and_eq_true,locatedCheck_iff,source_form,checked_roots]
  cases h : r.bindings with
  | none =>
    simp [sourceBinding,h]
    constructor
    · rintro ⟨⟨⟨⟨⟨L,R⟩,lf⟩,rf⟩,roots⟩,left,right⟩
      exact ⟨L,R,lf,rf,roots,.inl ⟨h,left,right⟩⟩
    · rintro ⟨L,R,lf,rf,roots,⟨_,left,right⟩ | ⟨_,bad,_⟩⟩
      · exact ⟨⟨⟨⟨⟨L,R⟩,lf⟩,rf⟩,roots⟩,left,right⟩
      · simp [h] at bad
  | some d =>
    simp [sourceBinding,h]
    constructor
    · rintro ⟨⟨⟨⟨⟨L,R⟩,lf⟩,rf⟩,roots⟩,⟨proper,sorts⟩,canon⟩
      exact ⟨L,R,lf,rf,roots,.inr ⟨d,h,proper,sorts,canon⟩⟩
    · rintro ⟨L,R,lf,rf,roots,⟨bad,_⟩ | ⟨e,eq,proper,sorts,canon⟩⟩
      · simp [h] at bad
      · obtain rfl := Option.some.inj (h.symm.trans eq)
        exact ⟨⟨⟨⟨⟨L,R⟩,lf⟩,rf⟩,roots⟩,⟨proper,sorts⟩,canon⟩

def slotCheck (g : GrammarRule) (i : Nat) : Bool := (g.params[i]?).any baseField

private theorem slot_check (g : GrammarRule) (i : Nat) : slotCheck g i = true ↔
    ∃ name sort, g.params[i]? = some (.simple name (.base sort)) := by
  cases h : g.params[i]? with
  | none => simp [slotCheck,h]
  | some p => simp [slotCheck,h,base_field]

def hasRoot (l : LanguageDef.Source) (r : RewriteRule) := (ruleSorts l r).any fun | .base _ => true | _ => false

protected theorem has_root (l : LanguageDef.Source) (r : RewriteRule) : hasRoot l r = true ↔
    ∃ t, .base t ∈ (LanguageDef.EquationSortInference.rootSorts l (LanguageDef.SortedRewriting.instanceContext r) r.left).getD [] ∨
      .base t ∈ (LanguageDef.EquationSortInference.rootSorts l (LanguageDef.SortedRewriting.instanceContext r) r.right).getD [] := by
  rw [hasRoot,List.any_eq_true]
  simp only [ruleSorts,List.mem_eraseDups,List.mem_append]
  constructor
  · rintro ⟨ty,mem,h⟩
    cases ty <;> first | exact ⟨_,mem⟩ | contradiction
  · rintro ⟨root,mem⟩; exact ⟨.base root,mem,rfl⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (has_root)

protected theorem parameter_of_constructor {g : GrammarRule} (read : ReadableConstructor g) (p : TermParam)
    (inside : p ∈ g.params) : BindingParameter p := by
  rcases read with base | ⟨q,_,_,one,depth,_⟩
  · obtain ⟨_,_,rfl⟩ := base p inside; trivial
  · obtain rfl := List.mem_singleton.mp (one ▸ inside)
    cases p <;> trivial
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)

structure MixedSource (l : LanguageDef.Source) (s : Spec) : Prop where
  quiet : ∀ r ∈ l.rewrites, r.premises = []
  arity : BinderArity.first? l = none
  base : BaseSlotsFor l s
  located : LocatedRootsFor l
  regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead
  constructors : ∀ g ∈ l.terms, ReadableConstructor g
  rules : ∀ r ∈ l.rewrites, ReadableRule l r

def mixedSourceCheck (l : LanguageDef.Source) (s : Spec) : Bool :=
  (BinderArity.first? l).isNone &&
  (l.terms.all fun g => g.label != Pattern.evalHead && constructorCheck g && (s.order g.label).all (slotCheck g)) &&
  (l.rewrites.all fun r => r.premises.isEmpty && hasRoot l r && ruleCheck l r)

/-- Exact recognition of the stated source class. Other accepted source
forms can still be tested by the individual reader characterization. -/
theorem mixedSourceCheck_iff (l : LanguageDef.Source) (s : Spec) :
    mixedSourceCheck l s = true ↔ MixedSource l s := by
  simp only [mixedSourceCheck,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,bne_iff_ne,
    constructorCheck_iff,slot_check,List.isEmpty_iff,has_root,ruleCheck_iff]
  constructor
  · rintro ⟨⟨arity,gs⟩,rs⟩
    exact ⟨fun r mem => (rs r mem).1.1,arity,fun g mem => (gs g mem).2,fun r mem => (rs r mem).1.2,
      fun g mem => (gs g mem).1.1,fun g mem => (gs g mem).1.2,fun r mem => (rs r mem).2⟩
  · intro h
    exact ⟨⟨h.arity,fun g mem => ⟨⟨h.regular g mem,h.constructors g mem⟩,h.base g mem⟩⟩,
      fun r mem => ⟨⟨h.quiet r mem,h.located r mem⟩,h.rules r mem⟩⟩

theorem always_reads_checked {m : Machine} (source : mixedSourceCheck m.language m.spec = true) :
    ∃ c e, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e := by
  have h := (mixedSourceCheck_iff ..).mp source
  exact always_reads_mixed h.quiet h.arity (fun g mem => parameter_of_constructor (h.constructors g mem))
    h.base h.located h.regular h.constructors h.rules

private theorem ReadableRule.settled {l : LanguageDef.Source} {r : RewriteRule} (ready : ReadableRule l r)
    (quiet : r.premises = []) : SettledRow l r := by
  refine ⟨?_,ready.left,ready.right,ready.leftForm,ready.rightForm⟩
  rcases ready.binding with ⟨plain,left,right⟩ | ⟨d,known,_,_,canonical⟩
  · have same : {r with premises := []} = r := by rw [←quiet]
    have fixed : r.eraseBinderMetadata = r := by
      simp [RewriteRule.eraseBinderMetadata,quiet,Pattern.eraseBinderMetadata_of_binderFree left,
        Pattern.eraseBinderMetadata_of_binderFree right,same]
    simp [CheckedBindingRead.alreadySpecified,fixed,plain,quiet,left,right]
  · simp [CheckedBindingRead.alreadySpecified,canonical,known]

def rootHead : Pattern → Bool | .apply .. => true | _ => false

def mixedContractionCheck (l : LanguageDef.Source) (s : Spec) :=
  mixedSourceCheck l s && (l.rewrites.all (fun r => rootHead r.left && contractionClass r) &&
    l.terms.all (fun g => Administration.Selected.check (layout l) l g.category g.label))

/-- For every source admitted by this check the ordinary public reader
succeeds. The entire read contraction table realizes and reflects the
independent reference step for every constructor, continuation and choice
of relation environments, including competing directional rewrites. -/
theorem installed_contractions {m : Machine} (check : mixedContractionCheck m.language m.spec = true) :
    let n := layout m.language
    ∃ c e, emit m = .ok c ∧ ModuleProgram.read [] c.module_ = .ok e ∧
      ∀ g ∈ m.language.terms, ∀ (src dst : Engine.RelationEnv) (xs : List Pattern) (k out : Pattern),
        (ReferenceStep.Step dst e.language.eraseBinderMetadata (.apply (n.reduce g.category) [.apply g.label xs,k]) out ↔
          ∃ t, ReferenceStep.Step src m.language (.apply g.label xs) t ∧ out = .apply (n.eval g.category) [t,k]) ∧
        (ReferenceStep.Fixed.Step dst e.language.eraseBinderMetadata (.apply (n.reduce g.category) [.apply g.label xs,k]) out ↔
          ∃ t, ReferenceStep.Fixed.Step src m.language (.apply g.label xs) t ∧ out = .apply (n.eval g.category) [t,k]) := by
  obtain ⟨read,tests⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨rows,aligned⟩ := Bool.and_eq_true_iff.mp tests
  have source := (mixedSourceCheck_iff ..).mp read
  obtain ⟨c,e,em,accepted⟩ := always_reads_checked read
  have heads (r : RewriteRule) (mem : r ∈ m.language.rewrites) : ∃ h xs, r.left = .apply h xs := by
    have test := (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp rows) r mem)).1
    cases L : r.left <;> first | exact ⟨_,_,rfl⟩ | simp [rootHead,L] at test
  have scope (r : RewriteRule) (mem : r ∈ m.language.rewrites) (ty : String) (present : .base ty ∈ ruleSorts m.language r) :=
    ((source.rules r mem).roots ty present).1
  refine ⟨c,e,em,accepted,?_⟩
  intro g member
  obtain ⟨c',_,em',_,agrees⟩ := public_contractions_iff m.admitted.valid
    (LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree)
    source.quiet source.arity (fun h hh => parameter_of_constructor (source.constructors h hh)) source.regular
    (fun r mem => (source.rules r mem).settled (source.quiet r mem)) scope source.base source.located heads
    (readable_scopes source.regular source.rules) member
    (fun r mem _ => (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp rows) r mem)).2)
    (List.all_eq_true.mp aligned g member)
  have same := Except.ok.inj (em'.symm.trans em)
  subst c'
  exact agrees e accepted

#print axioms installed_contractions
#print axioms always_reads_checked
#print axioms mixedSourceCheck_iff
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
