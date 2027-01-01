module

public import Mettapedia.GSLT.Compilation.Correctness.TypedRuleExecution

/-!
# Obtaining the common assignment from a binding declaration

At an explicit occurrence the source of the body and its binding
arguments are fixed by the rule. In particular a parameter first
encountered as a premise reply lives in the dependency telescope of
that parameter. Neither a contextual environment nor a comparison of
the two machines' answers is an input to the result theorem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedTemplate

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding OccurrenceDependencies
open DeclaredInstantiation (assignment contextualValue? bindingArguments? lookup_assignment)
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open ScopedPatterns ScopedPremiseCorrespondence ResultDependencies

variable {l : LanguageDef.Source} {f : FreeTypeContext} {A Γ : List TypeExpr}
    {s : TypeExpr} {bs : Bindings} {r : RewriteRule} {b : RuleBindingSpec}
    {x : String} {path : List ℕ} {kind : Option CollType}

/-- The declaration determines where and how a value was captured. -/
structure Origin (c : Cell l f A Γ s) (r : RewriteRule) (b : RuleBindingSpec)
    (bs : Bindings) (x : String) : Prop where
  found : bs.lookup x = some c.captured.val
  scope : captureDepth x 0 (Inputs.schematic.sites r) = some c.origin.length
  domains : dependencies? b x = some c.ds
  spine : bindingArguments? r b c.origin.length x = some (CollectionRun.supplied c.binders).raw

def bodies (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) (A : List TypeExpr) :=
  assignment r b (Inputs.schematic.sites r) A.length bs

def resultArgs (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) : Operands :=
  if computedResult r b then fun x path d =>
    (arguments? r b x .right path).bind ((outputFrame r b).expressions bs d)
  else written r b .right

variable {c : Cell l f A Γ s}

theorem Origin.explicit (h : Origin c r b bs x) : implicitCapture r b x = false := by
  have someRow : b.dependencies.any (fun e => e.1 == x) = true := by
    by_contra absent
    have no : b.dependencies.filter (fun e => e.1 == x) = [] :=
      List.filter_eq_nil_iff.mpr (fun a ha yes => absent (List.any_eq_true.mpr ⟨a,ha,yes⟩))
    have deps := h.domains
    simp [dependencies?,no] at deps
  simp [implicitCapture,someRow]

theorem Origin.context (h : Origin c r b bs x) :
    ScopedRuleMatching.lookup (bodies r b bs A) x = some c.closure := by
  have room : c.captured.val.looseBVarRange - c.origin.length ≤ A.length := by
    have fits := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp c.captured.property.2.2.2
    rw [List.length_append] at fits
    omega
  obtain ⟨⟨key,w⟩, got,eq⟩ := Option.map_eq_some_iff.mp h.found
  change w = c.captured.val at eq
  subst w
  rw [bodies,lookup_assignment,got,Option.bind_some]
  simp only [contextualValue?, h.scope, Option.getD_some, room, ↓reduceIte, h.domains, h.spine,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [← c.recover, ← reclose c.ds _ _ _ room]
  cases recoverValue? c.ds (c.captured.val.looseBVarRange - c.origin.length)
    c.origin.length (CollectionRun.supplied c.binders).raw c.captured.val <;> rfl

/-- The noncomputed case can use a smaller ambient width. It must
still cover the supplied arguments. Closed operands need no extra room. -/
def Room (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings) (c : Cell l f A Γ s) : Prop :=
  computedResult r b = false →
    extraScope Γ.length c.inputs ≤ support (depths (Inputs.schematic.sites r)) bs

theorem room_of_closed (h : ∀ a ∈ c.inputs, a.isWellScopedAt Γ.length) : Room r b bs c := by
  intro _
  have ok := (Analysis.extraScope_le Γ.length c.inputs 0).mpr h
  exact ok.trans (Nat.zero_le _)

theorem Origin.result (h : Origin c r b bs x) (decl : r.bindings = some b)
    (args : resultArgs r b bs x path Γ.length = some c.inputs) (room : Room r b bs c) :
    c.At bs (bodies r b bs A) (resultArgs r b bs) (resultRoutes r bs) x path := by
  refine ⟨h.found,h.context,args,?_⟩
  rw [resultRoutes,decl]
  cases mode : computedResult r b with
  | false =>
    simp only [resultArgs,mode,Bool.false_eq_true,ite_false,written] at args
    simp only [routeOf,mode,Bool.false_eq_true,ite_false,storedRoute,declared,
      ScopedPatterns.application, h.scope, Option.getD_some, h.domains, h.spine, args]
    exact c.ambient (room mode)
  | true =>
    simp only [resultArgs,mode,ite_true,Option.bind_eq_some_iff] at args
    obtain ⟨xs,read,done⟩ := args
    simp only [routeOf,mode,ite_true,produced,Frame.production,outputFrame,h.explicit,
      Bool.false_eq_true,ite_false, Address.binding?,h.scope,Option.getD_some,h.domains,h.spine,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,read,Frame.resolveUse]
    unfold outputFrame at done
    rw [done]
    exact (difference_none _ _).mpr rfl

def Declared (l : LanguageDef.Source) (f : FreeTypeContext) (A : List TypeExpr) (r : RewriteRule)
    (b : RuleBindingSpec) (bs : Bindings) : Test :=
  fun x path Γ s kind =>
    ∃ c : Cell l f A Γ s, Origin c r b bs x ∧
      resultArgs r b bs x path Γ.length = some c.inputs ∧ Room r b bs c ∧ c.Exposes kind

theorem covered (decl : r.bindings = some b)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext) (Declared l f A r b bs) [] [] r.right s) :
    Covers l (FreeTypeContext.ofList r.typeContext)
      (Applies l f A bs (bodies r b bs A) (resultArgs r b bs) (resultRoutes r bs)) [] [] r.right s := by
  refine ok.map ?_
  rintro name pos locals sort k ⟨c,h,args,room,shape⟩
  exact ⟨c,h.result decl args room,shape⟩

theorem declared_result (decl : r.bindings = some b)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext) (Declared l f A r b bs) [] [] r.right s) :
    ∃ v : OpenPattern l f A s,
      (contextual A.length (bodies r b bs A) (resultArgs r b bs)).evaluate [] 0 r.right = some v.val ∧
      ruleReduct? r bs .schematic = some v.val ∧
      emit (RequestInputs.result .schematic r) bs = some v.val :=
  result_object typed canon (covered decl ok)

theorem declared_static (decl : r.bindings = some b) (static : computedResult r b = false)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext) (Declared l f A r b bs) [] [] r.right s) :
    ∃ v : OpenPattern l f A s,
      ScopedRuleMatching.reduct? r b A.length (bodies r b bs A) = some v.val ∧
      ruleReduct? r bs .schematic = some v.val := by
  have prepared : Covers l (FreeTypeContext.ofList r.typeContext)
      (Applies l f A bs (bodies r b bs A) (resultArgs r b bs) (resultRoutes r bs)) [] [] r.right s :=
    covered decl ok
  simp only [resultArgs,static,Bool.false_eq_true,ite_false] at prepared
  exact written_result typed canon prepared

open Mettapedia.OSLF.Binding BindingSyntax

/-- Once matching and the conditions have produced the bindings, the
typed application data suffice to finish the derivation. No assumption
of a successful reduct, typing of the result, or alignment appears. -/
theorem declared_step {env : Engine.RelationEnv} {i : Fin l.rewrites.length}
    {subject : Pattern} {initial : Bindings} {proofs : List Witness}
    (member : l.rewrites.get i = r) (decl : r.bindings = some b)
    (matched : initial ∈ Inputs.schematic.matchLeft r subject)
    (conditions : PremisesValid env l (Inputs.schematic.start r) initial r.premises proofs bs)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext)
      (Declared l FreeTypeContext.empty A r b bs) [] [] r.right s) :
    ∃ v : Term (signatureOf l) A s,
      StepValid env l subject (.rule i.val initial proofs) (erase v) ∧
      (contextual A.length (bodies r b bs A) (resultArgs r b bs)).evaluate [] 0 r.right =
        some (erase v) ∧
      emit ((RequestInputs.translate .schematic env l).rules.get i).right bs = some (erase v) := by
  obtain ⟨v,a,b,c⟩ := compiled_term env i member typed canon (covered decl ok)
  have picked : l.rewrites[i.val]? = some r := by
    rw [List.getElem?_eq_getElem i.isLt, ← member]
    rfl
  exact ⟨v,.rule picked matched conditions b,a,c⟩

end Mettapedia.GSLT.Compilation.Correctness.TypedTemplate
