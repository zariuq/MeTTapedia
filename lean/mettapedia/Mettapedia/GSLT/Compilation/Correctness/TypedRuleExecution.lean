module

public import Mettapedia.GSLT.Compilation.Correctness.RuleInterpretation
public import Mettapedia.GSLT.Compilation.Correctness.RuleResultMovement
public import Mettapedia.GSLT.LanguageDef.BindingSignature

/-!
# Sorted requests and results of a conditional rule

A request runs in the context in which the caller opens it. A result
uses the final bindings, including bindings first made in premises.
Use the arguments as written for static applications. For computed
applications the operand table records the evaluated arguments.

No alignment of the two binder depths or of the two argument orders
is assumed. The local requirements are stated on typed occurrences.
They are independent of success of either execution.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedTemplate

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep OccurrenceDependencies
open Mettapedia.GSLT.LanguageDef WellSorted TypedSlots
open ScopedPatterns ScopedPremiseCorrespondence ResultDependencies

variable {l : LanguageDef.Source} {f δ : FreeTypeContext} {A Γ : List TypeExpr}
    {s : TypeExpr} {p : Pattern} {bs : Bindings}
    {values : ScopedRuleMatching.Assignment} {fields : Operands}
    {r : RewriteRule} {b : RuleBindingSpec} {frame : Frame}

def resultReader (r : RewriteRule) (bs : Bindings) : Reader :=
  let sites := Inputs.schematic.sites r
  match r.bindings with
  | none => moving sites bs
  | some spec =>
    if computedResult r spec then
      ⟨ReadSlot,useValues (readFinal bs),produceAt (outputFrame r spec)⟩
    else
      ⟨Application,useApplications (support (depths sites) bs) bs,application r spec sites⟩

def resultRoutes (r : RewriteRule) (bs : Bindings) : Routes :=
  match r.bindings with
  | none => movement (Inputs.schematic.sites r)
  | some spec => routeOf r spec bs

theorem follows_result (r : RewriteRule) (bs : Bindings) :
    Follows (resultReader r bs) bs (resultRoutes r bs) := by
  cases decl : r.bindings with
  | none =>
    simp only [resultReader,resultRoutes,decl]
    exact follows_move _ _
  | some spec =>
    cases h : computedResult r spec <;>
      simp only [resultReader,resultRoutes,routeOf,decl,h,Bool.false_eq_true,ite_false,ite_true]
    · exact strict (readsStored r spec bs)
    · exact strict (readsComputed r spec bs)

theorem resultReader_exact (r : RewriteRule) (bs : Bindings) :
    (resultReader r bs).evaluate [] 0 r.right = emit (RequestInputs.result .schematic r) bs := by
  cases decl : r.bindings with
  | none => simp only [resultReader,RequestInputs.result,decl]; rfl
  | some spec =>
    cases h : computedResult r spec <;>
      simp only [resultReader,RequestInputs.result,decl,h,Bool.false_eq_true,ite_false,ite_true] <;> rfl

def requestReader (frame : Frame) (bs : Bindings) : Reader :=
  match frame.address with
  | none => moving frame.sites bs
  | some _ => sending frame 0 bs

def requestRoutes (frame : Frame) (bs : Bindings) : Routes :=
  match frame.address with
  | none => movement frame.sites
  | some _ => frame.sending bs 0

theorem follows_request (frame : Frame) (bs : Bindings) :
    Follows (requestReader frame bs) bs (requestRoutes frame bs) := by
  unfold requestReader requestRoutes
  cases frame.address
  · exact follows_move _ _
  · exact follows_send _ _ _

theorem requestReader_exact (frame : Frame) (bs : Bindings) (d : ℕ) (p : Pattern) :
    (requestReader frame bs).evaluate [] d p = Inputs.schematic.send frame bs d p := by
  obtain ⟨sites,addr,depth⟩ := frame
  cases addr with
  | none => exact build_moved sites bs [] d p
  | some a => exact build_at ⟨sites,some a,depth⟩ 0 bs [] d p

/-- All input ports, including successive fields of the same relation. -/
theorem field (port : ℕ) (path : List ℕ)
    (typed : RestAwareTyping.HasType l δ Γ p s) (canon : p.hasCanonicalBinderMetadata)
    (ok : Covers l δ (Applies l f A bs values fields (frame.sending bs port)) path Γ p s) :
    ∃ v : OpenPattern l f (Γ ++ A) s,
      (contextual A.length values fields).evaluate path Γ.length p = some v.val ∧
        frame.instantiate port bs path Γ.length p = some v.val := by
  obtain ⟨v,direct,compiled⟩ := agree (follows_send frame port bs) typed canon ok
  exact ⟨v,direct,(build_at frame port bs path Γ.length p).symm.trans compiled⟩

theorem request_object
    (typed : RestAwareTyping.HasType l δ Γ p s) (canon : p.hasCanonicalBinderMetadata)
    (ok : Covers l δ (Applies l f A bs values fields (requestRoutes frame bs)) [] Γ p s) :
    ∃ v : OpenPattern l f (Γ ++ A) s,
      (contextual A.length values fields).evaluate [] Γ.length p = some v.val ∧
      Inputs.schematic.send frame bs Γ.length p = some v.val ∧
      (request .schematic frame Γ.length p).offer bs = some v.val := by
  obtain ⟨v,direct,compiled⟩ := agree (follows_request frame bs) typed canon ok
  rw [requestReader_exact] at compiled
  rw [request_exact]
  exact ⟨v,direct,compiled,compiled⟩

theorem result_object
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext)
      (Applies l f A bs values fields (resultRoutes r bs)) [] [] r.right s) :
    ∃ v : OpenPattern l f A s,
      (contextual A.length values fields).evaluate [] 0 r.right = some v.val ∧
      ruleReduct? r bs .schematic = some v.val ∧
      emit (RequestInputs.result .schematic r) bs = some v.val := by
  obtain ⟨v,direct,compiled⟩ := agree (follows_result r bs) typed canon ok
  rw [List.length_nil, resultReader_exact] at compiled
  exact ⟨v,direct,(RequestInputs.emit_result .schematic r bs).symm.trans compiled,compiled⟩

/-- The scoped matcher can be compared on the written operands at any
address, including one inside a quantified premise. -/
theorem written_field (port : ℕ) (path : List ℕ) (site : RulePatternSite)
    (typed : RestAwareTyping.HasType l δ Γ p s) (canon : p.hasCanonicalBinderMetadata)
    (ok : Covers l δ (Applies l f A bs values (written r b site) (frame.sending bs port)) path Γ p s) :
    ∃ v : OpenPattern l f (Γ ++ A) s,
      ScopedRuleMatching.instantiateAt? r b A.length site path Γ.length values p = some v.val ∧
        frame.instantiate port bs path Γ.length p = some v.val := by
  obtain ⟨v,direct,compiled⟩ := field port path typed canon ok
  rw [contextual_written] at direct
  exact ⟨v,direct,compiled⟩

open Mettapedia.OSLF.Binding BindingSyntax

/-- The compiled entry of the actual language and the scoped assignment
produce the very same erasure. No unique typing of labels is required. -/
theorem compiled_term (env : Engine.RelationEnv) (i : Fin l.rewrites.length)
    (member : l.rewrites.get i = r)
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext)
      (Applies l FreeTypeContext.empty A bs values fields (resultRoutes r bs)) [] [] r.right s) :
    ∃ v : Term (signatureOf l) A s,
      (contextual A.length values fields).evaluate [] 0 r.right = some (erase v) ∧
      ruleReduct? r bs .schematic = some (erase v) ∧
      emit ((RequestInputs.translate .schematic env l).rules.get i).right bs = some (erase v) := by
  obtain ⟨v,a,b,c⟩ := result_object typed canon ok
  obtain ⟨t,read⟩ := typedObject_exists v.property.1 v.property.2.1 v.property.2.2.1
  rw [RequestInputs.rule_at, member]
  refine ⟨t,?_⟩
  rw [read]
  exact ⟨a,b,c⟩

theorem written_result
    (typed : RestAwareTyping.HasType l (FreeTypeContext.ofList r.typeContext) [] r.right s)
    (canon : r.right.hasCanonicalBinderMetadata)
    (ok : Covers l (FreeTypeContext.ofList r.typeContext)
      (Applies l f A bs values (written r b .right) (resultRoutes r bs)) [] [] r.right s) :
    ∃ v : OpenPattern l f A s,
      ScopedRuleMatching.reduct? r b A.length values = some v.val ∧
      ruleReduct? r bs .schematic = some v.val := by
  obtain ⟨v,direct,result,_⟩ := result_object typed canon ok
  rw [contextual_written] at direct
  exact ⟨v,direct,result⟩

end Mettapedia.GSLT.Compilation.Correctness.TypedTemplate
