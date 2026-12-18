module

public import Mettapedia.GSLT.Compilation.Correctness.TemplateProjection
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs

/-!
# Results of higher-order rules commute with projection

The conclusion may move a captured term, use statically supplied
arguments, or compute an argument from preceding replies. In all three
cases the two readings agree on success and the resulting open term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project entry find)
open ScopedPatterns (Application application)
open ScopedPremiseCorrespondence
open CaptureBindingSpec (captureSpine spineOccurrences spineOccurrencesList)

def operator (op : Application) : Application :=
  {op with parameters := op.parameters.map (List.map eraseBinderMetadata)
           arguments := op.arguments.map (List.map eraseBinderMetadata)}

theorem closes (op : Application) (ambient : Nat) (v : Pattern) :
    (operator op).close ambient v.eraseBinderMetadata = (op.close ambient v).map contextual := by
  simp only [Application.close,operator,reach]
  split
  · simp only [Option.bind_eq_bind,Option.map_bind,recover,Option.bind_map,
      Function.comp_def,Option.pure_def,Option.map_some]
    rfl
  · rfl

theorem resolves (op : Application) (bs : Bindings) (ambient : Nat) :
    (operator op).resolve ambient (project bs) = (op.resolve ambient bs).map eraseBinderMetadata := by
  simp only [Application.resolve,show (operator op).name = op.name from rfl,find,
    Option.bind_eq_bind,Option.bind_map,Option.map_bind,Function.comp_def,entry,closes,Option.bind_assoc]
  simp only [operator,Option.bind_map,Function.comp_def,instantiate]

theorem writesApplications (r : RewriteRule) (b : RuleBindingSpec) (p : Pattern) (bs : Bindings) (k : Nat) :
    Writes (application r b p) (ScopedPatterns.useApplications k bs)
      (application (rule r) (spec b) p.eraseBinderMetadata) (ScopedPatterns.useApplications k (project bs)) := by
  apply writesResult
  intro x path d
  have law : application (rule r) (spec b) p.eraseBinderMetadata x path d =
      operator (application r b p x path d) := by
    simp only [application,capture,binding,arguments,operator]
    rfl
  rw [law]
  exact resolves ..

theorem support (p : Pattern) (bs : Bindings) :
    ScopedPatterns.support (ScopedPatterns.depths p.eraseBinderMetadata) (project bs) =
      ScopedPatterns.support (ScopedPatterns.depths p) bs := by
  rw [ScopedPatterns.support_exact,ScopedPatterns.support_exact]
  induction bs with
  | nil => rfl
  | cons x tail ih =>
    unfold DeclaredInstantiation.support project at *
    rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih]
    simp only [entry,reach,capture]

mutual
theorem spines (c : String → Nat) (s : RulePatternSite) : ∀ path d (t : Pattern),
    spineOccurrences c s path d t.eraseBinderMetadata = spineOccurrences c s path d t
  | _,_,.fvar _ | _,_,.bvar _ => rfl
  | p,d,.lambda _ t => spines c s (p ++ [0]) (d+1) t
  | p,d,.multiLambda n _ t => spines c s (p ++ [0]) (d+n) t
  | p,d,.apply _ ts => spineList c s p d 0 ts
  | p,d,.subst t u => by simp only [eraseBinderMetadata,spineOccurrences,spines c s _ _ t,spines c s _ _ u]
  | p,d,.collection _ ts _ => by
    rw [eraseBinderMetadata,spineOccurrences,spineOccurrences,spineList,
      Pattern.eraseBinderMetadataList_eq_map,List.length_map]

theorem spineList (c : String → Nat) (s : RulePatternSite) : ∀ path d i ts,
    spineOccurrencesList c s path d i (Pattern.eraseBinderMetadataList ts) = spineOccurrencesList c s path d i ts
  | _,_,_,[] => rfl
  | p,d,i,t::ts => by
    rw [Pattern.eraseBinderMetadataList,spineOccurrencesList,spineOccurrencesList,spines,spineList]
end

theorem spine_test (xs : Option (List Pattern)) (n d : Nat) :
    (xs.map (List.map eraseBinderMetadata) == some (captureSpine n d)) =
      (xs == some (captureSpine n d)) := by
  have test (ys : List Pattern) (ns : List Nat) :
      ys.map eraseBinderMetadata = ns.map Pattern.bvar ↔ ys = ns.map Pattern.bvar := by
    induction ns generalizing ys with
    | nil => simp
    | cons i ns ih =>
      cases ys with
      | nil => simp
      | cons p ps => cases p <;> simp [eraseBinderMetadata,ih]
  cases xs with
  | none => rfl
  | some xs =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq]
    simpa only [List.map_map,Function.comp_def,captureSpine] using
      test xs ((List.range n).map fun i => d - n + i)

theorem captured (r : RewriteRule) : captureSites (rule r) = (captureSites r).eraseBinderMetadata :=
  allSites .literal r.left r.premises

theorem reads (r : RewriteRule) :
    readsByCapture (rule r) = readsByCapture r := by
  have right : (rule r).right = r.right.eraseBinderMetadata := rfl
  have decl : (rule r).bindings = r.bindings.map spec := rfl
  have atCapture : captureOf (rule r) = captureOf r := by
    funext x
    simp only [captureOf,captured,capture]
  simp only [readsByCapture,decl,right,captured,atCapture]
  cases r.bindings <;> simp only [Option.map_none,Option.map_some,keepsCaptures,spines,
    arguments,binding,spine_test,capture]

theorem computed (r : RewriteRule) (b : RuleBindingSpec) :
    computedResult (rule r) (spec b) = computedResult r b := by
  have right : (rule r).right = r.right.eraseBinderMetadata := rfl
  have impl : implicitCapture (rule r) (spec b) = implicitCapture r b := funext (BinderProjection.implicit r b)
  simp only [computedResult,reads,right,names,impl]
  simp only [spec,useAt,List.any_map,Function.comp_def,names]

theorem output (r : RewriteRule) (b : RuleBindingSpec) :
    outputFrame (rule r) (spec b) = frame (outputFrame r b) := by
  simp only [outputFrame,sites,frame,address,Option.map_some]

theorem reduct (r : RewriteRule) (bs : Bindings) :
    ruleReduct? (rule r) (project bs) .schematic =
      (ruleReduct? r bs .schematic).map eraseBinderMetadata := by
  have decl : (rule r).bindings = r.bindings.map spec := rfl
  have right : (rule r).right = r.right.eraseBinderMetadata := rfl
  rw [← RequestInputs.emit_result,← RequestInputs.emit_result]
  simp only [RequestInputs.result,decl,right,sites]
  cases r.bindings with
  | none => exact (writesMoved _ bs).form [] 0 _
  | some b =>
    simp only [Option.map_some,computed,output]
    split
    · exact (writesConclusion _ bs).form [] 0 _
    · simp only [ScopedPatterns.emit,support]
      exact (writesApplications r b _ bs _).form [] 0 _

#print axioms reduct

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
