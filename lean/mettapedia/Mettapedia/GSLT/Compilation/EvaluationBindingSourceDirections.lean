module

public import Mettapedia.GSLT.Compilation.DerivedEvaluator
public import Mettapedia.GSLT.Compilation.Uniform.Totality
public import Mettapedia.GSLT.Compilation.EvaluationSelectedReading

/-! # Source admission for directional binding rules

At a produced occurrence the binding arguments permute all the captured
indices and the use arguments are indices of the local context. Such a use
may drop the original order or repeat an index. Ordinary capture rules can
coexist in the same equation-free table.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.Compilation.Uniform
open Uniform.DeclaredRewriteRules Uniform.DeclaredTriples
open LanguageDef.DeclaredSchemaTypingCheck (boundSpine?_map_bvar)
open LanguageDef.SortedRewriting (restNames)
open Uniform.OrderedMatching (names)
open Uniform.MatchesAndInstances (bagRests vectorRests)
open Uniform.StepPremises (captureCompatible captureReadable captureReadable_of_captureCompatible kindedRests)
open ReferenceStep (readsByCapture captureSitesOf)
open Match (captureDepth)
open Substitution (noExplicitSubst)

/-- Dependency arguments at a use on the source rule's right-hand side. -/
def UseSpines (r : RewriteRule) (d : RuleBindingSpec) (use : RenamedOccurrence) : Prop :=
  let depth := (captureDepth use.name 0 (captureSitesOf r.left [])).getD 0
  ∃ binding actual : List Nat,
    DeclaredInstantiation.bindingArguments? r d depth use.name = some (binding.map Pattern.bvar) ∧
    RuleBinding.arguments? r d use.name .right use.path = some (actual.map Pattern.bvar) ∧
    binding.Perm (List.range depth) ∧ actual.length = binding.length ∧ ∀ i ∈ actual, i < use.depth

/-- Syntactic conditions on the source patterns and their occurrence declarations. -/
inductive DirectionalRow (r : RewriteRule) : Prop where
  | capture (reading : captureCompatible r = true) (quiet : r.premises = [])
      (canonical : r.right.hasCanonicalBinderMetadata = true) (closedRests : kindedRests r.right = [])
      (apart : ∀ p ∈ bagRests r.left, p.1 ∉ vectorRests r.left)
  | declaredUse (d : RuleBindingSpec) (declared : r.bindings = some d)
      (direct : DirectLeftMatching.admits r = true) (different : readsByCapture r = false)
      (quiet : r.premises = []) (leftRests : restNames r.left = []) (rightRests : restNames r.right = [])
      (leftSubst : noExplicitSubst r.left = true) (rightSubst : noExplicitSubst r.right = true)
      (canonical : r.right.hasCanonicalBinderMetadata = true)
      (sameNames : ∀ x, x ∈ names r.left ↔ x ∈ names r.right)
      (spines : ∀ use ∈ (producedOccurrences r).2.1, UseSpines r d use)

private theorem mapM_total {α β : Type} (f : α → Option β) (xs : List α)
    (each : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,found⟩ := each x List.mem_cons_self
    obtain ⟨ys,later⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    exact ⟨y::ys,by simp [List.mapM_cons,found,later]⟩

private theorem renames {r : RewriteRule} {d : RuleBindingSpec}
    (spines : ∀ use ∈ (producedOccurrences r).2.1, UseSpines r d use) :
    (renamedOccurrences? r d).isSome = true := by
  obtain ⟨rows,obtained⟩ := mapM_total (fun use =>
    (occurrenceRenaming? r d (captureSitesOf r.left []) use).map (use, ·)) (producedOccurrences r).2.1 (by
      intro use inside
      obtain ⟨binding,actual,atBind,atUse,perm,len,within⟩ := spines use inside
      simp only [occurrenceRenaming?,atBind,atUse,boundSpine?_map_bvar,Option.bind_some,bind,perm,len,true_and]
      rw [ite_eq_left within]
      exact ⟨_,rfl⟩)
  unfold renamedOccurrences?
  rw [obtained]
  rfl

/-- A finite test on a source row. It inspects occurrence arguments before any
matching, reconstruction or Transform clauses are generated. -/
def directionalRowCheck (r : RewriteRule) : Bool :=
  if captureCompatible r then
    r.premises.isEmpty && r.right.hasCanonicalBinderMetadata && (kindedRests r.right).isEmpty &&
      (bagRests r.left).all (fun p => !(vectorRests r.left).contains p.1)
  else
    r.bindings.any (fun d => DirectLeftMatching.admits r && !readsByCapture r && declaredReads r d)

theorem directionalRowCheck_iff (r : RewriteRule) : directionalRowCheck r = true ↔ DirectionalRow r := by
  constructor
  · intro yes
    unfold directionalRowCheck at yes
    split at yes
    · simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true,Bool.not_eq_true'] at yes
      exact .capture ‹_› yes.1.1.1 yes.1.1.2 yes.1.2 (fun p mem hit => by
        have := yes.2 p mem
        rw [List.contains_iff_mem.mpr hit] at this
        contradiction)
    · cases d : r.bindings with
      | none => simp [d] at yes
      | some spec =>
        simp only [d,Option.any_some,Bool.and_eq_true,Bool.not_eq_true'] at yes
        obtain ⟨quiet,lr,rr,ls,rs,can,l,r',out,computed⟩ := declaredReads_parts yes.2
        refine .declaredUse spec d yes.1.1 yes.1.2 quiet lr rr ls rs can (fun x => ⟨l x,r' x⟩) ?_
        intro use member
        obtain ⟨order,atUse⟩ := renamedOccurrences?_spec computed
        rw [←order] at member
        obtain ⟨⟨u,ρ⟩,inside,rfl⟩ := List.mem_map.mp member
        have h := atUse (u,ρ) inside
        change occurrenceRenaming? r spec (captureSitesOf r.left []) u = some ρ at h
        unfold occurrenceRenaming? at h
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨binding,hb,bis,bs,actual,ha,uis,us,ok⟩ := h
        split at ok
        · exact ⟨bis,uis,LanguageDef.DeclaredSchemaTypingCheck.boundSpine?_eq_some bs ▸ hb,
            LanguageDef.DeclaredSchemaTypingCheck.boundSpine?_eq_some us ▸ ha,‹_ ∧ _ ∧ _›⟩
        · contradiction
  · intro good
    cases good with
    | capture reading quiet can rests apart =>
      simp [directionalRowCheck,reading,quiet,can,rests,List.all_eq_true]
      exact fun a b h => apart (a,b) h
    | declaredUse spec d direct different quiet lr rr ls rs can same spines =>
      simp [directionalRowCheck,captureCompatible,direct,different,d,declaredReads,quiet,lr,rr,ls,rs,can,
        List.all_eq_true,same,renames spines]

theorem DirectionalRow.lowers {r : RewriteRule} (source : DirectionalRow r) :
    ∃ c, lower? r = some c := by
  cases source with
  | capture reading quiet canonical closedRests apart =>
    have bagNil : bagRests r.right = [] := (List.append_eq_nil_iff.mp closedRests).2
    obtain ⟨c,lowered⟩ := Totality.tripleClause_some (relation := DemandRules.stepRelation)
      (right := r.right) (premises := []) apart (by simp) (by simp [bagNil])
    refine ⟨c,?_⟩
    simp [lower?,captureReadable_of_captureCompatible reading,reading,quiet,closedRests,DemandRules.ruleClause,
      DemandRules.tripleChecked,canonical,DemandRules.flows?,lowered,Except.toOption]
  | declaredUse d declared direct different quiet lrest rrest left right canonical same spines =>
    have read : declaredReads r d = true := by
      simp [declaredReads,quiet,lrest,rrest,left,right,canonical,List.all_eq_true,renames spines,same]
    obtain ⟨c,lowered⟩ := Totality.declaredTriple_some (relation := DemandRules.stepRelation) read
    exact ⟨c,by simp [lower?,captureReadable,captureCompatible,direct,different,declared,read,lowered]⟩


/-- A fixed directional compiler may be queried at the public reading
when its result occurrences have static arguments. For capture
declarations every right-hand splice must have its matching source. -/
def staticUses (l : LanguageDef.Source) : Bool :=
  l.rewrites.all fun r => r.bindings.all (Administration.Selected.static r)

theorem static_iff {l : LanguageDef.Source}
    (rows : ∀ r ∈ l.rewrites, r.premises = [] ∧ DirectLeftMatching.admits r)
    (uses : staticUses l)
    (env : Engine.RelationEnv) {s t : Pattern} (canon : s.hasCanonicalBinderMetadata) :
    ReferenceStep.Fixed.Step env l s t ↔ ReferenceStep.Step env l s t := by
  have reading : ReferenceStep.LocalReading env l s := by
    refine Administration.Selected.local_reading (canonical := true) (fun _ => canon) ?_
    intro r m _ _ _
    have allowed := List.all_eq_true.mp uses r m
    obtain ⟨empty,direct⟩ := rows r m
    simp [Administration.Selected.accepts,Administration.Selected.eligible,empty,direct,allowed]
  exact exists_congr fun _ => reading.iff

theorem DirectionalRow.same {l : LanguageDef.Source}
    (rows : ∀ r ∈ l.rewrites, DirectionalRow r) (uses : staticUses l)
    (env : Engine.RelationEnv) {s t : Pattern} (canon : s.hasCanonicalBinderMetadata) :
    ReferenceStep.Fixed.Step env l s t ↔ ReferenceStep.Step env l s t := by
  refine static_iff ?_ uses env canon
  intro r m
  cases rows r m with
  | capture raw empty => exact ⟨empty,(Bool.and_eq_true_iff.mp raw).1⟩
  | declaredUse _ _ ok _ empty => exact ⟨empty,ok⟩

/-- The selected forward compiler emits a program at every declared base
sort. At static uses, its public move query finds precisely the schematic
successors of any well-sorted input at that sort. -/
theorem directional_coverage (e : ModuleProgram.Entry) (sort : String)
    (valid : e.language.eraseBinderMetadata.validate = [])
    (free : e.language.eraseBinderMetadata.isEquationFree = true)
    (present : sort ∈ e.language.eraseBinderMetadata.typeNames)
    (rows : ∀ r ∈ e.language.eraseBinderMetadata.rewrites, DirectionalRow r)
    (genuine : ∃ r ∈ e.language.eraseBinderMetadata.rewrites, r.bindings.isSome = true ∧ readsByCapture r = false) :
    ∃ out, compileAt? e (.base sort) = some out ∧
      (staticUses e.language.eraseBinderMetadata → ∀ (env : Engine.RelationEnv) (bound : List TypeExpr) (ctx : LanguageDef.WellSorted.FreeTypeContext)
        (s t : Pattern), LanguageDef.WellSorted.OpenPatternWellSorted e.language.eraseBinderMetadata ctx bound (.base sort) s →
        ((∃ fuel, out.askMove env bound s t fuel = .yes) ↔ ReferenceStep.Step env e.language.eraseBinderMetadata s t)) := by
  obtain ⟨clauses,all⟩ := mapM_total lower? _ (fun r mem => (rows r mem).lowers)
  obtain ⟨r,member,decl,forward⟩ := genuine
  have someForward : e.language.eraseBinderMetadata.rewrites.any (fun q => q.bindings.isSome && !readsByCapture q) = true :=
    List.any_eq_true.mpr ⟨r,member,by simp [decl,forward]⟩
  have ok : ∃ out, compileAt? e (.base sort) = some out := by
    simp [compileAt?,valid,present,someForward,compile?,free,all]
  obtain ⟨out,compiled⟩ := ok
  exact ⟨out,compiled,fun uses env bound _ _ _ typed =>
    (eventual_move_iff compiled env bound typed).trans (DirectionalRow.same rows uses env typed.2.1)⟩

/-- The public installer accepts the same source fragment for every name supply. -/
theorem installs_directional (e : ModuleProgram.Entry) (sort : String) (supply : List String)
    (valid : e.language.eraseBinderMetadata.validate = [])
    (free : e.language.eraseBinderMetadata.isEquationFree = true) (present : sort ∈ e.language.eraseBinderMetadata.typeNames)
    (rows : ∀ r ∈ e.language.eraseBinderMetadata.rewrites, DirectionalRow r)
    (genuine : ∃ r ∈ e.language.eraseBinderMetadata.rewrites, r.bindings.isSome = true ∧ readsByCapture r = false) :
    ∃ installed, DerivedEvaluator.install e (.base sort) supply = .ok installed := by
  obtain ⟨out,forward,_⟩ := directional_coverage e sort valid free present rows genuine
  unfold DerivedEvaluator.install
  split
  · exact ⟨_,rfl⟩
  · split
    · exact ⟨_,rfl⟩
    · rename_i h; rw [forward] at h; contradiction

#print axioms directional_coverage
#print axioms installs_directional
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
