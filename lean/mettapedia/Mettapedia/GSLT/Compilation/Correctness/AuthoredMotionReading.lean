module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionNotation
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionOrdinary
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementSources
public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgments
public import Mettapedia.GSLT.LanguageDef.ModuleSource.OwnedDeclarations

/-!
# Reading computed inferences in the selected application

The common selection supplies the movement declarations. Fold the
lexical scopes of that application once, register the collection
profiles, and open the inference declarations at their own positions.
The ordinary inferences form a sublanguage of the resulting program.
A successful reading retains one list of constructor choices per
inference and the original declaration order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open JudgmentTelescopes (Rule inferences headers)
open ModuleGrammar (Files Reader)
open DependentJudgments
open Guards (known known_at selected selected_at)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {files : Files Atom}

structure Assembly (files : Files Atom) extends SharedJudgments.Selection files where
  state : Shared.State
  entered : resolved.components.foldlM Shared.enter {} = .ok state
  registry : Entry
  installed : Shared.install state.states (collectionProfiles state.sections) = .ok registry
  judgments : Signature
  declared : signature registry (headers state.sections) = some judgments

def assemble (files : Files Atom) : Decode (Assembly files) := do
  let s ← SharedJudgments.select files
  let ⟨state,entered⟩ ← known (s.resolved.components.foldlM Shared.enter {})
  let ⟨e,installed⟩ ← known (Shared.install state.states (collectionProfiles state.sections))
  let ⟨ds,declared⟩ ← selected (signature e (headers state.sections))
    "ill-scoped dependent judgment signature"
  return ⟨s,state,entered,e,installed,ds,declared⟩

theorem Assembly.found (a : Assembly files) : assemble files = .ok a := by
  simp only [assemble,a.toSelection.found,bind,Except.bind,known_at a.entered,
    known_at a.installed,selected_at a.declared]
  rfl

abbrev Assembly.rules (a : Assembly files) := inferences a.state.sections

/-- Take the operation slots that were available before this inference.
Later declarations may supply explicit names, but cannot become implicit
readings of a literal. Follow replacements by slot to the final name. -/
def Assembly.operations (a : Assembly files) (r : Rule) : List String :=
  let prior := (r.afterObjects.bind (a.state.states[·]?)).getD []
  (prior.zip a.state.current).filterMap fun (old,now) =>
    if old.available && old.kind == .operation then some now.label else none

def Assembly.localValue (a : Assembly files) (r : Rule) : Value :=
  let names := a.operations r
  let v := a.entry.value
  {v with entries := v.entries.filter fun i =>
    match i.body with
    | .term op => names.contains op.label
    | _ => false}

def Assembly.scope (a : Assembly files) (r : Rule) : List String :=
  let v := a.localValue r
  CollectionViews.labelsFor v (Owned.typedCarriers v)

theorem Assembly.available {a : Assembly files} {r : Rule} {label : String}
    (used : label ∈ a.scope r) : label ∈ a.operations r := by
  obtain ⟨i,mem,_,op,body,rfl⟩ := (CollectionViews.labelsFor_iff ..).mp used
  have h := (List.mem_filter.mp mem).2
  rw [body] at h
  exact List.contains_iff_mem.mp h

theorem Assembly.names (a : Assembly files) :
    a.rules.map Rule.name = (SharedJudgments.clauses a.resolved).map Rule.name :=
  Shared.retained a.entered

/-- Only movement observations inside the inference are opened here.
The operational equations and rules still belong to the selected host. -/
def scheme (e : Entry) (ds : Signature) (r : Rule) : Option (Motion.Scheme ds) := do
  let current ← e.atPosition r.afterObjects
  let p ← parameters current r.arguments
  let scope : Motion.Scope p.size := ⟨p.context,p.names,p.sorts⟩
  let ps ← Motion.premises current ds (Motion.synthesize e (Motion.allowance e))
    scope (r.premises.map JudgmentFormation.premise)
  let q ← Motion.result current ds (Motion.synthesize e (Motion.allowance e)) scope (.judgment r.conclusion)
  return ⟨p.size,p.context,ps,q⟩

theorem scheme_at (e : Entry) (ds : Signature) (r : Rule) (o : MovementTelescopes.Origin) :
    scheme e ds r = Motion.lower e ds (Motion.synthesize e (Motion.allowance e))
      ⟨o,.inference r,r.afterObjects.getD e.current.val⟩ := by
  simp only [scheme,Motion.lower,Entry.at_or_current,Motion.openClause,Motion.clause,Motion.LocalReplies.ordinary,
    bind,pure,Option.bind_some]

theorem ordinary_scheme {e : Entry} {ds : Signature} {r : Rule} {i : Inference ds}
    (ok : inference e ds r = some i) : scheme e ds r = some (Motion.ofInference i) := by
  simp only [inference,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨current,pos,p,scope,ps,read,j,found,rfl⟩ := ok
  let guess : Motion.Suggestions := Motion.synthesize e (Motion.allowance e)
  have body := Motion.together_agrees current guess r.premises
    (fun p _ => Motion.agreement current guess p) ⟨p.context,p.names,p.sorts⟩ read
  simp only [scheme,pos,scope,Motion.result,found,bind,pure,Option.bind_some]
  rw [body]
  rfl

structure Reading (files : Files Atom) extends Assembly files where
  views : List (Notation.ChoiceAt entry.literals)
  offered : views ∈ Notation.layouts entry.literals toAssembly.scope (inferences state.sections)
  schemes : List (Motion.Scheme judgments)
  issued : (views.map Prod.fst).mapM (scheme registry judgments) = some schemes

def openAt (a : Assembly files)
    (xs : {v // v ∈ Notation.layouts a.entry.literals a.scope a.rules}) : Option (Reading files) :=
  match h : (xs.1.map Prod.fst).mapM (scheme a.registry a.judgments) with
  | none => none
  | some rs => some ⟨a,xs.1,xs.2,rs,h⟩

def readings (a : Assembly files) :=
  (Notation.layouts a.entry.literals a.scope a.rules).attach.filterMap (openAt a)

def read (files : Files Atom) : Decode (List (Reading files)) := do
  return readings (← assemble files)

namespace Reading

variable (r : Reading files)

def selectedRules := r.views.map Prod.fst

def program : Program :=
  ⟨⟨r.layout.target,r.registry,r.judgments,
    r.selectedRules.filterMap (inference r.registry r.judgments)⟩,r.schemes,r.entry.literals⟩

theorem found : r ∈ readings r.toAssembly := by
  let x := Subtype.mk r.views r.offered
  refine List.mem_filterMap.mpr ⟨x,List.mem_attach _ x,?_⟩
  unfold openAt
  split
  · rename_i h; rw [r.issued] at h; contradiction
  · rename_i rs h; cases Option.some.inj (r.issued.symm.trans h); rfl

theorem read_at : ∃ rs, read files = .ok rs ∧ r ∈ rs := by
  exact ⟨_,by simp [read,r.toAssembly.found,bind,Except.bind,pure,Except.pure],r.found⟩

theorem supplied :
    List.Forall₂ (fun old v => v ∈ Notation.options r.entry.literals r.toAssembly.scope old)
      r.toAssembly.rules r.views :=
  Notation.positions _ _ r.offered

theorem opened :
    List.Forall₂ (fun src s => scheme r.registry r.judgments src = some s)
      r.selectedRules r.schemes :=
  List.mapM_eq_some_iff_forall₂.mp r.issued

theorem names : r.selectedRules.map Rule.name =
    (SharedJudgments.clauses r.resolved).map Rule.name := by
  rw [← r.toAssembly.names]
  have keep := r.supplied
  unfold selectedRules
  generalize r.toAssembly.rules = rules at keep ⊢
  generalize r.views = xs at keep ⊢
  induction keep with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons (Notation.keep _ _ h).1 ih

theorem occurrence (i : r.program.Index) :
    ∃ src v, r.toAssembly.rules[i.val]? = some src ∧ r.views[i.val]? = some v ∧
      v ∈ Notation.options r.entry.literals r.toAssembly.scope src ∧
      v.1.name = src.name ∧ v.1.afterObjects = src.afterObjects ∧
      scheme r.registry r.judgments v.1 = some (r.program.schemes.get i) := by
  obtain ⟨n,source⟩ := List.forall₂_iff_get.mp r.supplied
  obtain ⟨m,compiled⟩ := List.forall₂_iff_get.mp r.opened
  have inside : i.val < r.selectedRules.length := i.isLt.trans_eq m.symm
  have atView : i.val < r.views.length := by simpa [selectedRules] using inside
  have atSource := atView.trans_eq n.symm
  have view := source _ atSource atView
  have kept := Notation.keep _ _ view
  exact ⟨_,_,List.getElem?_eq_getElem atSource,List.getElem?_eq_getElem atView,view,
    kept.1,kept.2.2,by
      change scheme r.registry r.judgments _ = some (r.schemes.get ⟨i.val,i.isLt⟩)
      simpa [selectedRules] using compiled _ inside i.isLt⟩

theorem operation (i : r.program.Index) {v : Notation.ChoiceAt r.entry.literals}
    (atView : r.views[i.val]? = some v) {j : Fin r.entry.literals.terms.length}
    (used : some j ∈ v.2) :
    ∃ src, r.toAssembly.rules[i.val]? = some src ∧
      (r.entry.literals.terms.get j).label ∈ r.toAssembly.operations src := by
  obtain ⟨src,w,found,here,seen,_⟩ := r.occurrence i
  cases Option.some.inj (here.symm.trans atView)
  exact ⟨src,found,Assembly.available (Notation.in_scope _ _ seen used)⟩

theorem includes : r.program.Extends := by
  intro i mem
  obtain ⟨src,atRule,ok⟩ := List.mem_filterMap.mp mem
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp atRule
  obtain ⟨len,source⟩ := List.forall₂_iff_get.mp r.opened
  have compiled := source j.val j.isLt (j.isLt.trans_eq len)
  have same := Option.some.inj ((ordinary_scheme ok).symm.trans compiled)
  exact List.mem_iff_get.mpr ⟨⟨j.val,j.isLt.trans_eq len⟩,same.symm⟩

/-- A rigid mismatch in a displayed declaration excludes all receipts,
without relying on failure of a bounded elaboration attempt. -/
theorem refutation (bad : r.program.declarations.any (incompatible r.registry)) :
    ¬ r.program.Formed := by
  intro formed
  obtain ⟨q,mem,mismatch⟩ := List.any_eq_true.mp bad
  have valid := r.program.declared.mpr formed q mem
  cases q with
  | scope => contradiction
  | field Γ v t =>
    exact DependentFormation.mismatchAt_refutes mismatch Γ
      ((DependentFormation.answers_iff (P := DependentJudgments.program r.registry) _).mp valid)

end Reading

#print axioms Assembly.found
#print axioms scheme_at
#print axioms ordinary_scheme
#print axioms Reading.read_at
#print axioms Reading.names
#print axioms Reading.occurrence
#print axioms Reading.operation
#print axioms Reading.includes
#print axioms Reading.refutation

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
