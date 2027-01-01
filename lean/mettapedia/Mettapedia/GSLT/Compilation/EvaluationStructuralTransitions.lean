module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public import Mettapedia.GSLT.Compilation.DeterministicSegments
public import Mettapedia.GSLT.Compilation.EvaluationPhysicalBoundaries
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion

/-! # Checking recursive-value transitions against the entire emitted rule table

The constructor signature fixes the sort and position of each visited child.
A selector compares the published rule, its direction and its possible competitors
with the intended transition. Its conclusion quantifies over every successor
of a wire configuration.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (OperandView whole transfer transfer_reading_iff transfer_step_iff
  binderMoves binder_reading_iff binder_step_iff publishes)
open LanguageDef.WellSorted
open Control.StructuralValues (Value)

/-- The existing deterministic interval with no intermediate observation
selected. A caller supplies its terminal observation separately. -/
abbrev Forced {α : Type*} (R : α → α → Prop) (a : α) (count : Nat) (b : α) :=
  DeterministicSegments.Interval R (fun _ => false) count a b

namespace Forced
variable {α : Type*} {R : α → α → Prop}

theorem one {a b} (only : ∀ t, R a t ↔ t = b) : Forced R a 1 b := .advance rfl only (.nil b)

theorem one_iff {a b} (path : Forced R a 1 b) (t : α) : R a t ↔ t = b := by
  cases path with
  | advance _ only tail => cases tail; exact only t

theorem terminal_unique {a b c n} (path : Forced R a n b) (run : Relation.ReflTransGen R a c)
    (terminal : ∀ u, ¬ R c u) (last : ∀ u, ¬ R b u) : c = b := by
  induction path with
  | nil => rcases run.cases_head with eq | ⟨_,edge,_⟩; exact eq.symm; exact (last _ edge).elim
  | advance _ only _ ih =>
    rcases run.cases_head with rfl | ⟨u,edge,later⟩
    · exact (terminal _ ((only _).mpr rfl)).elim
    · obtain rfl := (only u).mp edge
      exact ih later last

end Forced

structure Port (g : GrammarRule) where
  index : Fin g.params.length
  sort : String

def readPort (g : GrammarRule) (i : Nat) : Option (Port g) := do
  if hi : i < g.params.length then
    match g.params[i] with
    | .simple _ (.base sort) => some ⟨⟨i,hi⟩,sort⟩
    | _ => none
  else none

theorem port_read {g : GrammarRule} {i : Nat} {p : Port g} (h : readPort g i = some p) :
    p.index.val = i ∧ ∃ x, g.params[p.index.val]? = some (.simple x (.base p.sort)) := by
  unfold readPort at h
  split at h
  next inside =>
    split at h
    next x sort selected =>
      cases h
      exact ⟨rfl,x,by simpa [List.getElem?_eq_getElem inside] using congrArg some selected⟩
    next => contradiction
  next => contradiction

abbrev View (n : Layout) (g : GrammarRule) := OperandView g.params.length n.forbidden

def child (n : Layout) (g : GrammarRule) (j : Nat) (port : Port g) (op : String → String) : View n g :=
  .focused (op port.sort) (n.frame g.label j) port.index

def focus (n : Layout) (g : GrammarRule) (j : Nat) : List (Port g) → View n g
  | [] => whole (n.reduce g.category) g n.forbidden
  | p :: _ => child n g j p n.eval

def resumes (n : Layout) (l : LanguageDef.Source) (g : GrammarRule) (j : Nat) : List (Port g) → Bool
  | [] => true
  | p :: rest =>
    transfer l
      (child n g j p n.ret) (focus n g (j+1) rest) && resumes n l g (j+1) rest

def entry (n : Layout) (l : LanguageDef.Source) (g : GrammarRule) (ports : List (Port g)) :=
  transfer l (whole (n.eval g.category) g n.forbidden) (focus n g 0 ports)

def exitRow (n : Layout) (l : LanguageDef.Source) (g : GrammarRule) :=
  transfer l (whole (n.reduce g.category) g n.forbidden)
    (whole (n.ret g.category) g n.forbidden)

def wholeMove (n : Layout) (l : LanguageDef.Source) (g : GrammarRule) (src dst : String) :=
  transfer l (whole src g n.forbidden) (whole dst g n.forbidden) ||
      (BindingExecution.unaryBinder g.params && binderMoves l src dst g.label)

def shallow (n : Layout) (l : LanguageDef.Source) (g : GrammarRule) :=
  wholeMove n l g (n.eval g.category) (n.ret g.category)

def checkRow (n : Layout) (l : LanguageDef.Source) (code : EvaluationStructuralValues.Code) (g : GrammarRule) :=
  match code.fields g.label with
  | none => true
  | some [] => shallow n l g
  | some (_ :: _) =>
    ((code.demand.order g.label).mapM (readPort g)).any fun ports =>
      entry n l g ports && resumes n l g 0 ports && exitRow n l g

def check (p : Program) (n : Layout) (l : LanguageDef.Source) (root : String) :=
  p.language.terms.all (checkRow n l p.code) && publishes n l root && RootExecution.finishedChecked n l root

private theorem rendered_reading {mode : Inputs} {n : Layout} {g : GrammarRule} {s t : View n g} {l : LanguageDef.Source}
    (h : transfer l s t = true) (env : Engine.RelationEnv) (as : Fin g.params.length → Pattern) (k : Pattern) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (s.render as k) 1 (t.render as k) :=
  Forced.one (transfer_reading_iff (mode := mode) h env as k)

/-- All alternatives in the read target, including overlaps from differently
named rules, are considered at the completed data configuration. -/
theorem exit_only_reading {mode : Inputs} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} (ok : exitRow n l g = true)
    (env : Engine.RelationEnv) (as : Fin g.params.length → Pattern) (k : Pattern) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b)
      (.apply (n.reduce g.category) [.apply g.label (List.ofFn as),k]) 1
      (.apply (n.ret g.category) [.apply g.label (List.ofFn as),k]) :=
  rendered_reading ok env as k

theorem exit_only {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} (ok : exitRow n l g = true)
    (env : Engine.RelationEnv) (as : Fin g.params.length → Pattern) (k : Pattern) :
    Forced (Step env l) (.apply (n.reduce g.category) [.apply g.label (List.ofFn as),k]) 1
      (.apply (n.ret g.category) [.apply g.label (List.ofFn as),k]) :=
  exit_only_reading (mode := .schematic) ok env as k

theorem whole_only_reading {mode : Inputs} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} {src dst : String}
    (ok : wholeMove n l g src dst = true) (env : Engine.RelationEnv) {guest : LanguageDef.Source} {free : FreeTypeContext}
    {bound args} (typed : ArgumentsHaveTypes guest free bound args g.params)
    (canonical : Pattern.hasCanonicalBinderMetadataList args = true) (k : Pattern) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply src [.apply g.label args,k]) 1
      (.apply dst [.apply g.label args,k]) := by
  rcases Bool.or_eq_true_iff.mp ok with generic | arrow
  · have arity := typed.length_eq
    let vals (i : Fin g.params.length) := args[i.val]'(arity.symm ▸ i.isLt)
    have original : List.ofFn vals = args := List.ext_getElem (by simp [arity]) (fun i a b => by simp [vals])
    simpa only [whole,OperandView.render,original] using rendered_reading (mode := mode) (g := g) generic env vals k
  · obtain ⟨unary,reads⟩ := Bool.and_eq_true_iff.mp arrow
    obtain ⟨binder,x,ty,params⟩ := BindingExecution.unary_spec unary
    rw [params] at typed
    cases typed with
    | cons represented _ _ tail =>
      cases tail
      obtain ⟨display, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff ..).mp represented
      simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_true] at canonical
      obtain rfl := (lambda_canonical_iff.mp canonical).1
      exact Forced.one (binder_reading_iff (mode := mode) reads env body k)

theorem whole_only {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} {src dst : String} (ok : wholeMove n l g src dst = true)
    (env : Engine.RelationEnv) {guest : LanguageDef.Source} {free : FreeTypeContext} {bound args}
    (typed : ArgumentsHaveTypes guest free bound args g.params)
    (canonical : Pattern.hasCanonicalBinderMetadataList args = true) (k : Pattern) :
    Forced (Step env l) (.apply src [.apply g.label args,k]) 1
      (.apply dst [.apply g.label args,k]) :=
  whole_only_reading (mode := .schematic) ok env typed canonical k

theorem shallow_only_reading {mode : Inputs} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule}
    (ok : shallow n l g = true) (env : Engine.RelationEnv) {guest : LanguageDef.Source} {free : FreeTypeContext} {bound args}
    (typed : ArgumentsHaveTypes guest free bound args g.params)
    (canonical : Pattern.hasCanonicalBinderMetadataList args = true) (k : Pattern) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply (n.eval g.category) [.apply g.label args,k]) 1
      (.apply (n.ret g.category) [.apply g.label args,k]) :=
  whole_only_reading (mode := mode) ok env typed canonical k

theorem shallow_only {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} (ok : shallow n l g = true)
    (env : Engine.RelationEnv) {guest : LanguageDef.Source} {free : FreeTypeContext} {bound args}
    (typed : ArgumentsHaveTypes guest free bound args g.params)
    (canonical : Pattern.hasCanonicalBinderMetadataList args = true) (k : Pattern) :
    Forced (Step env l) (.apply (n.eval g.category) [.apply g.label args,k]) 1
      (.apply (n.ret g.category) [.apply g.label args,k]) :=
  shallow_only_reading (mode := .schematic) ok env typed canonical k

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
