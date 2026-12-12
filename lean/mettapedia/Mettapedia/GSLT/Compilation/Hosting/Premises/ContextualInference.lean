module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FiringClosure
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualJudgments

/-!
# Inferences over contextual judgments

An inference reads its ordered premises and produces one conclusion. Each
judgment head has its own arity, and every argument keeps its declared binding
context. A firing matches all its premises and its conclusion under one
assignment of the rule's contextual metavariables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises

open Mettapedia.OSLF.Binding (Signature Ctx)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open Interface.Frames (Frame)
open RuleSyntax (Program Firing State)
open RuleSyntax.Contextual (declarations canonicalOpening weakenNames copair)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled)
open CallReturn.FiringClosure (Choice consequence)

universe uOcc uSite

variable {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}

/-- An inference reads its ordered premises and produces one conclusion
using a common frame of contextual metavariables. -/
structure ContextualInference (arity : Head → List (Ctx S × S.Srt)) where
  frame : Frame S
  premises : List (Judgment arity frame)
  conclusion : Judgment arity frame

namespace ContextualInference

abbrev compile (source : ContextualInference arity) :
    RuleSyntax.Rule (Judgment arity) :=
  ⟨source.frame, ⟨[], source.premises, [], [], [source.conclusion]⟩, []⟩

private theorem action_on_entry {F N B : Frame S} (g : Assignment F.arity B.arity)
    (h : Assignment N.arity B.arity) (label : Judgment arity F) :
    (label.instantiate (weakenNames S F N)).instantiate (copair S g h) = label.instantiate g := by
  have projects : Assignment.compose (copair S g h) (weakenNames S F N) = g := by
    funext name
    exact instantiate_generator (copair S g h) (.inl name)
  exact ((judgmentFrames arity).act_comp (copair S g h) (weakenNames S F N) label).symm.trans
    (congrArg (fun σ => label.instantiate σ) projects)

private theorem action_on_rule {F N B : Frame S} (g : Assignment F.arity B.arity)
    (h : Assignment N.arity B.arity) (label : Judgment arity N) :
    (label.instantiate (canonicalOpening S F N)).instantiate (copair S g h) = label.instantiate h := by
  have projects : Assignment.compose (copair S g h) (canonicalOpening S F N) = h := by
    funext name
    exact instantiate_generator (copair S g h) (.inr name)
  exact ((judgmentFrames arity).act_comp (copair S g h) (canonicalOpening S F N) label).symm.trans
    (congrArg (fun σ => label.instantiate σ) projects)

variable {O : Type uOcc} [DecidableEq O] {Request Value : Type uSite}
  {P : Program.{1, 0, uSite} (Judgment arity)} {source : ContextualInference arity}

abbrev firing (source : ContextualInference arity) (atSite : P.Occurrences source.compile)
    {F : Frame S} (read : List O) (made : O) :
    Firing O (declarations S) P F :=
  ⟨source.compile, atSite, source.frame, canonicalOpening S F source.frame, ⟨[], read, [made]⟩, []⟩

variable {B : Frame S} {world : Request → State (Judgment arity) O} {question : Request}

def choice (atSite : P.Occurrences source.compile) (read : List O) (made : O)
    (store : Assignment (world question).frame.arity B.arity)
    (instance_ : Assignment source.frame.arity B.arity)
    (premises : List (Request × Value)) (result : Value) :
    Choice (E := declarations S) (P := P) (Value := Value) world (b := B) question :=
  ⟨source.firing atSite read made, copair S store instance_, made, result, premises⟩

/-- In the call closure, a selected inference is exactly a
joint instance of its written conclusion and its ordered premises.
The store is interpreted by the same assignment at every premise port. -/
theorem choice_iff (atSite : P.Occurrences source.compile) (read : List O) (made : O)
    (store : Assignment (world question).frame.arity B.arity)
    (instance_ : Assignment source.frame.arity B.arity)
    (premises : List (Request × Value)) (result : Value)
    (label : Request → Value → Judgment arity B) :
    (choice atSite read made store instance_ premises result).realizes (judgmentFrames arity) label ↔
      Enabled (fun _ : O => ()) (world question).present ((⟨[], read, [made]⟩ : Selection O).commit (T := Unit)) ∧
      (judgmentFrames arity).Models store (world question).knowledge ∧
      List.Forall₂ (fun wanted place => wanted.instantiate instance_ =
        ((world question).label place).instantiate store) source.compile.body.read read ∧
      source.conclusion.instantiate instance_ = label question result ∧
      List.Forall₂ (fun cite place => ((world question).label place).instantiate store = label cite.1 cite.2)
        premises read := by
  let state := world question
  let f := source.firing (F := state.frame) atSite read made
  let X := judgmentFrames arity
  let σ := copair S store instance_
  let weak := weakenNames S state.frame source.frame
  let openRule := canonicalOpening S state.frame source.frame
  let known := X.applyStore weak state.knowledge
  let selected := (source.compile.body.read.map (Judgment.instantiate openRule)).zipWith
    (fun t o => (t, (state.label o).instantiate weak)) read
  let posed := (source.compile.body.read.zip read).map (fun p =>
    (p.1.instantiate openRule, (state.label p.2).instantiate weak))
  have sameReads : selected = posed := by
    exact List.zipWith_map_left.trans (List.map_zip_eq_zipWith (l := source.compile.body.read)
      (l' := read) (f := fun p => (p.1.instantiate openRule, (state.label p.2).instantiate weak))).symm
  have info : f.information X state = List.append known posed := by
    change List.append (List.append (List.append known []) selected) [] = _
    exact (List.append_nil _).trans ((congrArg (List.append · selected) (List.append_nil known)).trans
      (congrArg (List.append known) sameReads))
  have model : X.Models σ (f.information X state) ↔
      X.Models store state.knowledge ∧
      ∀ p ∈ source.compile.body.read.zip read,
        p.1.instantiate instance_ = (state.label p.2).instantiate store := by
    refine (Iff.of_eq (congrArg (X.Models σ) info)).trans ((Frames.models_append (X := X) σ known posed).trans ?_)
    refine and_congr ((Frames.models_applyStore (X := X) weak σ state.knowledge).trans
      (Frames.models_congr (X := X)
        (fun t => (X.act_comp σ weak t).trans (action_on_entry store instance_ t)) state.knowledge)) ?_
    simp only [posed, Frames.Models, List.forall_mem_map]
    apply forall_congr'
    rintro ⟨term, place⟩
    apply imp_congr_right
    intro _
    change (term.instantiate openRule).instantiate σ = ((state.label place).instantiate weak).instantiate σ ↔ _
    exact Iff.of_eq (congrArg₂ Eq (action_on_rule store instance_ term)
      (action_on_entry store instance_ (state.label place)))
  have shape (aligned : source.compile.body.read.length = read.length) : f.Shapes X state := by
    refine ⟨?_, by simp [f], by simp [f],
      rfl, aligned, rfl, rfl⟩
    intro C g h
    exact ⟨copair S g h, fun t _ => action_on_entry g h t, fun t _ => action_on_rule g h t⟩
  have output (formed : f.Shapes X state) :
      ((f.result X state).label made).instantiate σ = source.conclusion.instantiate instance_ := by
    have original := Firing.result_label_made (f := f) (X := X) (s := state) formed
      (o := made) (t := source.conclusion.instantiate openRule) (by
        exact List.mem_singleton_self _)
    exact (congrArg (Judgment.instantiate σ) original).trans
      (action_on_rule store instance_ source.conclusion)
  have citations (premise : Request × Value) (place : O) :
      (f.row X state place).instantiate σ = label premise.1 premise.2 ↔
        (state.label place).instantiate store = label premise.1 premise.2 := by
    change ((state.label place).instantiate weak).instantiate σ = _ ↔ _
    rw [action_on_entry]
  constructor
  · rintro ⟨admitted, modeled, _, produced, observed⟩
    have seen := model.mp modeled
    have formed : f.Shapes X state := admitted.1
    have aligned : source.compile.body.read.length = read.length := formed.2.2.2.2.1
    exact ⟨admitted.2.1, seen.1, List.forall₂_iff_zip.mpr ⟨aligned, fun mem => seen.2 _ mem⟩,
      (output formed).symm.trans produced, observed.imp fun pair place => (citations pair place).mp⟩
  · rintro ⟨enabled, base, matched, yields, cited⟩
    have formed := shape matched.length_eq
    have solves := model.mpr ⟨base, fun (a, b) member => List.forall₂_zip matched member⟩
    refine ⟨⟨formed, enabled, ⟨B, σ, solves⟩, ?_⟩, solves, List.mem_singleton_self made,
      (output formed).trans yields, cited.imp fun pair place => (citations pair place).mpr⟩
    intro C assignment solved
    change f.Holds X state assignment
    simp [Firing.Holds, Firing.opened, Firing.collectOpened, f, ContextualInference.firing, ContextualInference.compile,
      RuleInstance.map]

/-- Each observed answer has the head and object context of a conclusion the
program can make. Contextual assignment preserves both. -/
theorem firing_closure_head_context {B : Frame S}
    {P : Program.{1, 0, uSite} (Judgment arity)}
    {world : Request → State (Judgment arity) O} {label : Request → Value → Judgment arity B}
    {q : Request} {v : Value}
    (held : (consequence (E := declarations S) (P := P) (judgmentFrames arity) world label).lfp q v) :
    ∃ site, ∃ term ∈ (P.rule site).body.produce, term.head = (label q v).head ∧ term.context = (label q v).context := by
  let next := consequence (E := declarations S) (P := P) (judgmentFrames arity) world label
  have nextHeld : next next.lfp q v := next.map_lfp.symm ▸ held
  obtain ⟨choice, realized, _, rfl⟩ := nextHeld
  obtain ⟨term, member, observed⟩ := Choice.observes_produced _ _ realized
  refine ⟨choice.firing.site, ?_⟩
  rw [choice.firing.rule_site]
  refine ⟨term, member, ?_⟩
  change ((term.instantiate choice.firing.opening).instantiate choice.assignment) = _ at observed
  exact ⟨congrArg Judgment.head observed, congrArg Judgment.context observed⟩

#print axioms choice_iff
#print axioms firing_closure_head_context

end ContextualInference

end Mettapedia.GSLT.Compilation.Hosting.Premises
