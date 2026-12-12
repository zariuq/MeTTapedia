module

public import Mettapedia.Languages.Megalodon.ComparisonDirectedSteps
import all Mettapedia.Languages.Megalodon.ComparisonRecordedMeaning

@[expose] public section

/-! # The directed proof recovered from a positive comparison

Evaluation moves forward at the exposed head. Comparison may join two
such evaluations, compare the fields of matching values, or expand a
neutral at the lambda against which it was inspected. These constructors
retain the direction and the binder needed by the source proof.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.DirectedTrace
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.Payload (raw)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.SetExecution (rounds)
open EvaluationLocalWords.FiniteRounds (begin_)
open ProgramText (Rule consequence)
open ConversionEvidence (MegRule)
open RecordedMeaning (Algebra stack machineValue endValue)
open RecordedMeaning.Wire
open Recording.Schema

private def syntaxAlgebra : Algebra Atom where
  denote := id
  applyTerm := app
  applyType := typeApp
  abstractTerm := lam
  abstractType := typeLam
  imply := imp
  forallTerm := all
  forallType := typeAll
  onApp _ _ := rfl
  onTypeApp _ _ := rfl
  onLam _ _ := rfl
  onTypeLam _ := rfl
  onImp _ _ := rfl
  onAll _ _ := rfl
  onTypeAll _ := rfl

private abbrev plug := stack syntaxAlgebra
private abbrev machineTerm := machineValue syntaxAlgebra
private abbrev finalTerm := endValue syntaxAlgebra

private theorem plug_app (k x t) : plug (appFrame x k) t = plug k (app t x) := RecordedMeaning.stack_app ..
private theorem plug_type (k x t) : plug (typeAppFrame x k) t = plug k (typeApp t x) := RecordedMeaning.stack_type ..
private theorem plug_halt (t) : plug halt t = t := RecordedMeaning.stack_halt ..

private theorem keepStack {P : Atom → Atom → Prop}
    (term : ∀ {a b} x, P a b → P (app a x) (app b x))
    (type_ : ∀ {a b} t, P a b → P (typeApp a t) (typeApp b t)) (k a : Atom) :
    ∀ b, P a b → P (plug k a) (plug k b) := by
  refine RecordedMeaning.stack.induct syntaxAlgebra (fun k a => ∀ b, P a b → P (plug k a) (plug k b)) ?_ ?_ ?_ k a
  · intro x k a ih b path
    change P (plug (appFrame x k) a) (plug (appFrame x k) b)
    rw [plug_app,plug_app]; exact ih _ (term x path)
  · intro x k a ih b path
    change P (plug (typeAppFrame x k) a) (plug (typeAppFrame x k) b)
    rw [plug_type,plug_type]; exact ih _ (type_ x path)
  · intro k a other noType b path
    have stop (t : Atom) : plug k t = t := by
      rw [plug,stack.eq_def]
      split <;> first | rfl | exact False.elim (other _ _ rfl) | exact False.elim (noType _ _ rfl)
    rwa [stop,stop]

private theorem Eval.inStack {R a b} (path : Eval R a b) (k) : Eval R (plug k a) (plug k b) :=
  keepStack (fun x p => Eval.function x p) (fun x p => Eval.typeFunction x p) k a b path

private def Fields (R : Evidence) : Atom → Prop
  | .symbol "nil" => True
  | arg (record "pair" [_,x,y]) tail => Agreement R x y ∧ Fields R tail
  | _ => False
termination_by t => sizeOf t
decreasing_by simp_wf

private theorem fields_nil (R) : Fields R (.symbol "nil") := by rw [Fields.eq_def]; trivial
private theorem fields_cons (R s x y rest) : Fields R (form "cell" [form "pair" [s,x,y],rest]) ↔ Agreement R x y ∧ Fields R rest := by rw [Fields.eq_def]; rfl

private def Frames (R : Evidence) (k l : Atom) := ∀ x y, Agreement R x y → Agreement R (plug k x) (plug l y)

private theorem frames_app {R x y k l} (related : Agreement R x y) (rest : Frames R k l) : Frames R (appFrame x k) (appFrame y l) := by
  intro a b h; rw [plug_app,plug_app]; exact rest _ _ (.app h related)
private theorem frames_type {R t k l} (rest : Frames R k l) : Frames R (typeAppFrame t k) (typeAppFrame t l) := by
  intro a b h; rw [plug_type,plug_type]; exact rest _ _ (.typeApp t h)
private theorem frames_same {R} (k) : Frames R k k :=
  fun a b => keepStack (fun x p => Agreement.app p (.same x)) (fun x p => Agreement.typeApp x p) k a b

private def Claim (R : Evidence) (left right : Atom) : String → List Atom → Prop
  | "at", [x,c] => Eval R (machineTerm x) (machineTerm c)
  | "ended", [x,e] => Eval R (machineTerm x) (finalTerm e)
  | "wait", [_,a,b,x,y] => Agreement R (machineTerm x) (machineTerm y) → Agreement R a b
  | "wait-left", [_,a,b,x,e] => Agreement R (machineTerm x) (finalTerm e) → Agreement R a b
  | "wait-right", [_,a,b,e,x] => Agreement R (finalTerm e) (machineTerm x) → Agreement R a b
  | "meet", [_,a,b,v,w] => Agreement R (finalTerm v) (finalTerm w) → Agreement R a b
  | "pairs", [_,a,b,ps] => Fields R ps → Agreement R a b
  | "spine", [_,a,b,h,k,l,m,n] => (Frames R m n → Agreement R a b) ∧
      (Agreement R (plug k h) (plug l h) → Agreement R a b)
  | "along", [_,a,b,h,k,l,ps,m,n] => (Fields R ps → Frames R m n → Agreement R a b) ∧
      (Agreement R (plug k h) (plug l h) → Agreement R a b)
  | "differ", [_,a,b,h,k,l] => Agreement R (plug k h) (plug l h) → Agreement R a b
  | "whole", [h,k,t,rest] => plug k h = plug rest t
  | "compared", [_,a,b,r] => r = yes → Agreement R a b
  | "question", [_,a,b] => left = a ∧ right = b
  | "verdict", [r] => r = yes → Agreement R left right
  | _, _ => True

private def Meaning (R : Evidence) (left right : Atom) : Atom → Prop
  | record name fields => Claim R left right name fields
  | _ => True
private theorem meaning_form (R left right name fields) : Meaning R left right (form name fields) ↔ Claim R left right name fields := Iff.rfl

private def Emits (R : Evidence) (σ : String → Atom) : Option Primitive → Prop
  | none => True
  | some (k,x,y) => R k (substitute σ x) (substitute σ y)
private def Correct (R left right) (p : Rule × Option Primitive) := ∀ σ : String → Atom,
    (∀ x ∈ p.1.reads, Meaning R left right (substitute σ x)) → Emits R σ p.2 → ∀ x ∈ p.1.makes, Meaning R left right (substitute σ x)

private theorem mv_eval (x k) : machineTerm (eval x k) = plug k x := rfl
private theorem mv_reduce (x k) : machineTerm (reduce x k) = plug k x := rfl
private theorem mv_returned (x k) : machineTerm (returned x k) = plug k x := rfl
private theorem mv_done (x) : machineTerm (finished x) = x := rfl
private theorem end_done (x) : finalTerm (form "done" [x]) = x := rfl
private theorem end_stuck (x k) : finalTerm (form "stuck" [x,k]) = plug k x := rfl

local macro "reduce_clauses" : tactic => `(tactic|
  (split_comparison_schemas
   all_goals dsimp only [Emits]
   all_goals simplify_comparison_ports
   all_goals simp only [meaning_form,Claim,mv_eval,mv_reduce,mv_returned,mv_done,end_done,end_stuck,
     plug_app,plug_type,plug_halt,fields_nil,fields_cons,nil,yes,no,EvaluationLocalWords.Frames.substitute_symbol]))

private theorem after_beta {R s k x y} (at_ : Eval R s (plug k x)) (emit : R .beta x y) : Eval R s (plug k y) :=
  at_.trans ((Eval.beta emit).inStack k)
private theorem after_typeBeta {R s k x y} (at_ : Eval R s (plug k x)) (emit : R .tbeta x y) : Eval R s (plug k y) :=
  at_.trans ((Eval.typeBeta emit).inStack k)
private theorem after_unfold_left {R k x y z} (emit : R .unfold x y) (comp : Agreement R (plug k y) z) : Agreement R (plug k x) z :=
  .meet ((Eval.unfold emit).inStack k) (.same _) comp
private theorem after_unfold_right {R k x y z} (emit : R .unfold x y) (comp : Agreement R z (plug k y)) : Agreement R z (plug k x) :=
  .meet (.same _) ((Eval.unfold emit).inStack k) comp
private theorem again_unfold {R k l x y} (emit : R .unfold x y) (comp : Agreement R (plug k y) (plug l y)) :
    Agreement R (plug k x) (plug l x) := .meet ((Eval.unfold emit).inStack k) ((Eval.unfold emit).inStack l) comp

set_option maxHeartbeats 2400000 in
private theorem step_group (R left right) : ∀ p ∈ steps, Correct R left right p := by
  reduce_clauses
  all_goals grind only [after_beta,after_typeBeta]

set_option maxHeartbeats 2400000 in
private theorem part_group (R left right) : ∀ p ∈ silent parts, Correct R left right p := by
  reduce_clauses
  all_goals grind only [Agreement.lam,Agreement.typeLam,Agreement.imp,Agreement.all,Agreement.typeAll,frames_app,frames_type]

set_option maxHeartbeats 2400000 in
private theorem unfolding_group (R left right) : ∀ p ∈ unfoldings, Correct R left right p := by
  reduce_clauses
  all_goals grind only [Eval.same,after_unfold_left,after_unfold_right,again_unfold]

set_option maxHeartbeats 2400000 in
private theorem expansion_group (R left right) : ∀ p ∈ expansions, Correct R left right p := by
  reduce_clauses
  all_goals grind only [Agreement.etaLeft,Agreement.etaRight,Agreement.typeEtaLeft,Agreement.typeEtaRight]

private theorem before_left {R x y z} (e : Eval R x y) (c : Agreement R y z) : Agreement R x z := .meet e (.same _) c
private theorem before_right {R x y z} (e : Eval R y z) (c : Agreement R x z) : Agreement R x y := .meet (.same _) e c

set_option maxHeartbeats 2400000 in
private theorem common_group (R left right) : ∀ p ∈ silent common, Correct R left right p := by
  reduce_clauses
  all_goals grind only [Agreement.same,Agreement.meet,before_left,before_right,Eval.same,Frames,frames_same]

private theorem preserves {R left right r} (member : r ∈ comparison) : Correct R left right (annotatedRule r) := by
  have found := List.mem_map_of_mem (f := annotatedRule) member
  rw [registry] at found
  simp only [List.mem_append] at found
  rcases found with (((h | h) | h) | h) | h
  · exact step_group R left right _ h
  · exact part_group R left right _ h
  · exact unfolding_group R left right _ h
  · exact expansion_group R left right _ h
  · exact common_group R left right _ h

/-- A ground record in the observed store supplies exactly this primitive
law and these two physical endpoints. -/
def Printed (rows : Set Atom) : Evidence := fun k x y => ∃ rec_ ∈ rows, primitive rec_ = some (k,x,y)

private theorem irrelevant {R left right x h} (tagged : ProgramText.Recording.head x = some h) (other : h ∉ heads) : Meaning R left right x := by
  unfold Meaning; split <;> try trivial
  rename_i name fields
  change some name = some h at tagged
  obtain rfl := Option.some.inj tagged
  unfold Claim; split <;> trivial

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

theorem from_round (ds : List (Nat × Pattern × Pattern)) (absent : List Pattern) (a b : Pattern) (n : Nat)
    (yes_ : verdict yes ∈ rounds (consequence (rules := text.rules)) (seed ds absent a b) n) :
    Agreement (Printed (rounds (consequence (rules := Recording.rules)) (seed ds absent a b) n)) (raw a) (raw b) := by
  let R := Printed (rounds (consequence (rules := Recording.rules)) (seed ds absent a b) n)
  let P := Meaning R (raw a) (raw b)
  have initial (q) (inside : q ∈ seed ds absent a b) : P q := by
    simp only [seed,text_facts,List.mem_toFinset,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with (((rfl | rfl | rfl) | ⟨d,_,rfl⟩) | ⟨x,_,rfl⟩) | rfl | rfl <;> first | exact ⟨rfl,rfl⟩ | trivial
  suffices h : P (verdict yes) from h rfl
  apply ProgramText.Recording.induction_with_records (code := text.rules) (note := Recording.note) n P initial _ _ yes_
  intro r rule σ reads _ logged q output
  rcases (text_rules r).mp rule with base | ⟨c,helper,inside⟩
  · apply preserves base σ reads _ q output
    change Emits R σ ((Recording.note r).bind primitive)
    cases h : Recording.note r with
    | none => trivial
    | some rec_ =>
      cases hs : primitive rec_ with
      | none => simp [hs,Emits]
      | some ab =>
        obtain ⟨k,u,v⟩ := ab
        simp only [Option.bind_some,hs,Emits]
        exact ⟨_,logged rec_ h,primitive_substitute hs σ⟩
  · obtain ⟨h,tagged,other⟩ := RecordedMeaning.helper_output helper inside σ output
    exact irrelevant tagged other

open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)

/-- Readback at the work limit that actually delivered the answer. -/
theorem from_delivery {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) :
    Agreement (Printed {x | x ∈ rows}) (raw (w.write s a)) (raw (w.write s b)) := by
  have hit := Query.answer_mem finished positive
  obtain ⟨n,_,_,_,rfl⟩ := EvaluationLocalWords.FiniteRounds.Observer.outcome_iff.mp finished
  obtain ⟨same,ground⟩ := Recording.loaded qualified
  have stage := ProgramText.Execution.stage_exact Recording.covered ground n
  rw [same] at stage
  have observed := (Set.ext_iff.mp stage (verdict yes)).mp hit
  have ordinary := (Recording.ordinary_iff _ _ _ (show ProgramText.Recording.head (verdict yes) ≠ some Recording.tag by decide)).mp observed
  change Agreement (Printed {x | x ∈ (ProgramText.Execution.stage Recording.rules (begin_ q.initial) n).rows}) _ _
  rw [stage]; exact from_round _ _ _ _ n ordinary

end Mettapedia.Languages.Megalodon.ComparisonText.DirectedTrace
