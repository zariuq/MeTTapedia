module

public import Mettapedia.Languages.Megalodon.ComparisonRecordingWork

@[expose] public section

/-! # What the primitive equations of a finite comparison imply

An interpretation may assign arbitrary meanings to terms. It must respect
constructors in their term arguments. Type annotations and the type argument
of an application stay fixed. A positive comparison equates the two inputs in
every such interpretation that satisfies the equations actually recorded.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.RecordedMeaning
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Publication (form)
open EvaluationLocalWords.PortRules (str cells)
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.SetExecution (round rounds)
open ProgramText (Rule consequence)
open ProgramText (ask reply)
open ProgramText.Scope (three zero succ)

universe u

structure Algebra (V : Type u) where
  denote : Atom → V
  applyTerm : V → V → V
  applyType : V → Atom → V
  abstractTerm : Atom → V → V
  abstractType : V → V
  imply : V → V → V
  forallTerm : Atom → V → V
  forallType : V → V
  onApp (f a) : denote (app f a) = applyTerm (denote f) (denote a)
  onTypeApp (f a) : denote (typeApp f a) = applyType (denote f) a
  onLam (a b) : denote (lam a b) = abstractTerm a (denote b)
  onTypeLam (b) : denote (typeLam b) = abstractType (denote b)
  onImp (a b) : denote (imp a b) = imply (denote a) (denote b)
  onAll (a b) : denote (all a b) = forallTerm a (denote b)
  onTypeAll (b) : denote (typeAll b) = forallType (denote b)

namespace Wire
@[match_pattern] abbrev record (key : String) (fields : List Atom) : Atom := .expression (.symbol key :: fields)
@[match_pattern] abbrev arg (x xs : Atom) := record "cell" [x,xs]
@[match_pattern] abbrev unary (key : String) (a : Atom) :=
  record "ap" [.grounded (.string key),arg a (.symbol "nil")]
@[match_pattern] abbrev binary (key : String) (a b : Atom) :=
  record "ap" [.grounded (.string key),arg a (arg b (.symbol "nil"))]

end Wire
open Wire

variable {V : Type u} (A : Algebra V)

/-- Read a machine stack as a context acting on the meaning of its hole. -/
def stack : Atom → V → V
  | binary "CekFrame_App_0" x k, v => stack k (A.applyTerm v (A.denote x))
  | binary "CekFrame_TypeApp_0" t k, v => stack k (A.applyType v t)
  | _, v => v
termination_by k _ => sizeOf k
decreasing_by all_goals simp_wf; omega

def machineValue : Atom → V
  | binary "CekEval_Tm" t k | binary "CekReduce_Tm" t k | binary "CekApply_Tm" t k => stack A k (A.denote t)
  | unary "CekDone_Tm" t => A.denote t
  | other => A.denote other

def endValue : Atom → V
  | record "done" [t] => A.denote t
  | record "stuck" [h,k] => stack A k (A.denote h)
  | other => A.denote other

private def equalPairs : Atom → Prop
  | .symbol "nil" => True
  | arg (record "pair" [_,x,y]) tail => A.denote x = A.denote y ∧ equalPairs tail
  | _ => False
termination_by t => sizeOf t
decreasing_by simp_wf

private def equalFrames (k l : Atom) := ∀ v, stack A k v = stack A l v

/-- Continuations express the obligation remaining after a comparison rule
has inspected the two terms. A spine retains its original fallback when a
pair of frame arguments fails to match. -/
private def Claim (left right : Atom) : String → List Atom → Prop
  | "at", [x,c] => machineValue A x = machineValue A c
  | "ended", [x,e] => machineValue A x = endValue A e
  | "wait", [_,a,b,x,y] => machineValue A x = machineValue A y → A.denote a = A.denote b
  | "wait-left", [_,a,b,x,e] => machineValue A x = endValue A e → A.denote a = A.denote b
  | "wait-right", [_,a,b,e,x] => endValue A e = machineValue A x → A.denote a = A.denote b
  | "meet", [_,a,b,v,w] => endValue A v = endValue A w → A.denote a = A.denote b
  | "pairs", [_,a,b,ps] => equalPairs A ps → A.denote a = A.denote b
  | "spine", [_,a,b,h,k,l,m,n] => (equalFrames A m n → A.denote a = A.denote b) ∧
      (stack A k (A.denote h) = stack A l (A.denote h) → A.denote a = A.denote b)
  | "along", [_,a,b,h,k,l,ps,m,n] => (equalPairs A ps → equalFrames A m n → A.denote a = A.denote b) ∧
      (stack A k (A.denote h) = stack A l (A.denote h) → A.denote a = A.denote b)
  | "differ", [_,a,b,h,k,l] => stack A k (A.denote h) = stack A l (A.denote h) → A.denote a = A.denote b
  | "whole", [h,k,t,rest] => stack A k (A.denote h) = stack A rest (A.denote t)
  | "compared", [_,a,b,r] => r = yes → A.denote a = A.denote b
  | "question", [_,a,b] => A.denote left = A.denote a ∧ A.denote right = A.denote b
  | "verdict", [r] => r = yes → A.denote left = A.denote right
  | _, _ => True

private def Meaning (left right : Atom) : Atom → Prop
  | .expression (.symbol name :: fields) => Claim A left right name fields
  | _ => True

private theorem meaning_form (a b : Atom) (name : String) (fields : List Atom) :
    Meaning A a b (form name fields) ↔ Claim A a b name fields := Iff.rfl

/-- The two physical terms published on a contraction. -/
def sides : Atom → Option (Atom × Atom)
  | record "comparison-fire" [_,a,b,_,_] => some (a,b)
  | _ => none

open Recording.Schema (Primitive primitive annotatedRule silent steps unfoldings expansions registry)

theorem primitive_sides {q k a b} (ok : primitive q = some (k,a,b)) : sides q = some (a,b) := by
  obtain ⟨⟨code,src,dst,ports⟩,fields,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  unfold Recording.recordFields at fields
  split at fields <;> try contradiction
  cases fields; rfl

private def Respects (σ : String → Atom) : Option Primitive → Prop
  | none => True
  | some (_,a,b) => A.denote (substitute σ a) = A.denote (substitute σ b)

private def Correct (left right : Atom) (p : Rule × Option Primitive) : Prop :=
  ∀ σ : String → Atom,
    (∀ x ∈ p.1.reads, Meaning A left right (substitute σ x)) →
    Respects A σ p.2 →
    ∀ x ∈ p.1.makes, Meaning A left right (substitute σ x)

theorem stack_app (x k v) : stack A (appFrame x k) v = stack A k (A.applyTerm v (A.denote x)) := by rw [stack.eq_def]; rfl
theorem stack_type (x k v) : stack A (typeAppFrame x k) v = stack A k (A.applyType v x) := by rw [stack.eq_def]; rfl
theorem stack_halt (v) : stack A halt v = v := by rw [stack.eq_def]; rfl
private theorem pairs_nil : equalPairs A (.symbol "nil") := by rw [equalPairs.eq_def]; trivial
private theorem pairs_cons (s x y rest) : equalPairs A (form "cell" [form "pair" [s,x,y],rest]) ↔ A.denote x = A.denote y ∧ equalPairs A rest := by rw [equalPairs.eq_def]; rfl

theorem mvEval (x k : Atom) : machineValue A (eval x k) = stack A k (A.denote x) := rfl
theorem mvReduce (x k : Atom) : machineValue A (reduce x k) = stack A k (A.denote x) := rfl
theorem mvReturn (x k : Atom) : machineValue A (returned x k) = stack A k (A.denote x) := rfl
theorem mvDone (x : Atom) : machineValue A (finished x) = A.denote x := rfl
theorem evDone (x : Atom) : endValue A (form "done" [x]) = A.denote x := rfl
theorem evStuck (x k : Atom) : endValue A (form "stuck" [x,k]) = stack A k (A.denote x) := rfl

-- Normalize substitutions at wire constructors without expanding the semantics of unknown rows.
private theorem sub_con (σ) (c : String) (xs : List Atom) : substitute σ (con c xs) = con c (xs.map (substitute σ)) := by
  have list (args : List Atom) : substitute σ (cells args) = cells (args.map (substitute σ)) := by
    induction args with
    | nil => simp [cells]
    | cons h t ih => simpa [cells,EvaluationLocalWords.Frames.substitute_form] using congrArg (fun r => form "cell" [substitute σ h,r]) ih
  simp [con,ap,list,substitute_str]
private theorem sub_app (σ : String → Atom) (a b : Atom) : substitute σ (app a b) = app (substitute σ a) (substitute σ b) := by simp [app,sub_con]
private theorem sub_typeApp (σ : String → Atom) (a b : Atom) : substitute σ (typeApp a b) = typeApp (substitute σ a) (substitute σ b) := by simp [typeApp,sub_con]
private theorem sub_lam (σ : String → Atom) (a b : Atom) : substitute σ (lam a b) = lam (substitute σ a) (substitute σ b) := by simp [lam,sub_con]
private theorem sub_typeLam (σ : String → Atom) (a : Atom) : substitute σ (typeLam a) = typeLam (substitute σ a) := by simp [typeLam,sub_con]
private theorem sub_imp (σ : String → Atom) (a b : Atom) : substitute σ (imp a b) = imp (substitute σ a) (substitute σ b) := by simp [imp,sub_con]
private theorem sub_all (σ : String → Atom) (a b : Atom) : substitute σ (all a b) = all (substitute σ a) (substitute σ b) := by simp [all,sub_con]
private theorem sub_typeAll (σ : String → Atom) (a : Atom) : substitute σ (typeAll a) = typeAll (substitute σ a) := by simp [typeAll,sub_con]
private theorem sub_halt (σ : String → Atom) : substitute σ (halt) = halt := by simp [halt,sub_con]
private theorem sub_appFrame (σ : String → Atom) (a b : Atom) : substitute σ (appFrame a b) = appFrame (substitute σ a) (substitute σ b) := by simp [appFrame,sub_con]
private theorem sub_typeAppFrame (σ : String → Atom) (a b : Atom) : substitute σ (typeAppFrame a b) = typeAppFrame (substitute σ a) (substitute σ b) := by simp [typeAppFrame,sub_con]
private theorem sub_eval (σ : String → Atom) (a b : Atom) : substitute σ (eval a b) = eval (substitute σ a) (substitute σ b) := by simp [eval,sub_con]
private theorem sub_returned (σ : String → Atom) (a b : Atom) : substitute σ (returned a b) = returned (substitute σ a) (substitute σ b) := by simp [returned,sub_con]
private theorem sub_reduce (σ : String → Atom) (a b : Atom) : substitute σ (reduce a b) = reduce (substitute σ a) (substitute σ b) := by simp [reduce,sub_con]
private theorem sub_finished (σ : String → Atom) (a : Atom) : substitute σ (finished a) = finished (substitute σ a) := by simp [finished,sub_con]

private theorem appFrames {x y k l} (arg : A.denote x = A.denote y) (rest : equalFrames A k l) :
    equalFrames A (appFrame x k) (appFrame y l) := by
  intro v; rw [stack_app,stack_app,arg,rest]
private theorem typeFrames {t k l} (rest : equalFrames A k l) : equalFrames A (typeAppFrame t k) (typeAppFrame t l) := by
  intro v; rw [stack_type,stack_type,rest]

macro "simplify_comparison_ports" : tactic => `(tactic| simp only [
  state, ended, done, stuck, entry, body, none_, holds, plain, ComparisonText.compare, compared,
  wait, waitLeft, waitRight, meet, pair, pairs, spine, along, differ, ComparisonText.whole,
  question, verdict, cell, bv, fv, tm, ask, reply, three, zero, succ,
  EvaluationLocalWords.Frames.substitute_form, EvaluationLocalWords.Frames.substitute_var,
  EvaluationLocalWords.Frames.substitute_symbol, substitute_str, sub_app, sub_typeApp, sub_lam,
  sub_typeLam, sub_imp, sub_all, sub_typeAll, sub_halt, sub_appFrame, sub_typeAppFrame, sub_eval,
  sub_returned, sub_reduce, sub_finished, List.forall_mem_cons, List.not_mem_nil,
  IsEmpty.forall_iff, List.map_cons, List.map_nil, and_true])

local macro "simplify_wires" : tactic => `(tactic| simp only [
  state, ended, done, stuck, entry, body, none_, holds, plain, ComparisonText.compare, compared,
  wait, waitLeft, waitRight, meet, pair, pairs, spine, along, differ, ComparisonText.whole,
  question, verdict, cell, bv, fv, tm, ask, reply, three, zero, succ,
  EvaluationLocalWords.Frames.substitute_form, EvaluationLocalWords.Frames.substitute_var,
  EvaluationLocalWords.Frames.substitute_symbol, substitute_str, sub_app, sub_typeApp, sub_lam,
  sub_typeLam, sub_imp, sub_all, sub_typeAll, sub_halt, sub_appFrame, sub_typeAppFrame, sub_eval,
  sub_returned, sub_reduce, sub_finished, List.forall_mem_cons, List.not_mem_nil,
  IsEmpty.forall_iff, List.map_cons, List.map_nil, and_true, Respects, meaning_form, Claim, mvEval,
  mvReduce, mvReturn, mvDone, evDone, evStuck, stack_app, stack_type, stack_halt, Algebra.onApp,
  Algebra.onTypeApp, Algebra.onLam, Algebra.onTypeLam, Algebra.onImp, Algebra.onAll,
  Algebra.onTypeAll, pairs_cons, pairs_nil, nil, yes, no])


macro "split_comparison_schemas" : tactic => `(tactic|
  (simp only [steps,unfoldings,expansions,silent,machine,parts,questions,etas,common,
    List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,List.cons_append,List.nil_append,
    List.replicate_succ,List.replicate_zero,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,and_true]
   repeat' apply And.intro
   all_goals intro σ))

local macro "rule_cases" : tactic => `(tactic| (split_comparison_schemas; all_goals simplify_wires))

set_option maxHeartbeats 2400000 in
private theorem steps_sound (left right) : ∀ p ∈ steps, Correct A left right p := by
  rule_cases
  all_goals grind

set_option maxHeartbeats 2400000 in
private theorem parts_sound (left right) : ∀ p ∈ silent parts, Correct A left right p := by
  rule_cases
  all_goals grind [appFrames,typeFrames]

set_option maxHeartbeats 2400000 in
private theorem unfolding_sound (left right) : ∀ p ∈ unfoldings, Correct A left right p := by
  rule_cases
  all_goals grind

set_option maxHeartbeats 2400000 in
private theorem expansion_sound (left right) : ∀ p ∈ expansions, Correct A left right p := by
  rule_cases
  all_goals grind

set_option maxHeartbeats 2400000 in
private theorem common_sound (left right) : ∀ p ∈ silent common, Correct A left right p := by
  rule_cases
  all_goals grind [equalFrames]

private theorem rule_sound {r : Rule} (member : r ∈ comparison) (left right) : Correct A left right (annotatedRule r) := by
  have found := List.mem_map_of_mem (f := annotatedRule) member
  rw [registry] at found
  simp only [List.mem_append] at found
  rcases found with (((h | h) | h) | h) | h
  · exact steps_sound A left right _ h
  · exact parts_sound A left right _ h
  · exact unfolding_sound A left right _ h
  · exact expansion_sound A left right _ h
  · exact common_sound A left right _ h

private theorem other_tag {a : Atom} {h : String} (tagged : ProgramText.Recording.head a = some h)
    (outside : h ∉ heads) (left right) : Meaning A left right a := by
  unfold Meaning
  split <;> try trivial
  rename_i name fields
  change some name = some h at tagged
  obtain rfl := Option.some.inj tagged
  unfold Claim
  split <;> trivial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem helper_output {c : ProgramText.Clause} (helper : c ∈ ProgramText.Scope.clauses id)
    {r : Rule} (inside : r ∈ c.rules) (σ : String → Atom) {a} (made : a ∈ r.makes) :
    ∃ h, ProgramText.Recording.head (substitute σ a) = some h ∧ h ∉ heads := by
  have cert : (ProgramText.Scope.clauses id).all (fun c => c.rules.all fun r => r.makes.all fun a =>
      (ProgramText.Recording.head a).any fun t => !heads.contains t) = true := by decide_cbv
  have valid := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert _ helper) _ inside) a made
  obtain ⟨h,head_,apart_⟩ := (Option.any_eq_true ..).mp valid
  exact ⟨h,ProgramText.Recording.substitute_head head_ σ,by simpa using apart_⟩

private theorem helper_sound {c : ProgramText.Clause} (helper : c ∈ ProgramText.Scope.clauses id)
    {r : Rule} (inside : r ∈ c.rules) (σ : String → Atom) {a} (made : a ∈ r.makes) (left right) :
    Meaning A left right (substitute σ a) := by
  obtain ⟨_,tagged,other⟩ := helper_output helper inside σ made
  exact other_tag A tagged other left right

private theorem sub_sides {q a b} (selected : sides q = some (a,b)) (σ : String → Atom) :
    sides (substitute σ q) = some (substitute σ a,substitute σ b) := by
  unfold sides at selected
  split at selected <;> try contradiction
  cases selected
  change sides (substitute σ (form _ _)) = _
  rw [EvaluationLocalWords.Frames.substitute_form]; rfl

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open EvaluationLocalWords.Payload (raw)

/-- The model respects precisely the ground equations selected from a store. -/
def Models (rows : Set Atom) : Prop := ∀ rec_ ∈ rows, ∀ {a b}, sides rec_ = some (a,b) → A.denote a = A.denote b

/-- Every model of the records in this finite snapshot identifies the
original terms as soon as the ordinary comparison has published yes. No
typing, acyclicity, termination or completeness of a proof search is used. -/
theorem verdict_sound (ds : List (Nat × Pattern × Pattern)) (absent : List Pattern) (a b : Pattern) (n : Nat)
    (accepts : verdict yes ∈ rounds (consequence (rules := text.rules)) (seed ds absent a b) n)
    (model : Models A (rounds (consequence (rules := Recording.rules)) (seed ds absent a b) n)) :
    A.denote (raw a) = A.denote (raw b) := by
  let P := Meaning A (raw a) (raw b)
  have initial (q) (inside : q ∈ seed ds absent a b) : P q := by
    simp only [seed,text_facts,List.mem_toFinset,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with (((rfl | rfl | rfl) | ⟨d,_,rfl⟩) | ⟨x,_,rfl⟩) | rfl | rfl <;> first | exact ⟨rfl,rfl⟩ | trivial
  have all_ := ProgramText.Recording.induction_with_records (code := text.rules) (note := Recording.note) n P initial
  suffices proof : P (verdict yes) from proof rfl

  apply all_ _ _ accepts
  intro r rule σ reads _ logged q made
  rcases (text_rules r).mp rule with base | ⟨c,helper,inside⟩
  · apply rule_sound A base _ _ σ reads _ q made
    change Respects A σ ((Recording.note r).bind primitive)
    cases h : Recording.note r with
    | none => trivial
    | some rec_ =>
      cases hs : primitive rec_ with
      | none => simp [hs,Respects]
      | some ab =>
        obtain ⟨k,u,v⟩ := ab
        simpa [hs,Respects] using model _ (logged rec_ h) (sub_sides (primitive_sides hs) σ)
  · exact helper_sound A helper inside σ made _ _

open Mettapedia.GSLT.Control.Comparison (Language)
open EvaluationComparison (Key)

/-- A faithful object encoding, including open indices and binder metadata. -/
def Object (a : Atom) := ∃ p : Pattern, a = raw p

private theorem first_arg {c x y} (obj : Object (ap c (cell x y))) : Object x := by
  obtain ⟨t,whole_⟩ := obj
  obtain ⟨_,_,_,_,xs⟩ := ap_raw.mp whole_
  obtain ⟨u,_,_,found,_⟩ := cell_args.mp xs
  exact ⟨u,found⟩

variable {L : Language Pattern Key} {ds : List (Nat × Pattern × Pattern)} {l r : Pattern}

private theorem eval_arg {start t k} (present : Fact L ds l r (form "at" [start,eval t k])) : Object t := by
  obtain ⟨_,_,m,_,here,_⟩ := fact_state present
  exact first_arg ⟨m.pattern,here⟩

theorem reduce_arg {start t k} (present : Fact L ds l r (form "at" [start,reduce t k])) : Object t := by
  obtain ⟨_,_,m,_,here,_⟩ := fact_state present
  exact first_arg ⟨m.pattern,here⟩

private theorem entry_args {h i t} (present : Fact L ds l r (form "entry" [h,form "body" [i,t]])) : Object h ∧ Object t := by
  rcases fact_entry present with ⟨_,_,e,_⟩ | ⟨u,v,k,head_,e,_⟩
  · cases e
  · have eq := (form_eq.mp e).2
    exact ⟨⟨u,head_⟩,⟨v,(List.cons.inj (List.cons.inj eq).2).1⟩⟩

theorem whole_arg {h k t rest} (present : Fact L ds l r (form "whole" [h,k,t,rest])) : Object t := by
  obtain ⟨_,p,_,_,_,_,here,_,_⟩ := fact_whole present
  exact ⟨p,here⟩

private theorem final_object {v : Final} {t} (same : done t = v.atom) : Object t := by
  cases v with
  | value v => exact ⟨v.term,(List.cons.inj (form_eq.mp same).2).1⟩
  | stuck h fs => simp [Final.atom,done,stuck,form_eq] at same

theorem domain_left {s a b d t v} (present : Fact L ds l r (form "meet" [s,a,b,form "done" [lam d t],v])) : Object d := by
  obtain ⟨_,_,f,_,_,_,_,h,_,_⟩ := fact_meet present
  exact first_arg (final_object (v := f) h)

theorem domain_right {s a b d t v} (present : Fact L ds l r (form "meet" [s,a,b,v,form "done" [lam d t]])) : Object d := by
  obtain ⟨_,_,_,f,_,_,_,_,h,_⟩ := fact_meet present
  exact first_arg (final_object (v := f) h)

private theorem pair_objects {s a b t x y tail} (present : Fact L ds l r
    (form "pairs" [s,a,b,form "cell" [form "pair" [t,x,y],tail]])) : Object x ∧ Object y := by
  obtain ⟨_,_,ps,_,_,_,e,_⟩ := fact_pairs present
  cases ps with
  | nil => cases e
  | cons p ps =>
    have lists := (form_eq.mp e).2
    have fields := (form_eq.mp (List.cons.inj lists).1).2
    obtain ⟨_,rest⟩ := List.cons.inj fields
    obtain ⟨one,rest⟩ := List.cons.inj rest
    exact ⟨⟨p.1,one⟩,⟨p.2,(List.cons.inj rest).1⟩⟩

private theorem make_lam {a b} (dom : Object a) (body : Object b) : Object (lam a b) := by
  obtain ⟨x,rfl⟩ := dom; obtain ⟨y,rfl⟩ := body; exact ⟨.apply "Lam" [x,.lambda none y],rfl⟩
private theorem make_typeLam {b} (body : Object b) : Object (typeLam b) := by
  obtain ⟨y,rfl⟩ := body; exact ⟨.apply "TypeLam" [.lambda none y],rfl⟩

private def Printable (L : Language Pattern Key) (ds : List (Nat × Pattern × Pattern)) (l r : Pattern)
    (p : Rule × Option Primitive) : Prop := ∀ σ : String → Atom,
    (∀ x ∈ p.1.reads, Fact L ds l r (substitute σ x)) → (∀ x ∈ p.1.makes, Fact L ds l r (substitute σ x)) →
    match p.2 with | none => True | some (_,a,b) => Object (substitute σ a) ∧ Object (substitute σ b)

set_option maxHeartbeats 3000000 in
private theorem observed_objects (L : Language Pattern Key) (ds : List (Nat × Pattern × Pattern)) (l r : Pattern) :
    (∀ p ∈ steps, Printable L ds l r p) ∧ (∀ p ∈ unfoldings, Printable L ds l r p) ∧
      (∀ p ∈ expansions, Printable L ds l r p) := by
  refine ⟨?_,?_,?_⟩ <;> rule_cases
  all_goals grind [reduce_arg,eval_arg,entry_args,whole_arg,domain_left,domain_right,pair_objects,make_lam,make_typeLam]

private theorem printable {p : Rule} (member : p ∈ comparison) : Printable L ds l r (annotatedRule p) := by
  have found := List.mem_map_of_mem (f := annotatedRule) member
  rw [registry] at found
  simp only [List.mem_append] at found
  obtain ⟨m,u,e⟩ := observed_objects L ds l r
  rcases found with (((h | h) | h) | h) | h
  · exact m _ h
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp h; rw [←eq]; exact fun _ _ _ => trivial
  · exact u _ h
  · exact e _ h
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp h; rw [←eq]; exact fun _ _ _ => trivial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The two projected endpoints of an enabled recorder rule are encodings
of actual objects. The premises here are facts of the ordinary comparison. -/
theorem firing_objects {rule : Rule} {template} (selected : Recording.note rule = some template) (σ : String → Atom)
    (reads : ∀ x ∈ rule.reads, Fact L ds l r (substitute σ x))
    (made : ∀ x ∈ rule.makes, Fact L ds l r (substitute σ x)) :
    ∃ a b : Pattern, sides (substitute σ template) = some (raw a,raw b) := by
  have cert : Recording.observations.all (fun (d,t) => comparison.contains d && (primitive t).isSome) = true := by decide +kernel
  have valid := List.all_eq_true.mp cert _ (Recording.note_registered selected)
  simp only [Bool.and_eq_true,List.contains_iff_mem,Option.isSome_iff_exists] at valid
  obtain ⟨base,⟨⟨k,a,b⟩,printed⟩⟩ := valid
  have objects := printable base σ reads made
  change (match (Recording.note rule).bind primitive with | none => True | some (_,a,b) => Object (substitute σ a) ∧ Object (substitute σ b)) at objects
  simp only [selected,Option.bind_some,printed] at objects
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := objects
  exact ⟨p,q,by simpa only [hp,hq] using sub_sides (primitive_sides printed) σ⟩

end Mettapedia.Languages.Megalodon.ComparisonText.RecordedMeaning
