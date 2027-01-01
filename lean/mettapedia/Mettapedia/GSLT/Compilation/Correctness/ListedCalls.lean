module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedReplyMatching
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepPresented

/-!
# Scoped calls through lists of presentations

A single extra read supplies the alternatives of a value. A recursive
step reads its input through that operation, takes one step, then reads
the result through the same operation. The root stays as written.
Relation lookup uses the original arguments. The returned fields are
presented independently before matching. The translated vector of
rewrite instructions is shared with the literal interpreter.

The listing can be empty, directed or repetitive. It need not describe
an equivalence. Equal alternatives retain their separate positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ListedCalls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Hosting.Premises.CallReturn
open Enumeration (bodyAnswers answersFrom scan)
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open ScopedPatterns (outputPattern)
open CallFirings (Entry)

abbrev Listing := Pattern → List Pattern
abbrev Q := Question ⊕ Pattern
abbrev V := Response ⊕ Pattern
abbrev Label := Position ⊕ Nat
abbrev B := Body Q V Empty
abbrev Replies := Question → List Response

variable (present : Listing) {n : Nat} (image : Image n)

def display (value : Pattern) (next : Pattern → B) : B :=
  .invoke (.inr value) fun
    | .inr p => next p
    | _ => .refuse

def ask (q : Question) (next : Response → B) : B :=
  match q with
  | .inl (.step s) => display s fun a => .invoke (.inl (.inl (.step a))) fun
      | .inl (.inl (.reduced (w,b))) => display b fun t => next (answer (w,t))
      | _ => .refuse
  | other => .invoke (.inl other) fun
      | .inl v => next v
      | _ => .refuse

def adapt : Continuation → B
  | .refuse => .refuse
  | .check e _ => e.elim
  | .yield v => .yield (.inl v)
  | .invoke q next => ask q fun v => adapt (next v)
  | .fresh k rest => .fresh (fun i => adapt (k i)) (adapt rest)

def tuples (data : List (List Pattern)) : List (List Pattern) :=
  data.flatMap fun tuple => List.sections (tuple.map present)

def view : Image n :=
  { image with query := fun name args => tuples present (image.query name args) }

def entries : Enumeration.Entries Q V Label
  | .inl q => (menu (view present image) q).map fun (i,b) => (.inl i,adapt b)
  | .inr s => (present s).zipIdx.map fun (p,i) => (.inr i,.yield (.inr p))

def initial : Q → List V
  | .inl q => (initialReplies (view present image) q).map Sum.inl
  | .inr s => (present s).map Sum.inr

def run := answersFrom (entries present image) (initial present image)

def through (calls : Replies) : Replies
  | .inl (.step s) => (present s).flatMap fun a =>
      (calls (.inl (.step a))).flatMap fun
        | .inl (.reduced (w,b)) => (present b).map fun t => answer (w,t)
        | _ => []
  | q => calls q

def direct : Nat → Replies :=
  fun depth => Nat.rec (initialReplies (view present image))
    (fun _ lower => scan (menu (view present image)) (through present lower)) depth

theorem displays (d : Nat) (s : Pattern) :
    run present image d (.inr s) = (present s).map Sum.inr := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [run,answersFrom,scan,entries,List.flatMap_map,bodyAnswers]
    conv_rhs => rw [← List.zipIdx_map_fst 0 (present s), List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem ask_answers (d : Nat) (lower : Replies)
    (ih : ∀ q, run present image d (.inl q) = (lower q).map Sum.inl)
    (q : Question) (next : Response → B) :
    bodyAnswers (run present image d) (ask q next) =
      (through present lower q).flatMap (fun x => bodyAnswers (run present image d) (next x)) := by
  rcases q with (s|⟨name,current,args⟩)|op
  · simp only [ask,display,bodyAnswers,displays,ih,through,List.flatMap_map,List.flatMap_assoc]
    apply List.flatMap_congr
    intro a _
    apply List.flatMap_congr
    rintro ((⟨w,b⟩|⟨data,bs⟩)|v) _ <;>
      simp [answer,bodyAnswers,displays,List.flatMap_map]
  · simp only [ask,bodyAnswers,ih,through,List.flatMap_map]
  · simp only [ask,bodyAnswers,ih,through,List.flatMap_map]

theorem adapt_answers (d : Nat) (lower : Replies)
    (ih : ∀ q, run present image d (.inl q) = (lower q).map Sum.inl) (b : Continuation) :
    bodyAnswers (run present image d) (adapt b) =
      (bodyAnswers (through present lower) b).map Sum.inl := by
  induction b with
  | refuse | fresh | yield => rfl
  | check e => exact e.elim
  | invoke q next rec =>
    rw [adapt,ask_answers present image d lower ih,bodyAnswers,List.map_flatMap]
    exact List.flatMap_congr fun v _ => rec v

theorem run_direct (d : Nat) (q : Question) :
    run present image d (.inl q) = (direct present image d q).map Sum.inl := by
  induction d generalizing q with
  | zero => rfl
  | succ d ih =>
    change scan (entries present image) (run present image d) _ =
      (scan (menu (view present image)) (through present (direct present image d)) _).map _
    rw [scan,entries,List.flatMap_map,scan,List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨i,b⟩ _
    exact adapt_answers present image d _ ih b

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

abbrev repliesAt (d : Nat) := through present (direct present (translate env lang) d)

theorem read_local (d : Nat) (op : Inspection) :
    repliesAt present env lang d (.inr op) = op.results.map Sum.inr := by
  cases d with
  | zero => rfl
  | succ d =>
    change scan (menu _) _ (.inr op) = _
    simp only [scan,menu,List.flatMap_map,bodyAnswers]
    conv_rhs => rw [← List.zipIdx_map_fst 0 op.results,List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem read_table (d : Nat) (name : String) (known : Bindings) (args : ScopedPatterns.Columns) :
    repliesAt present env lang d (.inl (.relation name known args)) =
      ((queryResults (view present (translate env lang)).query name known args).map Prod.snd).map Sum.inl := by
  cases d with
  | zero => rfl
  | succ d =>
    change scan (menu _) _ (.inl (.relation name known args)) = _
    simp only [scan,menu,List.flatMap_map,bodyAnswers,List.map_map]
    rw [← List.map_eq_flatMap]
    rfl

theorem inspect_results (d : Nat) (op : Inspection) (k : Bindings → Continuation) :
    bodyAnswers (repliesAt present env lang d) (inspect op k) =
      op.results.flatMap fun bs => bodyAnswers (repliesAt present env lang d) (k bs) := by
  simp only [inspect,bodyAnswers,read_local,List.flatMap_map]

theorem match_results (d : Nat) (bs : Bindings) (p : Pattern) (a : Answer)
    (k : Witness → Bindings → Continuation) :
    bodyAnswers (repliesAt present env lang d) (onReply bs (outputPattern p) a k) =
      ((matchPattern p a.2).filterMap fun m =>
        (mergeBindings bs m).map fun final => (Witness.premiseStep a.1 a.2 m final,final)).flatMap
          fun (w,b) => bodyAnswers (repliesAt present env lang d) (k w b) := by
  simp only [onReply,inspect_results,Inspection.results,ScopedPatterns.output_exact,
    ScopedPatterns.output_mode,Inputs.combine_literal,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  apply List.flatMap_congr
  intro m _
  cases mergeBindings bs m <;> simp [bodyAnswers]

theorem relation_results (d : Nat) (bs : Bindings) (name : String) (args : List Pattern)
    (sites : Pattern) (k : Witness → Bindings → Continuation) :
    bodyAnswers (repliesAt present env lang d) (readPremise sites bs (.relationQuery name args) k) =
      (presentedPremiseAt env lang present (presentedStepsAt env lang present d) sites bs
        (.relationQuery name args)).flatMap fun (w,b) => bodyAnswers (repliesAt present env lang d) (k w b) := by
  simp only [readPremise,OrderedQueries.Call.ofSource?,readCall,ScopedPatterns.columns,
    bodyAnswers,read_table,presentedPremiseAt,isBase,ite_true,
    presentedBaseStep,observePresented,presentedQueryStep,view,translate,queryResults,ScopedPatterns.Columns.read,
    ScopedPatterns.Columns.offer,ScopedPatterns.Columns.fields,ScopedPatterns.tuple_exact,
    Guard.provided,Guard.offer,Guard.accept,
    List.flatMap_map,List.flatMap_assoc]
  generalize Engine.builtinRelationTuples lang name (args.map (applyBindings bs)) ++
    env.tuples name (args.map (applyBindings bs)) = provided
  conv_rhs => rw [← List.flatMap_assoc]
  change _ = (tuples present provided).flatMap _
  conv_rhs => rw [← List.zipIdx_map_fst 0 (tuples present provided),List.flatMap_map]
  apply List.flatMap_congr
  intro tuple _
  simp only [List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Engine.matchRelationArgs bs args tuple.1),List.flatMap_map]
  apply List.flatMap_congr
  intro extra _
  cases mergeBindings bs extra.1 <;> simp

section Recursive

variable (d : Nat) (lower : ∀ s, direct present (translate env lang) d (.inl (.step s)) =
    (presentedStepsAt env lang present d s).map answer)

include lower in
theorem child_results (sites : Pattern) (bs : Bindings) {p : Premise}
    {s t : Pattern} (ends : stepEndpoints p = some (s,t))
    (k : Witness → Bindings → Continuation) :
    bodyAnswers (repliesAt present env lang d) (callStep sites bs p k) =
      (presentedPremiseAt env lang present (presentedStepsAt env lang present d) sites bs p).flatMap
        fun (w,b) => bodyAnswers (repliesAt present env lang d) (k w b) := by
  have move : presentedPremiseAt env lang present (presentedStepsAt env lang present d) sites bs p =
      (applyBindingsMoved? sites bs (stepDepth sites p) s).toList.flatMap fun u =>
        (present u).flatMap fun redex =>
          (presentedStepsAt env lang present d redex).flatMap fun entry =>
            (present entry.2).flatMap fun candidate =>
              (matchPattern t candidate).filterMap fun m =>
                (mergeBindings bs m).map fun final =>
                  (Witness.premiseStep entry.1 candidate m final,final) := by
    cases p <;> simp [stepEndpoints] at ends
    all_goals obtain ⟨rfl,rfl⟩ := ends
    all_goals simp only [presentedPremiseAt,isBase,Bool.false_eq_true,ite_false,stepEndpoints]
  simp only [move,callStep,ends]
  cases h : applyBindingsMoved? sites bs (stepDepth sites p) s with
  | none => rfl
  | some subject =>
    have inner : repliesAt present env lang d (.inl (.step subject)) =
        (present subject).flatMap fun redex =>
          (presentedStepsAt env lang present d redex).flatMap fun pair =>
            (present pair.2).map fun y => answer (pair.1,y) := by
      simp only [repliesAt,through,lower,List.flatMap_map,answer]
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      bodyAnswers,inner,List.flatMap_map,List.flatMap_assoc,answer,match_results]

include lower in
theorem premise_results (sites : Pattern) (bs : Bindings) (p : Premise)
    (k : Witness → Bindings → Continuation) :
    bodyAnswers (repliesAt present env lang d) (readPremise sites bs p k) =
      (presentedPremiseAt env lang present (presentedStepsAt env lang present d) sites bs p).flatMap
        fun (w,b) => bodyAnswers (repliesAt present env lang d) (k w b) := by
  cases p with
  | freshness condition =>
    simp only [readPremise,OrderedQueries.Call.ofSource?,readCall,ScopedPatterns.nameOperand,
      ScopedPatterns.subject,inspect_results,Inspection.results,ScopedPatterns.Subject.offer,
      ScopedPatterns.NameOperand.read,presentedPremiseAt,isBase,ite_true,
      presentedBaseStep,observePresented,List.flatMap_map,Guard.read_fresh,Guard.fresh,
      Guard.subject,Guard.nameAt]
    cases Engine.resolveFreshVarName bs condition.varName <;>
      simp only [Option.map_none, Option.map_some, NameApartness.permits_eq]
  | relationQuery name args => exact relation_results present env lang d bs name args sites k
  | congruence s t => exact child_results present env lang d lower sites bs (p := .congruence s t) rfl k
  | scopedStep step => exact child_results present env lang d lower sites bs (p := .scopedStep step) rfl k
  | forAll collection parameter body =>
    simp only [readPremise,presentedPremiseAt]
    split
    next kind elements found =>
      rw [found]
      rw [Enumeration.traverse_answers _ _ (fun member =>
        (presentedPremiseAt env lang present (presentedStepsAt env lang present d)
          (bodySites sites collection parameter) (bindParameter bs parameter member) body).map Prod.fst)]
      · simp only [List.flatMap_map]
      · intro element more
        rw [premise_results (bodySites sites collection parameter) (bindParameter bs parameter element) body]
        simp only [List.flatMap_map]
    next missing =>
      split
      next kind elements found => exact (missing kind elements found).elim
      next => rfl
termination_by sizeOf p

include lower in
theorem premises_results (sites : Pattern) (ps : List Premise) (bs : Bindings)
    (k : List Witness → Bindings → Continuation) :
    bodyAnswers (repliesAt present env lang d) (readPremises sites ps bs k) =
      (presentedPremisesAt env lang present (presentedStepsAt env lang present d) sites bs ps).flatMap
        fun (ws,b) => bodyAnswers (repliesAt present env lang d) (k ws b) := by
  induction ps generalizing bs k with
  | nil => simp [readPremises,CallFirings.visit,presentedPremisesAt]
  | cons p tail ih =>
    simp only [readPremises,CallFirings.visit,presentedPremisesAt,
      premise_results present env lang d lower,List.flatMap_assoc,List.flatMap_map]
    apply List.flatMap_congr
    rintro ⟨proof,out⟩ _
    exact ih out (fun ws => k (proof :: ws))

end Recursive

theorem direct_exact (depth : Nat) (s : Pattern) :
    direct present (translate env lang) depth (.inl (.step s)) =
      (presentedStepsAt env lang present depth s).map answer := by
  induction depth generalizing s with
  | zero => rfl
  | succ depth ih =>
    change scan (menu (view present (translate env lang))) (repliesAt present env lang depth)
      (.inl (.step s)) = _
    have same : menu (view present (translate env lang)) (.inl (.step s)) =
        alternatives env lang (.inl (.step s)) := by
      rw [← menu_exact]
      rfl
    rw [scan,same]
    simp only [alternatives,presentedStepsAt,List.flatMap_assoc,List.map_flatMap]
    apply List.flatMap_congr
    intro index _
    cases selected : lang.rewrites[index]? with
    | none => rfl
    | some rule =>
      simp only [List.flatMap_map,List.map_flatMap]
      conv_rhs => rw [← List.zipIdx_map_fst 0 (matchRule rule s),List.flatMap_map]
      apply List.flatMap_congr
      intro current _
      rw [ScopedPremiseCorrespondence.applyRule,premises_results present env lang depth ih,
        List.filterMap_eq_flatMap_toList,List.map_flatMap]
      apply List.flatMap_congr
      rintro ⟨proofs,final⟩ _
      cases reduced : ruleReduct? rule final <;> simp [reduced,bodyAnswers,answer]

abbrev root (s : Pattern) : Q := .inl (.inl (.step s))
abbrev output (a : Answer) : V := .inl (answer a)

theorem ordered (depth : Nat) (s : Pattern) :
    run present (translate env lang) depth (root s) =
      (presentedStepsAt env lang present depth s).map output := by
  rw [root,run_direct,direct_exact,List.map_map]
  rfl

#print axioms ordered

/-- Every bound starts with the local reads available. Each such
answer is backed by an actual yield site. -/
theorem seed (q : Q) (v : V) (h : v ∈ initial present image q) :
    ∃ i, (i,Body.yield v) ∈ entries present image q := by
  rcases q with ((s|⟨name,bs,args⟩)|op)|term
  · simp [initial,initialReplies] at h
  · simp only [initial,initialReplies,List.mem_map] at h
    obtain ⟨_,⟨_,⟨⟨i,r⟩,mem,rfl⟩,rfl⟩,rfl⟩ := h
    exact ⟨.inl (.inl i),List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,rfl⟩⟩
  · simp only [initial,initialReplies,List.mem_map] at h
    obtain ⟨_,⟨b,mem,rfl⟩,rfl⟩ := h
    obtain ⟨i,e⟩ := List.mem_iff_get.mp mem
    have occ : (b,i.val) ∈ op.results.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
      (by rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some e)
    exact ⟨.inl (.inr i.val),List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,occ,rfl⟩,rfl⟩⟩
  · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,e⟩ := List.mem_iff_get.mp mem
    exact ⟨.inr i.val,List.mem_map.mpr ⟨(p,i.val),List.mk_mem_zipIdx_iff_getElem?.mpr
      (by rw [List.getElem?_eq_getElem i.isLt]; exact congrArg some e),rfl⟩⟩

/-- One entry for each actual instruction in the vector. -/
def rule (i : Fin n) : Entry Q V Label where
  Param := Input (image.rules.get i)
  request p := .inl (.inl (.step p.1))
  name p := .inl (.inl (.rewrite i.val p.2.val))
  body p := adapt ((lower i.val (image.rules.get i)).body p)

/-- Inspection, provider answers and the presentation of a value are
the local reads of the machine. None can directly answer a step. -/
def reads : Q → List (Label × V)
  | .inl (.inl (.step _)) => []
  | .inl (.inl (.relation name bs args)) =>
    (queryResults (view present image).query name bs args).map fun (i,r) =>
      (.inl (.inl i),.inl (.inl r))
  | .inl (.inr op) => op.results.zipIdx.map fun (b,i) => (.inl (.inr i),.inl (.inr b))
  | .inr p => (present p).zipIdx.map fun (v,i) => (.inr i,.inr v)

def sites : Option (Fin n) → Entry Q V Label
  | none => (CallFirings.table id (reads present image)).entry
  | some i => rule image i

def interpreter := CallFirings.program (Entry.machine (sites present image))

theorem rule_member (q : Q) (id : Label) (b : B) :
    (∃ i : Fin n, ∃ a : (rule image i).Param, (rule image i).request a = q ∧
      (rule image i).name a = id ∧ (rule image i).body a = b) ↔
      ∃ s, root s = q ∧ (id,b) ∈ entries present image (root s) := by
  constructor
  · rintro ⟨i,a,rfl,rfl,rfl⟩
    refine ⟨a.1,rfl,?_⟩
    let code := image.rules.get i
    have mem : (bindingsAt (code := code) a,a.2.val) ∈ (ScopedPatterns.run code.left a.1).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem a.2.isLt]; rfl)
    simp only [entries,menu,view]
    refine List.mem_map.mpr ⟨(.inl (.rewrite i.val a.2.val),code.start i.val (bindingsAt (code := code) a)),
      List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩,?_⟩
    · rw [dite_eq_left i.isLt]
      exact List.mem_map.mpr ⟨_,mem,rfl⟩
    · exact Prod.ext rfl (congrArg adapt (lower_body i.val code a).symm)
  · rintro ⟨s,rfl,mem⟩
    rw [root,entries,List.mem_map] at mem
    obtain ⟨⟨pos,body⟩,mem,h⟩ := mem
    rw [menu,List.mem_flatMap] at mem
    obtain ⟨index,bound,entry⟩ := mem
    have within := List.mem_range.mp bound
    let i : Fin n := ⟨index,within⟩
    rw [dite_eq_left within] at entry
    have selected := (code_entry index (image.rules.get i) (.inl (.step s)) pos body).mpr ⟨s,rfl,entry⟩
    obtain ⟨a,e₁,e₂,e₃⟩ := selected
    cases h
    exact ⟨i,a,congrArg Sum.inl e₁,congrArg Sum.inl e₂,congrArg adapt e₃⟩

theorem read_member (q : Q) (label : Label) (b : B) :
    (∃ a : (sites present image none).Param,
      (sites present image none).request a = q ∧ (sites present image none).name a = label ∧
        (sites present image none).body a = b) ↔
      (label,b) ∈ (reads present image q).map (fun (i,v) => (i,Body.yield v)) := by
  constructor
  · rintro ⟨⟨k,i⟩,rfl,rfl,rfl⟩
    exact List.mem_map.mpr ⟨_,List.get_mem (reads present image k) i,rfl⟩
  · intro h
    obtain ⟨⟨i,v⟩,mem,e⟩ := List.mem_map.mp h
    obtain ⟨p,hp⟩ := List.mem_iff_get.mp mem
    cases e
    exact ⟨⟨q,p⟩,rfl,congrArg Prod.fst hp,congrArg Body.yield (congrArg Prod.snd hp)⟩

theorem entry_iff (q : Q) (i : Label) (b : B) :
    (Entry.calls (sites present image)).entry q i b ↔ (i,b) ∈ entries present image q := by
  have splitSites : (Entry.calls (sites present image)).entry q i b ↔
      (i,b) ∈ (reads present image q).map (fun (j,v) => (j,Body.yield v)) ∨
      ∃ s, root s = q ∧ (i,b) ∈ entries present image (root s) := by
    rw [← read_member,← rule_member]
    constructor
    · rintro ⟨_|j,h⟩
      · exact .inl h
      · exact .inr ⟨j,h⟩
    · rintro (h|⟨j,h⟩)
      · exact ⟨none,h⟩
      · exact ⟨some j,h⟩
  rw [splitSites]
  rcases q with ((s|⟨name,bs,args⟩)|op)|term
  · simp [root,reads]
  · simp only [root,Sum.inl.injEq,reduceCtorEq,false_and,exists_false,or_false,reads,entries,
      menu,List.map_map]
    rfl
  · simp only [root,Sum.inl.injEq,reduceCtorEq,false_and,exists_false,or_false,reads,entries,
      menu,List.map_map]
    rfl
  · simp only [root,reduceCtorEq,false_and,exists_false,or_false,reads,entries,List.map_map]
    rfl

theorem finite_run (q : Q) (v : V) :
    CallFirings.Returns (interpreter present image) q v ↔ ∃ k, v ∈ run present image k q := by
  have e : Entry.calls (sites present image) = Enumeration.program (entries present image) := by
    have same := funext fun a => funext fun i => funext fun b => propext (entry_iff present image a i b)
    exact congrArg (fun entry => Program.mk entry Empty.elim false) same
  rw [interpreter,Entry.returns_iff,e]
  exact (exists_congr fun _ => (walk_iff _).symm).trans
    (Enumeration.walk_iff_finite_answers_from _ _ (seed present image) q v)

theorem returns_iff (s t : Pattern) (w : Witness) :
    CallFirings.Returns (interpreter present (translate env lang)) (root s) (output (w,t)) ↔
      Fixed.StepValid env lang s w t (.presented present) := by
  rw [finite_run]
  simp only [ordered,List.mem_map,output,answer,Sum.inl.injEq,Reply.reduced.injEq,exists_eq_right]
  exact ⟨fun ⟨_,h⟩ => stepValid_of_mem_presentedStepsAt h,
    fun valid => ⟨w.depth,mem_presentedStepsAt_of_stepValid valid le_rfl⟩⟩

theorem returns_iff_step (s t : Pattern) :
    (∃ w, CallFirings.Returns (interpreter present (translate env lang)) (root s) (output (w,t))) ↔
      Fixed.StepWith (.presented present) env lang s t :=
  exists_congr fun w => returns_iff present env lang s t w

theorem at_enough {depth : Nat} {s : Pattern} (enough : presentedEnough env lang present depth s = true)
    (t : Pattern) (w : Witness) :
    output (w,t) ∈ run present (translate env lang) depth (root s) ↔
      CallFirings.Returns (interpreter present (translate env lang)) (root s) (output (w,t)) := by
  rw [returns_iff,ordered]
  simp only [List.mem_map,output,answer,Sum.inl.injEq,Reply.reduced.injEq,exists_eq_right]
  exact ⟨stepValid_of_mem_presentedStepsAt,mem_presentedStepsAt_of_enough enough⟩

#print axioms returns_iff
#print axioms returns_iff_step
#print axioms at_enough

end Mettapedia.GSLT.Compilation.Correctness.ListedCalls
