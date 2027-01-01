module

public import Mettapedia.GSLT.Compilation.EvaluationStrictStates

/-! # Exact inspection and resumption at arbitrary stack depth -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.Machines.Refocusing (State Context Configuration Decision)
open RootExecution (alphabet Ground)
open Administration

private def vector {α : Type*} (xs : List α) {n : Nat} (len : xs.length = n) (i : Fin n) : α :=
  xs[i.val]'(len.symm ▸ i.isLt)

private theorem list_vector {α : Type*} (xs : List α) {n : Nat} (len : xs.length = n) :
    List.ofFn (vector xs len) = xs := by subst n; exact List.ofFn_getElem

theorem inspectingFor (hole : Nat → String) {m : Machine} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule}
    (checked : traversalFor hole m n l g g.category = true) (env : RelationEnv) (xs : List Pattern)
    (len : xs.length = g.params.length) (k : Pattern) :
    ∃ w, renderDecision n m.spec g k (m.spec.declaration.inspect () (.apply g.label xs)) = some w ∧
      ∀ out, Step env l (.apply (n.eval g.category) [.apply g.label xs,k]) out ↔ out = w := by
  let args := vector xs len
  have full : List.ofFn args = xs := list_vector xs len
  have enter := (Bool.and_eq_true_iff.mp checked).1
  rw [←full]
  by_cases value : g.label ∈ m.spec.values
  · have row : selectsLayout l (n.stem ++ "Value_" ++ g.label) (whole (n.eval g.category) g n.forbidden)
        (whole (n.ret g.category) g n.forbidden) = true := by simpa [enterFor,value] using enter
    exact ⟨_,inspect_value n m.spec g args k value,fun out => step_layout_iff row env args k out⟩
  · cases order : m.spec.order g.label with
    | nil =>
      have row : selectsLayout l (n.stem ++ "Ready_" ++ g.label) (whole (n.eval g.category) g n.forbidden)
          (whole (n.reduce g.category) g n.forbidden) = true := by simpa [enterFor,value,order] using enter
      exact ⟨_,inspect_ready n m.spec g args k value order,fun out => step_layout_iff row env args k out⟩
    | cons i rest =>
      have pos : (m.spec.order g.label)[0]? = some i := by rw [order]; rfl
      obtain ⟨fits,read⟩ := slot_spec (selected_slot_for checked pos).1
      have row : selectsLayout l (n.stem ++ "Focus_" ++ g.label) (whole (n.eval g.category) g n.forbidden)
          (atSlot n (n.eval (hole i)) g 0 ⟨i,hole i⟩ fits) = true := by
        simpa [enterFor,value,order,fits] using enter
      exact ⟨_,inspect_focus n m.spec g args k value ⟨i,hole i⟩ rest order read fits,
        fun out => step_layout_iff row env args k out⟩

theorem resumingFor (hole : Nat → String) {m : Machine} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule}
    (checked : traversalFor hole m n l g g.category = true) (env : RelationEnv) (f : (Sig m).Frame () ())
    (v : (Sig m).Value ()) (k : Pattern) (head : f.1.con = g.label)
    (len : (f.1.before ++ v.1 :: f.1.after).length = g.params.length) :
    ∃ w, renderDecision n m.spec g k (m.spec.declaration.resume m.admitted.strategy.wellFormed f v) = some w ∧
      ∀ out, Step env l (.apply (n.ret (hole f.1.before.length)) [v.1,packFrame n f.1.con f.1.index (f.1.before ++ f.1.after) k]) out ↔ out = w := by
  let xs := f.1.before ++ v.1 :: f.1.after
  let args := vector xs len
  have full : List.ofFn args = xs := list_vector xs len
  let p : OperandSlot := ⟨f.1.before.length,hole f.1.before.length⟩
  have here := f.2.1
  change (m.spec.order f.1.con)[f.1.index]? = some p.index at here
  rw [head] at here
  obtain ⟨first,stage⟩ := selected_slot_for checked here
  obtain ⟨fits,_⟩ := slot_spec first
  rw [head]
  cases next : (m.spec.order g.label)[f.1.index+1]? with
  | none =>
    have row : selectsLayout l (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString f.1.index)
        (atSlot n (n.ret (hole f.1.before.length)) g f.1.index p fits) (whole (n.reduce g.category) g n.forbidden) = true := by
      simpa only [resumeFor,next,dite_eq_left fits] using stage
    have read := resume_last n m.spec m.admitted.strategy.wellFormed g f v k head next
    exact ⟨_,read,fun out => by rw [step_finish_iff n m.spec m.admitted.strategy.wellFormed g f v p head here next fits row
        env args k out full,read,Option.some.injEq]; exact eq_comm⟩
  | some i =>
    let q : OperandSlot := ⟨i,hole i⟩
    obtain ⟨qfits,qread⟩ := slot_spec (selected_slot_for checked next).1
    have row : selectsLayout l (n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString f.1.index)
        (atSlot n (n.ret (hole f.1.before.length)) g f.1.index p fits)
        (atSlot n (n.eval (hole i)) g (f.1.index+1) q qfits) = true := by
      simpa only [resumeFor,next,dite_eq_left fits,dite_eq_left qfits] using stage
    have inside : q.index < xs.length := len.symm ▸ qfits
    have read := resume_next n m.spec m.admitted.strategy.wellFormed g f v k head q next qread inside
    exact ⟨_,read,fun out => by rw [step_advance_iff n m.spec m.admitted.strategy.wellFormed g f v p q head here next qread
        fits qfits row env args k out full,read,Option.some.injEq]; exact eq_comm⟩

theorem inspecting {m : Machine} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule}
    (checked : traversalChecks m n l g g.category = true) (env : RelationEnv) (xs : List Pattern)
    (len : xs.length = g.params.length) (k : Pattern) :
    ∃ w, renderDecision n m.spec g k (m.spec.declaration.inspect () (.apply g.label xs)) = some w ∧
      ∀ out, Step env l (.apply (n.eval g.category) [.apply g.label xs,k]) out ↔ out = w :=
  inspectingFor (fun _ => g.category) checked env xs len k

theorem resuming {m : Machine} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule}
    (checked : traversalChecks m n l g g.category = true) (env : RelationEnv) (f : (Sig m).Frame () ())
    (v : (Sig m).Value ()) (k : Pattern) (head : f.1.con = g.label)
    (len : (f.1.before ++ v.1 :: f.1.after).length = g.params.length) :
    ∃ w, renderDecision n m.spec g k (m.spec.declaration.resume m.admitted.strategy.wellFormed f v) = some w ∧
      ∀ out, Step env l (.apply (n.ret g.category) [v.1,packFrame n f.1.con f.1.index (f.1.before ++ f.1.after) k]) out ↔ out = w :=
  resumingFor (fun _ => g.category) checked env f v k head len

/-- All semantic traversal firings are deterministic. Candidate contractions
are the sole source of branching. -/
theorem scanning_unique {m : Machine} {env : RelationEnv} {s : State (Sig m) ()} {a b : Node m}
    (left : Local m env (.scanning s) a) (right : Local m env (.scanning s) b) : a = b := by
  cases left with
  | search step got =>
    cases right with
    | search step' got' => cases step.symm.trans step'; exact Option.some.inj (got.symm.trans got')
    | halt => cases step
  | halt =>
    cases right with
    | search step _ => cases step
    | halt => rfl

/-- This witness comes from independent inspection or resumption of the
semantic frame stack. Every physical successor is its one concrete wire. -/
theorem search_exact {m : Machine} {n : Layout} {sort : String} {l : LanguageDef.Source}
    (checked : check m n l sort = true) (guestEnv targetEnv : RelationEnv) (s : State (Sig m) ())
    (good : Node.Good m (alphabet m.language sort) (.scanning s)) :
    ∃ next, Local m guestEnv (.scanning s) next ∧ Node.Good m (alphabet m.language sort) next ∧
      ∀ w, Step targetEnv l (Node.wire m n sort (.scanning s)) w ↔ w = Node.wire m n sort next := by
  cases s with
  | @eval i term ctx =>
    cases i
    obtain ⟨ctxOK,tree⟩ := good
    obtain ⟨head,xs,rfl,decl⟩ := RootExecution.ground_root tree
    obtain ⟨g,inTerms,category,label,arity⟩ := find_head decl
    subst head; subst sort
    have chosen := for_constructor checked inTerms rfl
    obtain ⟨w,read,fire⟩ := inspecting (Bool.and_eq_true_iff.mp chosen).1 targetEnv xs arity.symm (stack m n g.category ctx)
    have grounded : Ground (alphabet m.language g.category) (m.spec.declaration.inspect () (.apply g.label xs)).reconstruct := by
      have eq : (m.spec.declaration.inspect () (.apply g.label xs)).reconstruct = Pattern.apply g.label xs :=
        m.spec.declaration.inspectAt_reconstruct () (.apply g.label xs) _ rfl
      exact (congrArg (fun p : Pattern => Ground (alphabet m.language g.category) p) eq).mpr tree
    obtain ⟨next,dispatched',wire',ok⟩ := dispatch_wire chosen rfl ctxOK grounded read
    exact ⟨next,.search rfl dispatched',ok,fun out => wire' ▸ fire out⟩
  | @ret i v ctx =>
    cases ctx with
    | nil =>
      obtain ⟨halt, _⟩ := boundary checked
      cases selected : (ControlShape.second (n.ret sort) (n.halt sort)).select? l with
      | none => simp [RootExecution.haltChecked,selected] at halt
      | some r =>
        have fields : operationalRow r = operationalRow (haltRule n sort) := by
          simpa [RootExecution.haltChecked,selected] using halt
        refine ⟨.done v,.halt v,good.2,fun w => ?_⟩
        exact ((ControlShape.second (n.ret sort) (n.halt sort)).step_iff selected targetEnv [] v.1 w).trans
          ((same_firing fields _ _).trans (halt_fires_iff n sort v.1 w))
    | @cons mid inner rest f =>
      cases mid; cases i
      obtain ⟨⟨ctxOK,frameOK⟩,tree⟩ := good
      obtain ⟨g,inTerms,category,label,arity⟩ := find_head frameOK.1
      subst sort
      have chosen := for_constructor checked inTerms rfl
      have len : (f.1.before ++ v.1 :: f.1.after).length = g.params.length := by
        simp only [List.length_append,List.length_cons]; omega
      obtain ⟨w,read,fire⟩ := resuming (Bool.and_eq_true_iff.mp chosen).1 targetEnv f v (stack m n g.category rest) label.symm len
      have grounded : Ground (alphabet m.language g.category) (m.spec.declaration.resume m.admitted.strategy.wellFormed f v).reconstruct := by
        have eq : (m.spec.declaration.resume m.admitted.strategy.wellFormed f v).reconstruct = f.1.plug v.1 :=
          m.spec.declaration.resumeAt_reconstruct m.admitted.strategy.wellFormed f v _ rfl
        exact (congrArg (fun p : Pattern => Ground (alphabet m.language g.category) p) eq).mpr
          ((plug_ground_iff _ _ _).mpr ⟨tree,frameOK⟩)
      obtain ⟨next,dispatched',wire',ok⟩ := dispatch_wire chosen rfl ctxOK grounded read
      exact ⟨next,.search rfl dispatched',ok,fun out => wire' ▸ fire out⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.StrictExecution
