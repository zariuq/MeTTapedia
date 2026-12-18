module

public import Mettapedia.GSLT.Compilation.EvaluationBindingProfile
public import Mettapedia.GSLT.Compilation.EvaluationRefocusingKernel

/-! # Closed typed operands in nested continuations

In the fixed-input control table, a strict frame comes from an ordinary constructor and keeps independently
typed siblings. A unary abstraction constructor is a value: the reader's
expanded binder is matched and returned intact, without descending into
the abstraction or treating its open body as a closed operand.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.Machines.Refocusing (State Context Configuration Decision)
open LanguageDef.WellSorted
open StrictExecution (Node Frames Sig Local stack dispatched)
open Administration

def FrameTyped (m : Machine) (sort : String) (f : Declaration.Slot TermView.ofPattern) : Prop :=
  (∃ g ∈ m.language.terms, g.category = sort ∧ g.label = f.con ∧ simpleParams sort g.params = true ∧
    g.params.length = f.before.length + 1 + f.after.length) ∧
  ∀ x ∈ f.before ++ f.after, Object m.language sort x

def StackTyped (m : Machine) (sort : String) : {i : (Sig m).Kind} → Frames m i → Prop
  | _, .nil => True
  | _, .cons tail f => StackTyped m sort tail ∧ FrameTyped m sort f.1

def Typed (m : Machine) (sort : String) : Node m → Prop
  | .scanning (.eval t ctx) => StackTyped m sort ctx ∧ Object m.language sort t
  | .scanning (.ret v ctx) => StackTyped m sort ctx ∧ Object m.language sort v.1
  | .ready ctx r => StackTyped m sort ctx ∧ Object m.language sort r.1
  | .done v => Object m.language sort v.1

private theorem inserted {m : Machine} {n target sort} (checked : check m n target sort = true)
    (f : Declaration.Slot TermView.ofPattern) (v : Pattern) (frame : FrameTyped m sort f)
    (arg : Object m.language sort v) : Object m.language sort (f.plug v) := by
  obtain ⟨⟨g,member,category,head,simple,len⟩,siblings⟩ := frame
  change Object m.language sort (.apply f.con (f.before ++ v :: f.after))
  rw [←head]
  apply (simple_object_iff m.admitted.valid member category simple (not_bare (check_row checked member category)) _).mpr
  refine ⟨?_,?_⟩
  · simp only [List.length_append,List.length_cons]; omega
  · intro x inside
    rcases List.mem_append.mp inside with left | right
    · exact siblings _ (List.mem_append_left _ left)
    · rcases List.mem_cons.mp right with rfl | rest
      · exact arg
      · exact siblings _ (List.mem_append_right _ rest)

private theorem plug_typed {m : Machine} {n target sort} (checked : check m n target sort = true)
    {i : (Sig m).Kind} (ctx : Frames m i) (ok : StackTyped m sort ctx)
    (t : Pattern) (typed : Object m.language sort t) : Object m.language sort (ctx.plug t) := by
  induction ctx generalizing t with
  | nil => exact typed
  | cons tail frame ih => exact ih ok.1 _ (inserted checked frame.1 t ok.2 typed)

/-- Plugging all suspended frames yields a well-sorted, scope-safe closed
term, even when a value contains an open abstraction body. -/
theorem typed_readback {m : Machine} {n target sort} (checked : check m n target sort = true)
    (q : Node m) (ok : Typed m sort q) : Object m.language sort (Node.readback m q) := by
  cases q with
  | scanning s =>
    cases s with
    | eval t ctx => exact plug_typed checked ctx ok.1 _ ok.2
    | ret v ctx => exact plug_typed checked ctx ok.1 _ ok.2
  | ready ctx r => exact plug_typed checked ctx ok.1 _ ok.2
  | done v => exact ok

private theorem dispatch_typed {m : Machine} {n target sort g} (member : g ∈ m.language.terms)
    (category : g.category = sort) (simple : simpleParams sort g.params = true)
    (checked : rowCheck m n target g sort = true)
    {ctx : Frames m ()} (ctxOK : StackTyped m sort ctx) {d : Decision (Sig m) ()}
    (full : Object m.language sort d.reconstruct) {w : Pattern}
    (actual : renderDecision n m.spec g (stack m n sort ctx) d = some w) :
    ∃ node, dispatched m ctx d = some node ∧ Node.wire m n sort node = w ∧ Typed m sort node := by
  cases d with
  | value v =>
    exact ⟨.scanning (.ret v ctx),rfl,by simpa [renderDecision,category,Node.wire] using actual,ctxOK,full⟩
  | redex r =>
    exact ⟨.ready ctx r,rfl,by simpa [renderDecision,category,Node.wire] using actual,ctxOK,full⟩
  | blocked t => simp [renderDecision] at actual
  | @descend inner t f =>
    cases inner
    by_cases name : f.1.con = g.label
    · have pick := f.2.1
      change (m.spec.order f.1.con)[f.1.index]? = some f.1.before.length at pick
      rw [name] at pick
      have slot := (StrictExecution.slot_spec (StrictExecution.selected_slot (plain_checks checked simple).1 pick).1).2
      change Object m.language sort (.apply f.1.con (f.1.before ++ (show Pattern from t) :: f.1.after)) at full
      rw [name] at full
      obtain ⟨len,all⟩ := (simple_object_iff m.admitted.valid member category simple (not_bare checked) _).mp full
      have frame : FrameTyped m sort f.1 := by
        refine ⟨⟨g,member,category,name.symm,simple,?_⟩,?_⟩
        · rw [List.length_append] at len
          change f.1.before.length + (f.1.after.length + 1) = g.params.length at len
          omega
        · intro x inside
          rcases List.mem_append.mp inside with left | right
          · exact all _ (List.mem_append_left _ left)
          · exact all _ (List.mem_append_right _ (List.mem_cons_of_mem _ right))
      refine ⟨.scanning (.eval t (ctx.cons f)),rfl,?_,⟨ctxOK,frame⟩,all _ (List.mem_append_right _ List.mem_cons_self)⟩
      simpa [renderDecision,name,pick,slot,guard,Except.toOption,Node.wire,stack] using actual
    · simp [renderDecision,name,guard] at actual

/-- At every closed object inspection or licensed return there is exactly
one physical successor, including the final root-return acknowledgement. -/
theorem search_exact {m : Machine} {n target sort} (checked : check m n target sort = true)
    (guestEnv targetEnv : RelationEnv) (s : State (Sig m) ()) (good : Typed m sort (.scanning s)) :
    ∃ next, Local m guestEnv (.scanning s) next ∧ Typed m sort next ∧
      ∀ w, Step targetEnv target (Node.wire m n sort (.scanning s)) w ↔ w = Node.wire m n sort next := by
  cases s with
  | @eval i term ctx =>
    cases i
    obtain ⟨ctxOK,obj⟩ := good
    have nobare : ∀ g ∈ m.language.terms, g.category = sort → ¬UsesBareCollection g :=
      fun g mem cat => not_bare (check_row checked mem cat)
    obtain ⟨g,inTerms,category,xs,rfl,len⟩ := object_head nobare obj
    subst sort
    have chosen := check_row checked inTerms rfl
    cases simple : simpleParams g.category g.params with
    | true =>
      obtain ⟨w,read,fire⟩ := StrictExecution.inspecting (plain_checks chosen simple).1 targetEnv xs len (stack m n g.category ctx)
      have eq : (m.spec.declaration.inspect () (.apply g.label xs)).reconstruct = Pattern.apply g.label xs :=
        m.spec.declaration.inspectAt_reconstruct () (.apply g.label xs) _ rfl
      have whole := (congrArg (Object m.language g.category) eq).mpr obj
      obtain ⟨next,view,wire,ok⟩ := dispatch_typed inTerms rfl simple chosen ctxOK whole read
      exact ⟨next,.search rfl view,ok,fun out => wire ▸ fire out⟩
    | false =>
      obtain ⟨⟨binder,name,ty,params⟩,valued,_,arrow⟩ := binding_checks chosen simple
      have one : xs.length = 1 := by simpa [params] using len
      obtain ⟨arg,rfl⟩ : ∃ arg, xs = [arg] := by
        cases xs with
        | nil => contradiction
        | cons arg rest =>
          cases rest with
          | nil => exact ⟨arg,rfl⟩
          | cons a tail => simp at one
      obtain ⟨display, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff ..).mp
        (typed_arrow_argument m.admitted.valid inTerms params rfl obj.1)
      have canonical := obj.2.1
      simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true] at canonical
      obtain rfl := (lambda_canonical_iff.mp canonical).1
      let term := Pattern.apply g.label [.lambda none body]
      have val : m.spec.declaration.isValue term = true := by
        simp [term,Declaration.isValue,Mettapedia.GSLT.Control.AuthoredEvaluation.Spec.declaration,TermView.ofPattern,valued]
      let v : (Sig m).Value () := ⟨term,val⟩
      have choice : m.spec.declaration.inspect () term = .value v := by
        simp [term,v,Declaration.inspect,Declaration.inspectAt,Mettapedia.GSLT.Control.AuthoredEvaluation.Spec.declaration,
          TermView.ofPattern,valued]
      have tick : (m.strategy guestEnv).searchStep (.eval term ctx) = some (.search (.ret v ctx)) := by
        change some (Configuration.dispatch ctx (m.spec.declaration.inspect () term)) = _
        rw [choice]; rfl
      cases selected : (ControlShape.first (n.eval g.category) g.label).select? target with
      | none => simp [arrowCheck,selected] at arrow
      | some r =>
        have actual : readsArrowValue n g.category g.label r = true := by simpa [arrowCheck,selected] using arrow
        refine ⟨.scanning (.ret v ctx),.search tick rfl,⟨ctxOK,obj⟩,fun w => ?_⟩
        exact ((ControlShape.first (n.eval g.category) g.label).step_iff selected targetEnv [.lambda none body]
          (stack m n g.category ctx) w).trans (read_arrow_fires_iff actual body (stack m n g.category ctx) w)
  | @ret i v ctx =>
    cases ctx with
    | nil =>
      obtain ⟨halt, _⟩ := boundaries checked
      cases selected : (ControlShape.second (n.ret sort) (n.halt sort)).select? target with
      | none => simp [RootExecution.haltChecked,selected] at halt
      | some r =>
        have same : operationalRow r = operationalRow (haltRule n sort) := by
          simpa [RootExecution.haltChecked,selected] using halt
        refine ⟨.done v,.halt v,good.2,fun w => ?_⟩
        exact ((ControlShape.second (n.ret sort) (n.halt sort)).step_iff selected targetEnv [] v.1 w).trans
          ((same_firing same _ _).trans (halt_fires_iff n sort v.1 w))
    | @cons mid inner rest f =>
      cases mid; cases i
      obtain ⟨⟨ctxOK,frame⟩,obj⟩ := good
      obtain ⟨g,inTerms,category,label,simple,length⟩ := frame.1
      subst sort
      have chosen := check_row checked inTerms rfl
      have len : (f.1.before ++ v.1 :: f.1.after).length = g.params.length := by
        simp only [List.length_append,List.length_cons]; omega
      obtain ⟨w,read,fire⟩ := StrictExecution.resuming (plain_checks chosen simple).1 targetEnv f v
        (stack m n g.category rest) label.symm len
      have eq : (m.spec.declaration.resume m.admitted.strategy.wellFormed f v).reconstruct = f.1.plug v.1 :=
        m.spec.declaration.resumeAt_reconstruct m.admitted.strategy.wellFormed f v _ rfl
      have full := (congrArg (Object m.language g.category) eq).mpr (inserted checked f.1 v.1 frame obj)
      obtain ⟨next,view,wire,ok⟩ := dispatch_typed inTerms rfl simple chosen ctxOK full read
      exact ⟨next,.search rfl view,ok,fun out => wire ▸ fire out⟩

end BindingExecution
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
