module

public import Mettapedia.GSLT.Compilation.EvaluationSortedFrames

/-! # Traversal and resumption at the sort of the focus

On entry, a frame remembers an enclosing, well-typed constructor. Returning
a value checks the selected parameter, rebuilds that constructor, and either
enters the next operand at its own sort or contracts at the result sort.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.Machines.Refocusing (State Context Configuration Decision)
open LanguageDef.WellSorted
open BindingExecution (Object)
open StrictExecution (Node Frames Sig Local stack dispatched)
open Administration

/-- The observations needed while inspecting and resuming. Matching a
guest contraction is checked at the subsequent reduction state. -/
structure TraversalLaws (m : Machine) (n : Layout) (target : LanguageDef.Source) (root : String) : Prop where
  head : ∀ g ∈ m.language.terms, ¬UsesBareCollection g
  operands : ∀ g ∈ m.language.terms, ordinaryParams g = true → traversalChecks m n target g g.category = true
  abstraction : ∀ g ∈ m.language.terms, ordinaryParams g = false →
    (∃ b name ty, g.params = [.abstractionNamed b name ty]) ∧ m.spec.order g.label = [] ∧
    ∀ (env : RelationEnv) (body k out : Pattern),
      let term := Pattern.apply g.label [.lambda none body]
      Step env target (.apply (n.eval g.category) [term,k]) out ↔
        out = .apply (if g.label ∈ m.spec.values then n.ret g.category else n.reduce g.category) [term,k]
  halt : RootExecution.haltChecked n target root = true

theorem TraversalLaws.of_check {m : Machine} {n target root} (checked : check m n target root = true) :
    TraversalLaws m n target root := by
  refine ⟨fun g mem => ordinaryHead (checkedRow checked mem),fun g mem p => (ordinary (checkedRow checked mem) p).1,
    ?_,(boundaries checked).1⟩
  intro g mem params
  obtain ⟨field,value,lazy,arrow⟩ := binding (checkedRow checked mem) params
  refine ⟨field,lazy,?_⟩
  intro env body k out
  cases sel : (ControlShape.first (n.eval g.category) g.label).select? target with
  | none => simp [BindingExecution.arrowCheck,sel] at arrow
  | some r =>
    have actual : readsArrowValue n g.category g.label r = true := by simpa [BindingExecution.arrowCheck,sel] using arrow
    simpa [value,ControlShape.input] using (((ControlShape.first (n.eval g.category) g.label).step_iff sel env [.lambda none body] k out).trans
      (read_arrow_fires_iff actual body k out))

private theorem restore {m : Machine} {n target root} (checked : TraversalLaws m n target root)
    {i j : (Sig m).Kind} (tail : Frames m i) (f : (Sig m).Frame i j)
    (saved : FrameTyped m (holeSort m root tail) f.1) {v : Pattern}
    (returned : Object m.language (holeSort m root (tail.cons f)) v) :
    Object m.language (holeSort m root tail) (f.1.plug v) := by
  obtain ⟨g,mem,cat,head,plain,x,original⟩ := saved
  have pick := f.2.1
  change (m.spec.order f.1.con)[f.1.index]? = some f.1.before.length at pick
  rw [head] at pick
  have got := (StrictExecution.selected_slot_for (checked.operands g mem plain) pick).1
  rw [←cat] at original ⊢
  rw [hole_cons root tail f mem head] at returned
  exact (split_at mem head _ got original).2 _ returned

private theorem plug_typed {m : Machine} {n target root} (checked : TraversalLaws m n target root)
    {i : (Sig m).Kind} (ctx : Frames m i) (ok : StackTyped m root ctx)
    (t : Pattern) (typed : Object m.language (holeSort m root ctx) t) : Object m.language root (ctx.plug t) := by
  induction ctx generalizing t with
  | nil => exact typed
  | cons tail frame ih => exact ih ok.1 _ (restore checked tail frame ok.2 typed)

theorem typed_readback_of_traversal {m : Machine} {n target root} (checked : TraversalLaws m n target root)
    (q : Node m) (ok : Typed m root q) : Object m.language root (Node.readback m q) := by
  cases q with
  | scanning s =>
    cases s with
    | eval t ctx => exact plug_typed checked ctx ok.1 _ ok.2
    | ret v ctx => exact plug_typed checked ctx ok.1 _ ok.2
  | ready ctx r => exact plug_typed checked ctx ok.1 _ ok.2
  | done v => exact ok

private theorem dispatch_typed {m : Machine} {n target root g} (member : g ∈ m.language.terms)
    (plain : ordinaryParams g = true) (checked : traversalChecks m n target g g.category = true) {ctx : Frames m ()}
    (category : g.category = holeSort m root ctx) (ctxOK : StackTyped m root ctx) {d : Decision (Sig m) ()}
    (full : Object m.language g.category d.reconstruct) {w : Pattern}
    (actual : renderDecision n m.spec g (stack m n root ctx) d = some w) :
    ∃ node, dispatched m ctx d = some node ∧ wire m n root node = w ∧ Typed m root node := by
  cases d with
  | value v =>
    exact ⟨.scanning (.ret v ctx),rfl,by simpa [renderDecision,category,wire] using actual,ctxOK,category ▸ full⟩
  | redex r =>
    exact ⟨.ready ctx r,rfl,by simpa [renderDecision,category,wire] using actual,ctxOK,category ▸ full⟩
  | blocked t => simp [renderDecision] at actual
  | @descend inner t f =>
    cases inner
    by_cases name : f.1.con = g.label
    · have pick := f.2.1
      change (m.spec.order f.1.con)[f.1.index]? = some f.1.before.length at pick
      rw [name] at pick
      have slot := (StrictExecution.selected_slot_for checked pick).1
      have read := (StrictExecution.slot_spec slot).2
      have child := (split_at member name _ slot full).1
      have frame : FrameTyped m (holeSort m root ctx) f.1 := ⟨g,member,category,name,plain,t,category ▸ full⟩
      have sortEq := hole_cons root ctx f member name
      refine ⟨.scanning (.eval t (ctx.cons f)),rfl,?_,⟨ctxOK,frame⟩,sortEq.symm ▸ child⟩
      simpa [renderDecision,name,pick,read,guard,Except.toOption,wire,stack,sortEq] using actual
    · simp [renderDecision,name,guard] at actual

/-- Every checked inspection and resumption has precisely its corresponding
physical successor on the public target's ordered control rows. -/
theorem search_of_traversal {m : Machine} {n target root} (checked : TraversalLaws m n target root)
    (env targetEnv : RelationEnv) (s : State (Sig m) ()) (good : Typed m root (.scanning s)) :
    ∃ next, Local m env (.scanning s) next ∧ Typed m root next ∧
      ∀ w, Step targetEnv target (wire m n root (.scanning s)) w ↔ w = wire m n root next := by
  cases s with
  | @eval i term ctx =>
    cases i
    obtain ⟨ctxOK,obj⟩ := good
    have nobare : ∀ g ∈ m.language.terms, g.category = holeSort m root ctx → ¬UsesBareCollection g :=
      fun g mem _ => checked.head g mem
    obtain ⟨g,mem,cat,xs,rfl,len⟩ := BindingExecution.object_head nobare obj
    rw [←cat] at obj
    cases params : ordinaryParams g with
    | true =>
      obtain ⟨w,read,fire⟩ := StrictExecution.inspectingFor (argumentSort g) (checked.operands g mem params)
        targetEnv xs len (stack m n root ctx)
      have eq : (m.spec.declaration.inspect () (.apply g.label xs)).reconstruct = Pattern.apply g.label xs :=
        m.spec.declaration.inspectAt_reconstruct () (.apply g.label xs) _ rfl
      obtain ⟨next,view,atWire,ok⟩ := dispatch_typed mem params (checked.operands g mem params) cat ctxOK
        ((congrArg (Object m.language g.category) eq).mpr obj) read
      refine ⟨next,.search rfl view,ok,fun out => ?_⟩
      rw [atWire]
      simpa only [wire,←cat] using fire out
    | false =>
      obtain ⟨⟨binder,name,ty,ps⟩,lazy,law⟩ := checked.abstraction g mem params
      obtain ⟨arg,rfl⟩ : ∃ arg, xs = [arg] := by
        have one : xs.length = 1 := by simpa [ps] using len
        cases xs with
        | nil => contradiction
        | cons arg rest => cases rest <;> simp_all
      obtain ⟨display, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff ..).mp
        (typed_arrow_argument m.admitted.valid mem ps rfl obj.1)
      have canonical := obj.2.1
      simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList, Bool.and_true] at canonical
      obtain rfl := (lambda_canonical_iff.mp canonical).1
      let term := Pattern.apply g.label [.lambda none body]
      by_cases valued : g.label ∈ m.spec.values
      · have val : m.spec.declaration.isValue term = true := by
          simp [term,Declaration.isValue,Control.AuthoredEvaluation.Spec.declaration,TermView.ofPattern,valued]
        let v : (Sig m).Value () := ⟨term,val⟩
        have choice : m.spec.declaration.inspect () term = .value v := by
          simp [term,v,Declaration.inspect,Declaration.inspectAt,Control.AuthoredEvaluation.Spec.declaration,TermView.ofPattern,valued]
        have tick : (m.strategy env).searchStep (.eval term ctx) = some (.search (.ret v ctx)) := by
          change some (Configuration.dispatch ctx (m.spec.declaration.inspect () term)) = _
          rw [choice]; rfl
        refine ⟨.scanning (.ret v ctx),.search tick rfl,⟨ctxOK,cat ▸ obj⟩,fun w => ?_⟩
        simpa [wire,←cat,v,term,valued] using law targetEnv body (stack m n root ctx) w
      · have nv : m.spec.declaration.isValue term = false := by
          simp [term,Declaration.isValue,Control.AuthoredEvaluation.Spec.declaration,TermView.ofPattern,valued]
        have ready : m.spec.declaration.Ready term := Declaration.ready_of_lazy (V := TermView.ofPattern)
          (t := term) (c := g.label) (args := [.lambda none body]) rfl lazy
        let red : (Sig m).Redex () := ⟨term,ready,nv⟩
        have choice : m.spec.declaration.inspect () term = .redex red := by
          simp [term,red,Declaration.inspect,Declaration.inspectAt,Control.AuthoredEvaluation.Spec.declaration,
            TermView.ofPattern,valued]
          split <;> simp_all
        have tick : (m.strategy env).searchStep (.eval term ctx) = some (.focus ctx red) := by
          change some (Configuration.dispatch ctx (m.spec.declaration.inspect () term)) = _
          rw [choice]; rfl
        refine ⟨.ready ctx red,.search tick rfl,⟨ctxOK,cat ▸ obj⟩,fun w => ?_⟩
        simpa [wire,←cat,red,term,valued] using law targetEnv body (stack m n root ctx) w
  | @ret i v ctx =>
    cases ctx with
    | nil =>
      have halt := checked.halt
      cases sel : (ControlShape.second (n.ret root) (n.halt root)).select? target with
      | none => simp [RootExecution.haltChecked,sel] at halt
      | some r =>
        have same : operationalRow r = operationalRow (haltRule n root) := by simpa [RootExecution.haltChecked,sel] using halt
        refine ⟨.done v,.halt v,good.2,fun w => ?_⟩
        exact ((ControlShape.second (n.ret root) (n.halt root)).step_iff sel targetEnv [] v.1 w).trans
          ((same_firing same _ _).trans (halt_fires_iff n root v.1 w))
    | @cons mid inner rest f =>
      cases mid; cases i
      obtain ⟨⟨ctxOK,frame⟩,obj⟩ := good
      have whole := restore checked rest f frame obj
      obtain ⟨g,mem,cat,head,plain,_,_⟩ := frame
      have shape := (BindingExecution.object_head (fun g mem _ => checked.head g mem) whole)
      obtain ⟨other,declaration,_,xs,same,len⟩ := shape
      change Pattern.apply f.1.con (f.1.before ++ v.1 :: f.1.after) = .apply other.label xs at same
      obtain ⟨label,rfl⟩ := Pattern.apply.inj same
      have equal := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil m.language m.admitted.valid)
        mem declaration (head.symm.trans label)
      subst other
      obtain ⟨w,read,fire⟩ := StrictExecution.resumingFor (argumentSort g) (checked.operands g mem plain) targetEnv
        f v (stack m n root rest) head len
      have eq : (m.spec.declaration.resume m.admitted.strategy.wellFormed f v).reconstruct = f.1.plug v.1 :=
        m.spec.declaration.resumeAt_reconstruct m.admitted.strategy.wellFormed f v _ rfl
      rw [←cat] at whole
      obtain ⟨next,view,atWire,ok⟩ := dispatch_typed mem plain (checked.operands g mem plain) cat ctxOK ((congrArg (Object m.language g.category) eq).mpr whole) read
      refine ⟨next,.search rfl view,ok,fun out => ?_⟩
      rw [atWire]
      simpa only [wire,stack,hole_cons root rest f mem head] using fire out

theorem typed_readback {m : Machine} {n target root} (checked : check m n target root = true)
    (q : Node m) (ok : Typed m root q) : Object m.language root (Node.readback m q) :=
  typed_readback_of_traversal (.of_check checked) q ok

theorem search_exact {m : Machine} {n target root} (checked : check m n target root = true)
    (env targetEnv : RelationEnv) (s : State (Sig m) ()) (good : Typed m root (.scanning s)) :
    ∃ next, Local m env (.scanning s) next ∧ Typed m root next ∧
      ∀ w, Step targetEnv target (wire m n root (.scanning s)) w ↔ w = wire m n root next :=
  search_of_traversal (.of_check checked) env targetEnv s good

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
