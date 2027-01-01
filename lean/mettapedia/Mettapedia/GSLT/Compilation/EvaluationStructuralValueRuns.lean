module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralTransitions
public import Mettapedia.GSLT.Compilation.EvaluationRootSteps

/-! # Exact physical runs for typed recursive values

Every visited value constructor is checked against the rule table once.
The resulting run theorem covers unbounded input depth and arbitrary
continuations. A completed root returns through the public halt row.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (OperandView whole transfer_reading_iff transfer_step_iff
  publish_reading_iff publish_step_iff)
open LanguageDef.WellSorted
open Control.StructuralValues (Value)

def returnCost (c : EvaluationStructuralValues.Code) (t : Pattern) : Nat :=
  match t with
  | .apply head args =>
    match c.fields head with
    | none => 0
    | some [] => 1
    | some (_::_) => 2 + ((c.demand.order head).map fun i =>
        match _h : args[i]? with
        | none => 0
        | some a => returnCost c a + 1).sum
  | _ => 0
termination_by sizeOf t
decreasing_by exact Control.Pattern.size_arg (List.mem_of_getElem? _h)

private theorem cost_deep {c : EvaluationStructuralValues.Code} {h : String} {i rest}
    (decl : c.fields h = some (i :: rest)) (args : List Pattern) :
    returnCost c (.apply h args) = 2 + ((c.demand.order h).map fun j =>
      match args[j]? with | none => 0 | some v => returnCost c v + 1).sum := by
  rw [returnCost,decl]
  apply congrArg (fun ns : List Nat => 2 + ns.sum)
  apply List.map_congr_left
  intro j _
  cases args[j]? <;> rfl

private theorem ports_cost {code : EvaluationStructuralValues.Code} {g : GrammarRule} (as : Fin g.params.length → Pattern)
    {is : List Nat} {ps : List (Port g)} (read : is.mapM (readPort g) = some ps) :
    (is.map fun i => match (List.ofFn as)[i]? with
       | none => 0 | some v => returnCost code v + 1).sum =
    (ps.map (fun p => returnCost code (as p.index) + 1)).sum := by
  apply congrArg List.sum
  have graph := Mettapedia.Data.List.option_mapM_forall₂ (readPort g) is ps read
  clear read
  induction graph with
  | nil => rfl
  | @cons i port is ps ok _ ih =>
    obtain ⟨rfl,_⟩ := port_read ok
    have pos : port.index.val < (List.ofFn as).length := by simp
    have atPort : (List.ofFn as)[port.index.val]? = some (as port.index) := by
      rw [List.getElem?_eq_getElem pos]; simp
    simp only [List.map_cons,ih,List.cons.injEq,and_true]
    rw [atPort]

private theorem walk_reading {mode : Inputs} {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} (env : Engine.RelationEnv)
    (code : EvaluationStructuralValues.Code) (as : Fin g.params.length → Pattern) (k : Pattern)
    (ps : List (Port g)) (j : Nat) (ok : resumes n l g j ps = true)
    (children : ∀ p ∈ ps, ∀ outer,
      Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply (n.eval p.sort) [as p.index,outer])
        (returnCost code (as p.index)) (.apply (n.ret p.sort) [as p.index,outer])) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) ((focus n g j ps).render as k)
      (ps.map (fun p => returnCost code (as p.index) + 1)).sum
      ((whole (n.reduce g.category) g n.forbidden).render as k) := by
  induction ps generalizing j with
  | nil => exact .nil _
  | cons p rest ih =>
    obtain ⟨row,rows⟩ := Bool.and_eq_true_iff.mp ok
    have returned := children p List.mem_cons_self (packFrame n g.label j ((List.ofFn as).eraseIdx p.index.val) k)
    have resume := Forced.one (R := fun a b => ∃ w, Inputs.StepValid mode env l a w b)
      (transfer_reading_iff (mode := mode) row env as k)
    have tail := ih (j+1) rows (fun q h => children q (List.mem_cons_of_mem _ h))
    exact (returned.append resume).append tail

private theorem typed_port {g : GrammarRule} {guest : LanguageDef.Source} {free : FreeTypeContext} {bound args}
    (typed : ArgumentsHaveTypes guest free bound args g.params) {p : Port g} {i} (read : readPort g i = some p) :
    HasType guest free bound (args[p.index.val]'(typed.length_eq.symm ▸ p.index.isLt)) (.base p.sort) := by
  obtain ⟨_,x,atParam⟩ := port_read read
  obtain ⟨arg,ty,atArg,same,_,h⟩ := typed.argument_at atParam
  have eq : TypeExpr.base p.sort = ty := Option.some.inj same
  obtain rfl := eq
  have hi : p.index.val < args.length := by simp [typed.length_eq]
  rw [List.getElem?_eq_getElem hi] at atArg
  rwa [Option.some.inj atArg]

private theorem value_shape {V : Control.TermView} {r : Control.StructuralValues.Rules V} {t : V.Term}
    (val : Value r t) : ∃ head args, t = V.build head args := by
  cases val
  exact ⟨_,_,rfl⟩

theorem value_run_reading {mode : Inputs} {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv)
    {root : String} (checked : check p n l root = true) {t : Pattern}
    (value : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound sort} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) (outer : Pattern) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply (n.eval sort) [t,outer])
      (returnCost p.code t) (.apply (n.ret sort) [t,outer]) := by
  obtain ⟨head,args,shape⟩ := value_shape value
  change t = .apply head args at shape
  subst t
  obtain ⟨fs,declared,childValues⟩ := (Control.StructuralValues.value_build p.code.fields head args).mp value
  obtain ⟨g,member,rfl,_,same,types⟩ := hasType_apply_inversion typed
  obtain rfl := TypeExpr.base.inj same
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 g member
  change p.code.fields g.label = some fs at declared
  cases fs with
  | nil =>
    simp only [checkRow,declared] at row
    rw [returnCost,declared]
    exact shallow_only_reading (mode := mode) row env types canonical outer
  | cons first more =>
    simp only [checkRow,declared] at row
    cases read : (p.code.demand.order g.label).mapM (readPort g) with
    | none => simp [read] at row
    | some ps =>
      obtain ⟨⟨enter,stages⟩,exit_⟩ := (by simpa [read,Bool.and_eq_true] using row :
        (entry n l g ps = true ∧ resumes n l g 0 ps = true) ∧ exitRow n l g = true)
      let as (i : Fin g.params.length) := args[i.val]'(types.length_eq.symm ▸ i.isLt)
      have original : List.ofFn as = args := List.ext_getElem (by simp [types.length_eq]) (fun i a b => by simp [as])
      have children port (inPs : port ∈ ps) (k : Pattern) :
          Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply (n.eval port.sort) [as port.index,k])
            (returnCost p.code (as port.index)) (.apply (n.ret port.sort) [as port.index,k]) := by
        obtain ⟨i,inOrder,located⟩ := Mettapedia.Data.List.option_mapM_origin _ _ _ read _ inPs
        obtain ⟨rfl,_⟩ := port_read located
        have need := (coherent p.agreement p.language env g.label _ declared port.index.val).mpr inOrder
        obtain ⟨v,got,val⟩ := childValues port.index.val need
        have hi : port.index.val < args.length := by simp [types.length_eq]
        rw [List.getElem?_eq_getElem hi] at got
        obtain rfl := Option.some.inj got
        exact value_run_reading (mode := mode) env checked val (typed_port types located)
          ((Pattern.hasCanonicalBinderMetadataList_eq_true_iff args).mp canonical _ (List.getElem_mem ..)) k
      have start := Forced.one (R := fun a b => ∃ w, Inputs.StepValid mode env l a w b)
        (transfer_reading_iff (mode := mode) enter env as outer)
      have path := (start.append (walk_reading (mode := mode) env p.code as outer ps 0 stages children)).append
        (exit_only_reading (mode := mode) exit_ env as outer)
      have cost := ports_cost (code := p.code) as read
      rw [original] at cost
      simp only [whole,OperandView.render,original] at path
      rw [cost_deep declared,cost]
      have count (x : Nat) : 2 + x = 1 + x + 1 := by omega
      rw [count]; exact path

termination_by sizeOf t
decreasing_by
  subst_vars
  exact Control.Pattern.size_arg (List.getElem_mem ..)

theorem value_run {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv) {root : String}
    (checked : check p n l root = true) {t : Pattern} (value : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound sort} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) (outer : Pattern) :
    Forced (Step env l) (.apply (n.eval sort) [t,outer]) (returnCost p.code t) (.apply (n.ret sort) [t,outer]) :=
  value_run_reading (mode := .schematic) env checked value typed canonical outer

/-- Only the original input can be published after loading a typed value with canonical binder metadata.
Every physical successor on the way to publication is forced. -/
theorem loaded_value_reading {mode : Inputs} {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv)
    {sort : String} (checked : check p n l sort = true) {t : Pattern}
    (value : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) :
    Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (load n sort t) (returnCost p.code t + 1)
      (EvaluationMachineLowering.value n sort t) := by
  have halt := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  exact (value_run_reading (mode := mode) env checked value typed canonical (.apply (n.halt sort) [])).append
    (Forced.one (R := fun a b => ∃ w, Inputs.StepValid mode env l a w b)
      (fun u => publish_reading_iff (mode := mode) halt env t u))

theorem loaded_value {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv) {sort : String}
    (checked : check p n l sort = true) {t : Pattern} (value : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) :
    Forced (Step env l) (load n sort t) (returnCost p.code t + 1) (EvaluationMachineLowering.value n sort t) :=
  loaded_value_reading (mode := .schematic) env checked value typed canonical

theorem published_iff_reading {mode : Inputs} {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv)
    {sort : String} (checked : check p n l sort = true) {t : Pattern}
    (val : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) (u : Pattern) :
    Relation.ReflTransGen (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (load n sort t) (value n sort u) ↔
      u = t := by
  have path := loaded_value_reading (mode := mode) env checked val typed canonical
  have terminal := (Bool.and_eq_true_iff.mp checked).2
  constructor
  · intro run
    have eq := path.terminal_unique run (RootExecution.no_done_reading (i := mode) terminal env u)
      (RootExecution.no_done_reading (i := mode) terminal env t)
    simpa [EvaluationMachineLowering.value] using eq
  · rintro rfl; exact path.reachable

theorem published_iff {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv) {sort : String}
    (checked : check p n l sort = true) {t : Pattern} (val : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) (u : Pattern) :
    Relation.ReflTransGen (Step env l) (load n sort t) (value n sort u) ↔ u = t :=
  published_iff_reading (mode := .schematic) env checked val typed canonical u

theorem published_iff_fixed {p : Program} {n : Layout} {l : LanguageDef.Source} (env : Engine.RelationEnv) {sort : String}
    (checked : check p n l sort = true) {t : Pattern} (val : Value (V := Control.TermView.ofPattern) p.code.fields t)
    {free : FreeTypeContext} {bound} (typed : HasType p.language free bound t (.base sort))
    (canonical : t.hasCanonicalBinderMetadata = true) (u : Pattern) :
    Relation.ReflTransGen (Fixed.Step env l) (load n sort t) (value n sort u) ↔ u = t :=
  published_iff_reading (mode := .literal) env checked val typed canonical u

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
