module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralCursors

/-! # Entering, suspending and resuming a typed structural evaluation

Resumption accepts a different value in the hole. The stored siblings and
outer continuation survive the child's computation at its own sort.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (whole OperandView transfer_reading_iff transfer_step_iff)
open BindingExecution (Object)
open LanguageDef.WellSorted

theorem Cursor.arguments {p : Program} (c : Cursor p) :
    ArgumentsHaveTypes p.language FreeTypeContext.empty [] (List.ofFn c.args) c.g.params := by
  obtain ⟨g,found,label,_,_,args⟩ := hasType_apply_inversion c.typed.1
  obtain eq := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil p.language p.source.1)
    c.declared found label
  exact eq.symm ▸ args

theorem enterCursor_reading {mode : Inputs} {p : Program} {n : Layout} {l : LanguageDef.Source} (ok : executionCheck p n l = true)
    (env : Engine.RelationEnv) {label args sort} (typed : Object p.language sort (.apply label args)) (k : Pattern) :
    ∃ c : Cursor p, c.job = .fields label args (p.code.demand.order label) ∧ c.g.category = sort ∧
      Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply (n.eval sort) [.apply label args,k]) 1 (c.wire n k) := by
  obtain ⟨g,member,rfl,_,same,types⟩ := hasType_apply_inversion typed.1
  obtain rfl := TypeExpr.base.inj same
  have row := List.all_eq_true.mp ok g member
  cases read : (p.code.demand.order g.label).mapM (readPort g) with
  | none => simp [executionRow,read] at row
  | some ports =>
    let as (i : Fin g.params.length) := args[i.val]'(types.length_eq.symm ▸ i.isLt)
    have original : List.ofFn as = args := List.ext_getElem (by simp [types.length_eq]) (fun i a b => by simp [as])
    let c : Cursor p := ⟨g,member,as,original.symm ▸ typed,[],ports,read⟩
    have order : portIndices ports = p.code.demand.order g.label := c.allIndices
    refine ⟨c,?_,rfl,?_⟩
    · simp [c,Cursor.job,original,order]
    have entryOK : entryAction n l p.code g ports = true := (c.checked ok).1
    by_cases plain : p.code.fields g.label = some []
    · simp [entryAction,plain] at entryOK
      simpa [c,Cursor.wire,Cursor.view,plain,whole,OperandView.render,original] using
        shallow_only_reading (mode := mode) entryOK env types typed.2.1 k
    · cases ports with
      | nil =>
        simp only [entryAction,plain,↓reduceIte] at entryOK
        simpa [c,Cursor.wire,Cursor.view,plain,focus,whole,OperandView.render,original] using
          whole_only_reading (mode := mode) entryOK env types typed.2.1 k
      | cons port rest =>
        simp only [entryAction,plain,↓reduceIte] at entryOK
        simpa [c,Cursor.wire,Cursor.view,plain,whole,OperandView.render,original] using
          Forced.one (R := fun a b => ∃ w, Inputs.StepValid mode env l a w b)
            (transfer_reading_iff (mode := mode) entryOK env as k)

theorem enterCursor {p : Program} {n : Layout} {l : LanguageDef.Source} (ok : executionCheck p n l = true)
    (env : Engine.RelationEnv) {label args sort} (typed : Object p.language sort (.apply label args)) (k : Pattern) :
    ∃ c : Cursor p, c.job = .fields label args (p.code.demand.order label) ∧ c.g.category = sort ∧
      Forced (Step env l) (.apply (n.eval sort) [.apply label args,k]) 1 (c.wire n k) :=
  enterCursor_reading (mode := .schematic) ok env typed k

def Cursor.suspend {p : Program} (c : Cursor p) (n : Layout) (port : Port c.g) (k : Pattern) :=
  packFrame n c.g.label c.before.length ((List.ofFn c.args).eraseIdx port.index.val) k

theorem Cursor.focused {p : Program} (c : Cursor p) {port rest} (todo : c.pending = port :: rest)
    (n : Layout) (k : Pattern) : c.wire n k = .apply (n.eval port.sort) [c.args port.index,c.suspend n port k] := by
  have active := c.notShallow (port := port) (todo ▸ List.mem_cons_self)
  simp [Cursor.wire,Cursor.view,active,todo,focus,child,OperandView.render,Cursor.suspend,packFrame]

theorem Cursor.advance_reading {mode : Inputs} {p : Program} {n : Layout} {l : LanguageDef.Source} (ok : executionCheck p n l = true)
    (env : Engine.RelationEnv) (c : Cursor p) {port rest} (todo : c.pending = port :: rest)
    {u : Pattern} (typed : Object p.language port.sort u) (k : Pattern) :
    ∃ d : Cursor p, d.job = .fields c.g.label ((List.ofFn c.args).set port.index.val u) (portIndices rest) ∧
      d.g.category = c.g.category ∧
      Forced (fun a b => ∃ w, Inputs.StepValid mode env l a w b) (.apply (n.ret port.sort) [u,c.suspend n port k]) 1 (d.wire n k) := by
  have present : port ∈ c.pending := todo ▸ List.mem_cons_self
  have active := c.notShallow present
  let d : Cursor p := ⟨c.g,c.declared,replaced c.args port u,(c.replaceTyped present).2 u typed,
    c.before ++ [port],rest,by simpa [todo,List.append_assoc] using c.order⟩
  refine ⟨d,?_,rfl,?_⟩
  · simp [Cursor.job,d,replaced_args]
  have resumesOK := c.resumeChecked ok
  rw [todo] at resumesOK
  have row := (Bool.and_eq_true_iff.mp resumesOK).1
  have physical := Forced.one (R := fun a b => ∃ w, Inputs.StepValid mode env l a w b)
    (transfer_reading_iff (mode := mode) row env d.args k)
  change Forced _ ((child n c.g c.before.length port n.ret).render (replaced c.args port u) k) 1
    ((focus n c.g (c.before.length+1) rest).render (replaced c.args port u) k) at physical
  have first : (child n c.g c.before.length port n.ret).render (replaced c.args port u) k =
      .apply (n.ret port.sort) [u,c.suspend n port k] := by
    simp only [child,OperandView.render,Cursor.suspend,packFrame,same_siblings]
    simp [replaced]
  rw [first] at physical
  simpa [Cursor.wire,Cursor.view,d,active] using physical

theorem Cursor.advance {p : Program} {n : Layout} {l : LanguageDef.Source} (ok : executionCheck p n l = true)
    (env : Engine.RelationEnv) (c : Cursor p) {port rest} (todo : c.pending = port :: rest)
    {u : Pattern} (typed : Object p.language port.sort u) (k : Pattern) :
    ∃ d : Cursor p, d.job = .fields c.g.label ((List.ofFn c.args).set port.index.val u) (portIndices rest) ∧
      d.g.category = c.g.category ∧ Forced (Step env l) (.apply (n.ret port.sort) [u,c.suspend n port k]) 1 (d.wire n k) :=
  c.advance_reading (mode := .schematic) ok env todo typed k

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
