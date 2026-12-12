module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralRealization

/-! # Representing a physical frame configuration by a source machine state

Pushing a pending child after the physical focus row takes no second wire
step. Returning an unconditional value also accounts for a fused source step.
Normalization makes these two cases explicit.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (whole OperandView)
open BindingExecution (Object)
open Control.StructuralValues (Runs)

inductive Stack (p : Program) where
  | halt (sort : String)
  | more (c : Cursor p) (port : Port c.g) (rest : List (Port c.g)) (atPort : c.pending = port :: rest)
      (outer : Stack p)

def Stack.Fits {p : Program} : Stack p → String → Prop
  | .halt s, sort => s = sort
  | .more c port _ _ outer, sort => port.sort = sort ∧ outer.Fits c.g.category

def Stack.root {p : Program} : Stack p → String
  | .halt s => s
  | .more _ _ _ _ outer => outer.root

def Stack.wire {p : Program} (n : Layout) : Stack p → Pattern
  | .halt s => .apply (n.halt s) []
  | .more c port _ _ outer => c.suspend n port (outer.wire n)

def Stack.frames {p : Program} : Stack p → List (Control.StructuralValues.Frame Control.TermView.ofPattern)
  | .halt _ => []
  | .more c port rest _ outer =>
    ⟨c.g.label,List.ofFn c.args,port.index.val,portIndices rest⟩ :: outer.frames

inductive Node (p : Program) where
  | eval (sort : String) (term : Pattern) (typed : Object p.language sort term) (stack : Stack p) (fit : stack.Fits sort)
  | reduce (c : Cursor p) (end_ : c.pending = []) (active : p.code.fields c.g.label ≠ some [])
      (stack : Stack p) (fit : stack.Fits c.g.category)
  | ret (sort : String) (v : Pattern) (typed : Object p.language sort v) (stack : Stack p) (fit : stack.Fits sort)
  | done_ (sort : String) (v : Pattern)

def Node.root {p : Program} : Node p → String
  | .eval _ _ _ k _ | .reduce _ _ _ k _ | .ret _ _ _ k _ => k.root
  | .done_ s _ => s

def Node.wire {p : Program} (n : Layout) : Node p → Pattern
  | .eval s t _ k _ => .apply (n.eval s) [t,k.wire n]
  | .reduce c _ _ k _ => .apply (n.reduce c.g.category) [.apply c.g.label (List.ofFn c.args),k.wire n]
  | .ret s v _ k _ => .apply (n.ret s) [v,k.wire n]
  | .done_ s v => value n s v

def Node.source {p : Program} : Node p → Control.StructuralValues.State Control.TermView.ofPattern
  | .eval _ t _ k _ => .run (.eval t) k.frames
  | .reduce c _ _ k _ => .run c.job k.frames
  | .ret _ v _ k _ => .ret v k.frames
  | .done_ _ v => .ret v []

theorem settle {p : Program} (n : Layout) (env : Engine.RelationEnv) (point : Point p)
    (k : Stack p) (fit : k.Fits point.sort) :
    ∃ node : Node p, node.root = k.root ∧ node.wire n = point.wire n (k.wire n) ∧
      Runs (p.code.strategy p.language env) (.run point.job k.frames) [] node.source := by
  cases point with
  | input s t typed => exact ⟨.eval s t typed k fit,rfl,rfl,.nil⟩
  | operands c =>
    cases todo : c.pending with
    | nil =>
      by_cases shallow : p.code.fields c.g.label = some []
      · refine ⟨.ret c.g.category _ c.typed k fit,rfl,?_,?_⟩
        · simp [Node.wire,Point.wire,Cursor.wire,Cursor.view,shallow,whole,OperandView.render]
        · simp only [Point.job,Cursor.job,todo,portIndices,List.map_nil,Node.source]
          exact .cons (.data shallow) .nil
      · refine ⟨.reduce c todo shallow k fit,rfl,?_,.nil⟩
        simp [Node.wire,Point.wire,Cursor.wire,Cursor.view,shallow,todo,focus,whole,OperandView.render]
    | cons port rest =>
      have here : port ∈ c.pending := todo ▸ List.mem_cons_self
      let more := Stack.more c port rest todo k
      refine ⟨.eval port.sort (c.args port.index) (c.replaceTyped here).1 more ⟨rfl,fit⟩,rfl,?_,?_⟩
      · exact (c.focused todo n _).symm
      · simp only [Point.job,Cursor.job,todo,portIndices,List.map_cons,Node.source,Stack.frames,more]
        have got : (List.ofFn c.args)[port.index.val]? = some (c.args port.index) := by
          rw [List.getElem?_eq_getElem (by simp)]; simp
        exact .cons (.push got) .nil

theorem done_source {p : Program} (node : Node p) (n : Layout) {sort : String} {v : Pattern}
    (seen : node.wire n = value n sort v) : node.source = .ret v [] := by
  cases node <;> simp [Node.wire,value] at seen
  next => simp [Node.source,seen.2]

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
