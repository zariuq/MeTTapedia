module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValueRuns
public import Mettapedia.GSLT.Compilation.EvaluationSortedFrames

/-! # Typed operand cursors on the emitted physical frame stack -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (OperandView whole transfer transfer_step_iff)
open BindingExecution (Object)
open LanguageDef.WellSorted

/-- Check the entry and every resume. For data the final reduction state
returns. For a computation it runs the corresponding guest rule inventory. -/
def entryAction (n : Layout) (l : LanguageDef.Source) (code : EvaluationStructuralValues.Code) (g : GrammarRule)
    (ps : List (Port g)) :=
  if code.fields g.label = some [] then shallow n l g
  else match ps with
    | [] => wholeMove n l g (n.eval g.category) (n.reduce g.category)
    | _ :: _ => entry n l g ps

def executionRow (n : Layout) (l : LanguageDef.Source) (p : Program) (g : GrammarRule) :=
  ((p.code.demand.order g.label).mapM (readPort g)).any fun ps =>
    entryAction n l p.code g ps && resumes n l g 0 ps &&
      match p.code.fields g.label with
      | none => ScopedContraction.table n p.language l g.category g.label
      | some [] => true
      | some (_::_) => exitRow n l g

def executionCheck (p : Program) (n : Layout) (l : LanguageDef.Source) :=
  p.language.terms.all (executionRow n l p)

def portIndices {g : GrammarRule} (ps : List (Port g)) := ps.map (fun p => p.index.val)

structure Cursor (p : Program) where
  g : GrammarRule
  declared : g ∈ p.language.terms
  args : Fin g.params.length → Pattern
  typed : Object p.language g.category (.apply g.label (List.ofFn args))
  before : List (Port g)
  pending : List (Port g)
  order : (p.code.demand.order g.label).mapM (readPort g) = some (before ++ pending)

def Cursor.job {p : Program} (c : Cursor p) : Control.StructuralValues.Job Control.TermView.ofPattern :=
  .fields c.g.label (List.ofFn c.args) (portIndices c.pending)

def Cursor.view {p : Program} (c : Cursor p) (n : Layout) : View n c.g :=
  if p.code.fields c.g.label = some [] then whole (n.ret c.g.category) c.g n.forbidden
  else focus n c.g c.before.length c.pending

def Cursor.wire {p : Program} (c : Cursor p) (n : Layout) (k : Pattern) := (c.view n).render c.args k

theorem Cursor.allIndices {p : Program} (c : Cursor p) :
    portIndices (c.before ++ c.pending) = p.code.demand.order c.g.label := by
  have xs := Mettapedia.Data.List.option_mapM_projection (readPort c.g) _ _ id (fun port => port.index.val)
    c.order (fun i port ok => (port_read ok).1)
  simpa [portIndices] using xs

theorem Cursor.checked {p : Program} {n : Layout} {l : LanguageDef.Source} (c : Cursor p)
    (ok : executionCheck p n l = true) :
    entryAction n l p.code c.g (c.before ++ c.pending) = true ∧
    resumes n l c.g 0 (c.before ++ c.pending) = true ∧
    (match p.code.fields c.g.label with
     | none => ScopedContraction.table n p.language l c.g.category c.g.label
     | some [] => true | some (_::_) => exitRow n l c.g) = true := by
  have got := List.all_eq_true.mp ok c.g c.declared
  simpa [executionRow,c.order,Bool.and_eq_true,and_assoc] using got

private theorem resumes_drop {n : Layout} {l : LanguageDef.Source} {g : GrammarRule} (prefix_ rest : List (Port g))
    (j : Nat) (all : resumes n l g j (prefix_ ++ rest) = true) : resumes n l g (j+prefix_.length) rest = true := by
  induction prefix_ generalizing j with
  | nil => simpa using all
  | cons a xs ih =>
    have later := (Bool.and_eq_true_iff.mp all).2
    rw [show j + (a :: xs).length = (j+1) + xs.length by simp only [List.length_cons]; omega]
    exact ih (j+1) later

theorem Cursor.resumeChecked {p : Program} {n : Layout} {l : LanguageDef.Source} (c : Cursor p)
    (ok : executionCheck p n l = true) : resumes n l c.g c.before.length c.pending = true := by
  simpa using resumes_drop c.before c.pending 0 (c.checked ok).2.1

theorem Cursor.portAt {p : Program} (c : Cursor p) {port : Port c.g} (here : port ∈ c.pending) :
    ∃ x, c.g.params[port.index.val]? = some (.simple x (.base port.sort)) := by
  obtain ⟨i,_,read⟩ := Mettapedia.Data.List.option_mapM_origin _ _ _ c.order _ (List.mem_append_right _ here)
  exact (port_read read).2

theorem Cursor.notShallow {p : Program} (c : Cursor p) {port : Port c.g} (here : port ∈ c.pending) :
    p.code.fields c.g.label ≠ some [] := by
  intro plain
  have mem : port.index.val ∈ portIndices (c.before ++ c.pending) :=
    List.mem_map.mpr ⟨port,List.mem_append_right _ here,rfl⟩
  rw [c.allIndices] at mem
  exact List.not_mem_nil ((coherent p.agreement p.language Engine.RelationEnv.empty c.g.label [] plain port.index.val).mpr mem)

def replaced {g : GrammarRule} (args : Fin g.params.length → Pattern) (port : Port g) (v : Pattern) :=
  Function.update args port.index v

theorem replaced_args {g : GrammarRule} (args : Fin g.params.length → Pattern) (port : Port g) (v : Pattern) :
    List.ofFn (replaced args port v) = (List.ofFn args).set port.index.val v := by
  apply List.ext_getElem (by simp)
  intro i left right
  have hi : i < g.params.length := by simpa using left
  by_cases same : i = port.index.val
  · subst i; simp [replaced]
  · have ne : (⟨i,hi⟩ : Fin g.params.length) ≠ port.index := fun eq => same (congrArg Fin.val eq)
    simp [replaced,ne,Ne.symm same]

theorem same_siblings {g : GrammarRule} (args : Fin g.params.length → Pattern) (port : Port g) (v : Pattern) :
    (List.ofFn (replaced args port v)).eraseIdx port.index.val = (List.ofFn args).eraseIdx port.index.val := by
  rw [replaced_args]
  exact List.eraseIdx_set_eq

theorem Cursor.replaceTyped {p : Program} (c : Cursor p) {port : Port c.g} (here : port ∈ c.pending) :
    Object p.language port.sort (c.args port.index) ∧ ∀ v, Object p.language port.sort v →
      Object p.language c.g.category (.apply c.g.label (List.ofFn (replaced c.args port v))) := by
  obtain ⟨x,found⟩ := c.portAt here
  let xs := List.ofFn c.args
  let i := port.index.val
  have hi : i < xs.length := by simp [i,xs]
  let f : Control.Declaration.Slot Control.TermView.ofPattern :=
    ⟨c.g.label,0,xs.take i,xs.drop (i+1)⟩
  have width : f.before.length = i := by simp [f,Nat.le_of_lt hi]
  have atSlot : StrictExecution.slotCheck c.g port.sort f.before.length = true := by
    simp only [StrictExecution.slotCheck,width]
    dsimp only [i]; rw [found]; simp
  have plug (v : Pattern) : f.plug v = .apply c.g.label (xs.set i v) := by
    simp [Control.Declaration.Slot.plug,f,List.set_eq_take_append_cons_drop,hi,Control.TermView.ofPattern]
  have original : f.plug (c.args port.index) = .apply c.g.label xs := by
    have at_ : xs[i] = c.args port.index := by simp [xs,i]
    rw [plug,← at_,List.set_getElem_self hi]
  have split := SortedExecution.split_at_language p.source.1 c.declared (f := f) rfl port.sort atSlot (original.symm ▸ c.typed)
  refine ⟨split.1,fun v typed => ?_⟩
  rw [replaced_args]; exact plug v ▸ split.2 v typed

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
