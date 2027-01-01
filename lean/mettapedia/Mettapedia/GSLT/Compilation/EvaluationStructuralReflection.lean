module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralRepresentation

/-! # Readback of every physical successor and finite publication

The invariant starts at the loaded term. Each checked physical step gives
a typed successor and a finite sequence of source-machine steps. This
includes the final halt, which only publishes the current return.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open Administration (publish_reading_iff)
open BindingExecution (Object)
open LanguageDef.WellSorted
open Control.StructuralValues (Runs Evaluates)

def runCheck (p : Program) (n : Layout) (l : LanguageDef.Source) (root : String) :=
  executionCheck p n l && p.language.terms.all (fun g => !usesBareCollection? g) &&
    Administration.publishes n l root && RootExecution.finishedChecked n l root

private theorem next_node {p : Program} {n : Layout} {l : LanguageDef.Source} {guest target : Engine.RelationEnv}
    {root : String} (checked : runCheck p n l root = true) (preserves : Preserves p guest)
    (node : Node p) (atRoot : node.root = root) {out : Pattern} (edge : Fixed.Step target l (node.wire n) out) :
    ∃ (next : Node p) (w : List Witness), next.root = root ∧ next.wire n = out ∧
      Runs (p.code.strategy p.language guest) node.source w next.source := by
  obtain ⟨⟨⟨ok,heads⟩,halt⟩,terminal⟩ := (by simpa only [runCheck,Bool.and_eq_true] using checked :
    ((executionCheck p n l = true ∧ _) ∧ _) ∧ _)
  cases node with
  | eval sort t typed stack fits =>
    obtain ⟨g,_,cat,args,rfl,_⟩ := BindingExecution.object_head (fun g h _ bad => by
      have valid := List.all_eq_true.mp heads g h
      simp [(usesBareCollection?_eq_true_iff _).mpr bad] at valid) typed
    obtain ⟨c,pos,same,transition⟩ := enterCursor_reading (mode := .literal) ok target typed (stack.wire n)
    have fit : stack.Fits c.g.category := same.symm ▸ fits
    obtain ⟨z,rootEq,wire,path⟩ := settle n guest (.operands c) stack fit
    refine ⟨z,[],rootEq.trans atRoot,wire.trans ((transition.one_iff _).mp edge).symm,?_⟩
    change Runs _ (.run c.job _) [] _ at path
    rw [pos] at path
    exact .cons .enter path
  | reduce c end_ active stack fit =>
    have table := (c.checked ok).2.2
    cases fields : p.code.fields c.g.label with
    | some fs =>
      cases fs with
      | nil => exact (active fields).elim
      | cons i more =>
        simp only [fields] at table
        have moved := ((exit_only_reading (mode := .literal) table target c.args (stack.wire n)).one_iff _).mp edge
        refine ⟨.ret _ _ c.typed stack fit,[],atRoot,moved.symm,?_⟩
        simp only [Node.source,Cursor.job,end_,portIndices,List.map_nil]
        exact .cons (.data fields) .nil
    | none =>
      simp only [fields] at table
      obtain ⟨u,⟨proof,valid⟩,same⟩ := (ScopedContraction.step_iff table target guest (List.ofFn c.args) (stack.wire n) _).mp edge
      refine ⟨.eval _ u (preserves c.g c.declared c.typed ⟨proof,valid⟩) stack fit,[proof],atRoot,same.symm,?_⟩
      simp only [Node.source,Cursor.job,end_,portIndices,List.map_nil]
      exact .cons (.rewrite fields valid) .nil
  | ret sort v typed stack fit =>
    cases stack with
    | halt s =>
      change s = root at atRoot
      change s = sort at fit
      subst s; subst root
      have done_ := (publish_reading_iff (mode := .literal) halt target v _).mp edge
      exact ⟨.done_ sort v,[],rfl,done_.symm,.nil⟩
    | more c port rest todo k =>
      obtain ⟨rfl,parent⟩ := fit
      obtain ⟨d,pos,cat,transition⟩ := c.advance_reading (mode := .literal) ok target todo typed (k.wire n)
      have fits : k.Fits d.g.category := by rw [cat]; exact parent
      obtain ⟨z,rootEq,wire,path⟩ := settle n guest (.operands d) k fits
      refine ⟨z,[],rootEq.trans atRoot,wire.trans ((transition.one_iff _).mp edge).symm,?_⟩
      change Runs _ (.run d.job _) [] _ at path
      rw [pos] at path
      exact .cons .pop path
  | done_ s v =>
    change s = root at atRoot
    subst s
    exact (RootExecution.no_done_reading (i := .literal) terminal target v _ edge).elim

theorem readback {p : Program} {n : Layout} {l : LanguageDef.Source} {guest target : Engine.RelationEnv}
    {sort : String} (checked : runCheck p n l sort = true) (preserves : Preserves p guest)
    {t v : Pattern} (typed : Object p.language sort t)
    (path : Relation.ReflTransGen (Fixed.Step target l) (load n sort t) (value n sort v)) :
    ∃ w, Evaluates (p.code.strategy p.language guest) (.eval t) w v := by
  let initial : Node p := .eval sort t typed (.halt sort) rfl
  have represents {u : Pattern} (walk : Relation.ReflTransGen (Fixed.Step target l) (load n sort t) u) :
      ∃ (z : Node p) (w : List Witness), z.root = sort ∧ z.wire n = u ∧ Runs (p.code.strategy p.language guest) initial.source w z.source := by
    induction walk with
    | refl => exact ⟨initial,[],rfl,rfl,.nil⟩
    | tail _ moved ih =>
      obtain ⟨a,x,root,rfl,first⟩ := ih
      obtain ⟨b,y,nextRoot,wire,more⟩ := next_node checked preserves a root moved
      exact ⟨b,x ++ y,nextRoot,wire,first.append more⟩
  obtain ⟨z,w,_,wire,run⟩ := represents path
  rw [done_source z n wire] at run
  exact ⟨w,Control.StructuralValues.runs_iff.mp run⟩

theorem publication_iff {p : Program} {n : Layout} {l : LanguageDef.Source} {guest target : Engine.RelationEnv}
    {sort : String} (checked : runCheck p n l sort = true) (preserves : Preserves p guest)
    {t v : Pattern} (typed : Object p.language sort t) :
    Relation.ReflTransGen (Fixed.Step target l) (load n sort t) (value n sort v) ↔
      ∃ w, Evaluates (p.code.strategy p.language guest) (.eval t) w v := by
  refine ⟨readback checked preserves typed,?_⟩
  rintro ⟨w,derivation⟩
  obtain ⟨⟨⟨ok,_⟩,halt⟩,_⟩ := (by simpa only [runCheck,Bool.and_eq_true] using checked :
    ((executionCheck p n l = true ∧ _) ∧ _) ∧ _)
  have run := (evaluation_returns (target := target) ok preserves typed derivation (.apply (n.halt sort) [])).2
  exact run.tail ((publish_reading_iff (mode := .literal) halt target v _).mpr rfl)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
