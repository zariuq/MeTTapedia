module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSelection

/-!
# Transport of chosen field types

The receiver, the left endpoint used for the telescope, and the
guarded judgments on the earlier domains travel together. The
condition on level substitutions is needed exactly when a previously
unconditional projection may acquire a proposition-valued result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory ContextAction)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t u : Theory} {U V i k : Nat} {s : DefinitionSafety} {Γ Δ : List LocalDecl}
    {owner : Name} {S A x : Expr} {ls : List VLevel}

theorem Selection.grow (pick : Selection t U s Γ owner i x S A) (more : Revision.Grows t u) :
    Selection u U s Γ owner i x S A := by
  obtain ⟨e,observed,pair⟩ := pick
  refine ⟨e,?_,pair.weakenTheory more⟩
  cases observed with
  | @read _ T n _ _ _ _ _ _ _ _ ct _ _ us ps is _ B _ lT v _
      grant name ctor arity converted shape inside np ni size levels wf scope kind walk typed guard =>
    refine .read (B := B) (more.keep grant) (more.visible.lookup name) (more.visible.lookup ctor) arity
      (fun h => (converted h).weakenTheory more) shape inside np ni size levels wf scope
      (kind.weakenTheory more) ?_ (typed.weakenTheory more) (more.field guard)
    have moved := map_fields (other := Tested u U s Γ (lT.inst us)) id id
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ old h => (old (by rwa [more.guard])).weakenTheory more) walk
    simpa only [id_eq,List.map_id] using moved

theorem Selection.transport (pick : Selection t U s Γ owner i x S A)
    (closed : EnvClosed t.visible t.equations) {o : ContextAction}
    {R : Nat → List LocalDecl → List LocalDecl → Prop}
    (laws : o.Supports t U s R) (act : R k Γ Δ) :
    Selection t U s Δ owner i (o.term k x) (o.term k S) (o.term k A) := by
  obtain ⟨e,observed,pair⟩ := pick
  refine ⟨o.term k e,?_,pair.transport closed laws act⟩
  cases observed with
  | @read _ T n _ _ _ _ _ _ _ _ ct _ _ us ps is _ B _ lT v _
      grant name ctor arity converted shape inside np ni size levels wf scope kind walk typed guard =>
    have family := kind.transport closed laws act
    have result := typed.transport closed laws act
    simp only [o.spine,List.map_append,o.sort] at family
    rw [o.sort] at result
    rw [o.spine,List.map_append]
    refine .read (B := o.term (k+1) B) (v := v) grant name ctor arity ?_ shape inside (by simpa using np)
      (by simpa using ni) size levels wf scope family ?_ result guard
    · intro hidden
      have proof := (converted hidden).transport closed laws act
      have full : T.ClosedN 0 := closed.type_closed name
      rw [o.closed k (full.instL _),o.closed k ((arity.closed full).instL _),o.sort] at proof
      exact proof
    · have change : ∀ a, Tested t U s Γ (lT.inst us) a → Tested t U s Δ (lT.inst us) (o.term k a) := by
        intro a old h
        simpa only [o.sort] using (old h).transport closed laws act
      have moved := map_fields _ _ (o.pi k) (o.put k) (o.dependence k) change walk
      have bounded : (ct.instL us).ClosedN 0 := (closed.type_closed ctor).instL us
      rw [o.pi,o.closed k bounded,List.map_append,List.map_map] at moved
      simp only [Function.comp_def,o.proj] at moved
      exact moved

theorem Selection.levels (pick : Selection t U s Γ owner i x S A)
    (keep : LevelRenaming.Permitted t U ls) (good : ∀ l ∈ ls, l.WF V) :
    Selection t V s (Γ.map (LocalDecl.instL ls)) owner i (x.instL ls) (S.instL ls) (A.instL ls) := by
  obtain ⟨e,observed,pair⟩ := pick
  refine ⟨e.instL ls,?_,LevelRenaming.specialize keep good pair⟩
  cases observed with
  | @read _ T n _ _ _ _ _ _ _ _ ct _ _ us ps is _ B _ lT v _
      grant name ctor arity converted shape inside np ni size levels wf scope kind walk typed guard =>
    have family := LevelRenaming.specialize keep good kind
    simp only [Expr.instL_appN,List.map_append,Expr.instL,VLevel.inst_inst] at family
    rw [Expr.instL_appN,List.map_append]
    have stable := keep name grant
    have known : (lT.inst us).WF U := VLevel.WF.inst wf
    refine .read (B := B.instL ls) (v := v.inst ls) grant name ctor arity ?_ shape inside (by simpa using np)
      (by simpa using ni) (by simpa using size) (by simpa using levels) ?_ scope family ?_
      (LevelRenaming.specialize keep good typed) ?_
    · intro hidden
      simpa only [Expr.instL_instL,Expr.instL] using LevelRenaming.specialize keep good (converted hidden)
    · intro lvl mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
      exact VLevel.WF.inst good
    · have change : ∀ a, Tested t U s Γ (lT.inst us) a →
          Tested t V s (Γ.map (LocalDecl.instL ls)) ((lT.inst us).inst ls) (a.instL ls) := by
        intro a old h
        exact LevelRenaming.specialize keep good (old (fun proof => h (stable _ known proof)))
      have moved := map_fields (·.instL ls) (·.instL ls) (fun _ _ => rfl)
        (fun b a => Expr.instL_inst ls b a 0) (fun b => Expr.hasLooseBVar_instL ls b 0) change walk
      rw [Expr.instL_instL,List.map_append,List.map_map,VLevel.inst_inst] at moved
      simp only [Function.comp_def,Expr.instL] at moved
      exact moved
    · rw [← VLevel.inst_inst]
      exact LevelRenaming.field stable known guard

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
