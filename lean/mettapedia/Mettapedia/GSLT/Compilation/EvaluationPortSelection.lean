module

public import Mettapedia.GSLT.Compilation.PositionedEvaluation

/-! # Computing the selected occurrence path from the evaluator declaration -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Machines.Refocusing (BranchingStrategy Decomposition)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control (Declaration TermView)
open Control.AuthoredEvaluation (Machine Root)
open EvaluationMetagraphValues (tree)

def selected (d : Declaration TermView.ofPattern) (s : Pattern) : Option (Path × Pattern) :=
  match d.decompose () s with
  | .redex c r => some ((shell d c).path,r.1)
  | _ => none

theorem selected_root (m : Machine) (s : Pattern) (ready : m.spec.declaration.Ready s)
    (active : m.spec.declaration.isValue s = false) : selected m.spec.declaration s = some ([],s) := by
  let r : m.spec.declaration.signature.Redex () := ⟨s,ready,active⟩
  have split : m.spec.declaration.decompose () s = .redex .nil r :=
    (m.spec.declaration.unique m.admitted.strategy.wellFormed ()).redex .nil r
  unfold selected
  rw [split]
  rfl

theorem selected_of_step (m : Machine) (env : RelationEnv) {s v : Pattern} {p : Path}
    (step : sourceAt m.spec.declaration (Root env m.language m.spec) s p v) :
    ∃ r, selected m.spec.declaration s = some (p,r) := by
  obtain ⟨k,c,r,u,rfl,rfl,ready,move,rfl⟩ := step
  let redex : m.spec.declaration.signature.Redex k := ⟨r,ready,move.1⟩
  have picked := (m.spec.declaration.unique m.admitted.strategy.wellFormed ()).redex c redex
  exact ⟨r,by simp [selected,show m.spec.declaration.decompose () (c.plug r) = .redex c redex from picked,redex]⟩

theorem license_of_selection (m : Machine) (env : RelationEnv) {s r : Pattern} {p : Path}
    (choice : selected m.spec.declaration s = some (p,r)) : licensed m.spec.declaration s p := by
  have recover := BranchingStrategy.decompose_plug (strategy := m.strategy env)
    (BranchingStrategy.refocusingComplete (m.spec.declaration.credits m.admitted.strategy.wellFormed)
      (m.spec.declaration.unique m.admitted.strategy.wellFormed ())) s
  unfold selected at choice
  split at choice <;> try contradiction
  rename_i kind c redex eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj choice)
  rw [eq] at recover
  exact ⟨kind,c,redex.1,recover,rfl⟩

/-- The declaration's own decomposition computes the eligible port. All
    legal contractions must use that port; the root rule can still have
    several outcomes or several proofs for one outcome. -/
theorem computed_position_iff (m : Machine) (env : RelationEnv) (s : Pattern) (p : Path) (v : Tree) :
    ((selected m.spec.declaration s).map Prod.fst = some p ∧
      permitted (reaction m.spec.declaration (Root env m.language m.spec)) (tree s) p v) ↔
      ∃ u, sourceAt m.spec.declaration (Root env m.language m.spec) s p u ∧ tree u = v := by
  constructor
  · rintro ⟨pick,edit⟩
    obtain ⟨⟨q,r⟩,h,rfl⟩ := Option.map_eq_some_iff.mp pick
    exact (position_exact ..).mp ⟨license_of_selection m env h,edit⟩
  · intro real
    obtain ⟨_,edit⟩ := (position_exact ..).mpr real
    obtain ⟨u,move,_⟩ := real
    obtain ⟨r,pick⟩ := selected_of_step m env move
    exact ⟨by simp [pick],edit⟩
end Mettapedia.GSLT.Compilation.PositionedEvaluation
