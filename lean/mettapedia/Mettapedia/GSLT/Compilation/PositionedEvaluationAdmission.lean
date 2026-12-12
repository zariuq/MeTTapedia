module

public import Mettapedia.GSLT.Compilation.PositionedEvaluation

/-! # Admission of the evaluator's proper-port edits by the located step -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax
open EvaluationMetagraphValues (tree)
open Control (Declaration TermView)

def partRule (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop) (source : Tree)
    (p : Metagraph.Path) (target : Tree) : Prop :=
  ∃ s, tree s = source ∧ licensed d s p ∧ Metagraph.permitted (reaction d root) source p target

/-- At the given occurrence and proper path, the strategy-restricted
    located step has exactly the source contraction's readbacks. -/
theorem located_iff {O : Type*} [DecidableEq O] {H : Unit → Unit → Type*} {extensions : RuleSyntax.Extensions H}
    (frames : Interface.Frames (fun _ : Unit => Tree) H) (rules : RuleSyntax.Program (fun _ : Unit => Tree))
    (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop) (w : Metagraph.World O)
    (o : O) (p : Metagraph.Path) (proper : p ≠ []) (known : EquationStore Tree)
    (s : Pattern) (read : w.sees o = some (tree s)) (target : Tree) :
    (∃ dst, Metagraph.Located (E := extensions) frames rules (fun _ _ => partRule d root)
      (.inside o p) (Metagraph.worldState w known) dst ∧ dst.label o = target) ↔
      ∃ v, sourceAt d root s p v ∧ tree v = target := by
  have seen : (Metagraph.worldState w known).label o = tree s := by simp [Metagraph.worldState,read]
  have live : o ∈ w.roots.live := by
    by_contra absent
    simp [Metagraph.World.sees,Metagraph.Roots.read,absent] at read
  rw [← position_exact]
  constructor
  · rintro ⟨_,admitted,atTarget⟩
    cases admitted with
    | inside _ _ _ z _ _ permitted_ =>
      have eq : z = target := by simpa using atTarget
      subst z
      obtain ⟨s',same,permission,edit⟩ := permitted_
      obtain rfl : s' = s := EvaluationMetagraphValues.tree_injective (same.trans seen)
      exact ⟨permission,by simpa only [seen] using edit⟩
  · rintro ⟨license,edit⟩
    exact ⟨_,.inside _ o p target live proper ⟨s,seen.symm,license,by simpa only [seen] using edit⟩,by simp⟩

theorem inside_admitted {O : Type*} [DecidableEq O] {H : Unit → Unit → Type*} {extensions : RuleSyntax.Extensions H}
    (frames : Interface.Frames (fun _ : Unit => Tree) H) (rules : RuleSyntax.Program (fun _ : Unit => Tree))
    (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop) {w out : Metagraph.World O}
    {o : O} {p : Metagraph.Path} (proper : p ≠ []) (step : physical d root w o p out) (known : EquationStore Tree) :
    Metagraph.Located (E := extensions) frames rules (fun _ _ => Metagraph.permitted (reaction d root))
      (.inside o p) (Metagraph.worldState w known) (Metagraph.worldState out known) := by
  obtain ⟨s,r,u,read,_,focus,ready,legal,changed⟩ := step
  apply Metagraph.physical_inside frames rules (reaction d root) w out (a := tree r) (b := tree u) _ ⟨r,u,rfl,rfl,ready,legal⟩ proper changed known
  by_cases live : o ∈ w.roots.live
  · have entry : w.values[w.roots.target o]? = some (tree s) := by
      simpa [Metagraph.World.sees,Metagraph.Roots.read,live] using read
    simpa [Metagraph.observe?,live,Metagraph.follow_exact w.layout entry] using focus
  · simp [Metagraph.World.sees,Metagraph.Roots.read,live] at read
end Mettapedia.GSLT.Compilation.PositionedEvaluation
