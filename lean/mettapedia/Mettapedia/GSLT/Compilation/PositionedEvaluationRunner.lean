module

public import Mettapedia.GSLT.Compilation.EvaluationPortSelection

/-! # Executing an authored contraction at a named graph port

Decode the occurrence, compute its evaluation context, run the ordinary
guest rule matcher at the selected redex, and replace the named part. Each
emitted edit retains the rule witness supplied by the matcher. This runner
uses the finite rule-scan class of the public authored evaluation reader.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (stepsAt Witness)
open Mettapedia.Machines.Refocusing (BranchingStrategy)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine Root SourceStep scan_order contract_iff)
open EvaluationMetagraphValues (tree term_tree term?)

/-- Attach each contraction witness to the result of editing this
particular occurrence. Duplicate results keep their own witnesses. -/
def replaceResults {A : Type} (value : Tree) (p : Path) (rows : List (A × Pattern)) : List (A × Tree) :=
  rows.filterMap fun entry => (replace? value p (tree entry.2)).map fun dest => (entry.1,dest)

def edits (m : Machine) (env : RelationEnv) (value : Tree) (p : Path) : List (Witness × Tree) :=
  match term? value with
  | none => []
  | some s =>
    match selected m.spec.declaration s with
    | none => []
    | some (q,r) =>
      if q = p then replaceResults value p (stepsAt env m.language 1 r)
      else []

private theorem matched (m : Machine) (env : RelationEnv) (r u : Pattern) (nonvalue : m.spec.declaration.isValue r = false) :
    u ∈ (stepsAt env m.language 1 r).map Prod.snd ↔ Root env m.language m.spec r u := by
  have h := contract_iff env m r u
  rw [scan_order,ite_eq_right (by simp [nonvalue])] at h
  exact h

theorem at_selection (m : Machine) (env : RelationEnv) {s r : Pattern} {p : Path}
    (pick : selected m.spec.declaration s = some (p,r)) :
    part? (tree s) p = some (tree r) ∧ m.spec.declaration.Ready r ∧ m.spec.declaration.isValue r = false := by
  have recover := BranchingStrategy.decompose_plug (strategy := m.strategy env)
    (BranchingStrategy.refocusingComplete (m.spec.declaration.credits m.admitted.strategy.wellFormed)
      (m.spec.declaration.unique m.admitted.strategy.wellFormed ())) s
  unfold selected at pick
  split at pick <;> try contradiction
  rename_i kind c redex h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pick)
  rw [h] at recover
  have plug : c.plug redex.1 = s := recover
  exact ⟨by rw [← plug,← fill_shell]; exact (shell m.spec.declaration c).focus _,redex.2⟩

theorem edits_exact (m : Machine) (env : RelationEnv) (s : Pattern) (p : Path) (dest : Tree) :
    (∃ w, (w,dest) ∈ edits m env (tree s) p) ↔
      ∃ v, sourceAt m.spec.declaration (Root env m.language m.spec) s p v ∧ tree v = dest := by
  rw [← computed_position_iff]
  simp only [edits,replaceResults,term_tree]
  cases h : selected m.spec.declaration s with
  | none => simp
  | some x =>
    obtain ⟨q,r⟩ := x
    by_cases same : q = p
    · subst q
      obtain ⟨focus,ready,nonvalue⟩ := at_selection m env h
      simp only [↓reduceIte,Option.map_some,true_and,List.mem_filterMap]
      constructor
      · rintro ⟨w,⟨token,u⟩,member,hit⟩
        obtain ⟨z,put,eq⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨tree r,tree u,focus,⟨r,u,rfl,rfl,ready,(matched m env _ _ nonvalue).mp
          (List.mem_map.mpr ⟨(token,u),member,rfl⟩)⟩,(replace_exact ..).mp put⟩
      · rintro ⟨_,_,other,⟨r',u,rfl,rfl,_,move⟩,edit⟩
        obtain rfl : r' = r := EvaluationMetagraphValues.tree_injective (Option.some.inj (other.symm.trans focus))
        obtain ⟨⟨w,result⟩,member,eq⟩ := List.mem_map.mp ((matched m env _ _ nonvalue).mpr move)
        change result = u at eq
        subst result
        exact ⟨w,(w,u),member,by simp [(replace_exact ..).mpr edit]⟩
    · simp [same]

end Mettapedia.GSLT.Compilation.PositionedEvaluation
