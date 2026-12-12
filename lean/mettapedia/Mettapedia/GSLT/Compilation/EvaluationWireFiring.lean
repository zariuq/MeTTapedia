module

public import Mettapedia.GSLT.Compilation.EvaluationWireReader
public import Mettapedia.GSLT.Compilation.EvaluationMetagraphPublic

/-! # Evaluation at a live occurrence of a GSLT object wire

First decode the whole current occurrence and compute the declared
redex. The resulting rule witnesses each propose an edit to the
encoded operand list. Physical publication retains the addressed root.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (stepsAt Witness)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine Root SourceStep)
open PositionedEvaluation (selected sourceAt edits)
open EvaluationMetagraphValues (tree term_tree tree_injective)
open EvaluationObjectPorts (put tree_put)

def proposals (m : Machine) (env : RelationEnv) (root : Tree) (p : Path) : List (Witness × Pattern) :=
  match readWire root with
  | none => []
  | some s => match selected m.spec.declaration s with
    | none => []
    | some (q,r) => if q = p then stepsAt env m.language 1 r else []

def results (m : Machine) (env : RelationEnv) (root : Tree) (p : Path) : List (Witness × Tree) :=
  (proposals m env root p).filterMap fun (h,v) => (publish root p (wire v)).map (h,·)

private def replacements {A : Type} (s : Pattern) (p : Path) (xs : List (A × Pattern)) :=
  xs.filterMap fun (h,v) => (put s p v).map (h,·)

private theorem replaced {A : Type} (s : Pattern) (p : Path) (xs : List (A × Pattern)) :
    PositionedEvaluation.replaceResults (tree s) p xs = (replacements s p xs).map (Prod.map id tree) ∧
    (xs.filterMap fun (h,v) => (publish (wire s) p (wire v)).map (h,·)) =
      (replacements s p xs).map (Prod.map id wire) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨h,v⟩ := e
    unfold PositionedEvaluation.replaceResults replacements at *
    simp only [tree_put,publish_exact,Option.map_map] at ih
    cases a : put s p v <;> simp [tree_put,publish_exact,a,ih.1,ih.2,Prod.map]

/-- Every rule witness, including its position in the source enumeration,
is retained in both representations. The common list has source terms. -/
theorem ordered (m : Machine) (env : RelationEnv) (s : Pattern) (p : Path) :
    ∃ word : List (Witness × Pattern),
      edits m env (tree s) p = word.map (Prod.map id tree) ∧
      results m env (wire s) p = word.map (Prod.map id wire) := by
  cases h : selected m.spec.declaration s with
  | none => exact ⟨[],by simp [edits,term_tree,h],by simp [results,proposals,h]⟩
  | some x =>
    obtain ⟨q,r⟩ := x
    by_cases same : q = p
    · subst q
      refine ⟨replacements s p (stepsAt env m.language 1 r),?_⟩
      simpa only [edits,term_tree,results,proposals,wire_roundtrip,h,ite_true] using
        replaced s p (stepsAt env m.language 1 r)
    · exact ⟨[],by simp [edits,term_tree,h,same],by simp [results,proposals,h,same]⟩

theorem results_exact (m : Machine) (env : RelationEnv) (s : Pattern) (p : Path) (target : Tree) :
    (∃ h, (h,target) ∈ results m env (wire s) p) ↔
      ∃ v, sourceAt m.spec.declaration (Root env m.language m.spec) s p v ∧ wire v = target := by
  obtain ⟨word,direct,packed⟩ := ordered m env s p
  have realize (v : Pattern) : (∃ h, (h,v) ∈ word) ↔ sourceAt m.spec.declaration (Root env m.language m.spec) s p v := by
    have read := PositionedEvaluation.edits_exact m env s p (tree v)
    rw [direct] at read
    simpa [List.mem_map,Prod.map,tree_injective.eq_iff] using read
  rw [packed]
  constructor
  · rintro ⟨h,mem⟩
    obtain ⟨⟨label,v⟩,inside,eq⟩ := List.mem_map.mp mem
    exact ⟨v,(realize v).mp ⟨label,inside⟩,congrArg Prod.snd eq⟩
  · rintro ⟨v,at_,rfl⟩
    obtain ⟨h,inside⟩ := (realize v).mpr at_
    exact ⟨h,List.mem_map.mpr ⟨(h,v),inside,rfl⟩⟩

variable {O : Type} [DecidableEq O]
def fire (m : Machine) (env : RelationEnv) (w : World O) (o : O) (p : Path) (h : Witness) (out : World O) : Prop :=
  ∃ root v, w.sees o = some root ∧ (h,v) ∈ proposals m env root p ∧ (focus root p).isSome = true ∧
    Changes w o (route p) (wire v) out

/-- The heap transition reads and replaces at the physical path inside
the actual application/list structure. Every other root keeps its value. -/
theorem fire_results (m : Machine) (env : RelationEnv) (w : World O) (o : O) {root : Tree}
    (read : w.sees o = some root) (p : Path) (h : Witness) (target : Tree) :
    (h,target) ∈ results m env root p ↔ ∃ out, fire m env w o p h out ∧ out.sees o = some target ∧
      ∀ q, q ≠ o → out.sees q = w.sees q := by
  constructor
  · intro found
    obtain ⟨⟨h',v⟩,proposed,hit⟩ := List.mem_filterMap.mp found
    obtain ⟨z,put_,pair⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    cases at_ : focus root p with
    | none => simp [publish,at_] at put_
    | some x =>
      have edit := (replace_exact root (route p) (wire v) z).mp (by simpa [publish,at_] using put_)
      obtain ⟨out,change,_,views⟩ := realize_edit read edit
      exact ⟨out,⟨root,v,read,proposed,by simp [at_],change⟩,by simpa using views o,fun q sep => by simpa [sep] using views q⟩
  · rintro ⟨out,⟨other,v,prior,proposed,enabled,change⟩,view,_⟩
    obtain rfl := Option.some.inj (prior.symm.trans read)
    obtain ⟨observed,z,was,edit,_,views⟩ := reflect_edit change
    obtain rfl := Option.some.inj (was.symm.trans prior)
    obtain rfl : z = target := Option.some.inj ((by simpa using views o : out.sees o = some z).symm.trans view)
    obtain ⟨x,at_⟩ := Option.isSome_iff_exists.mp enabled
    exact List.mem_filterMap.mpr ⟨(h,v),proposed,by simp [publish,at_,(replace_exact ..).mpr edit]⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
