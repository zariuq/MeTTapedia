module

public import Mettapedia.GSLT.Compilation.PositionedEvaluationRunner
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Batteries.Tactic.OpenPrivate
public meta import Mettapedia.GSLT.Control.EvaluationObservationControls
public meta import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public meta import Mettapedia.GSLT.Compilation.PositionedEvaluationRunner

/-! # A strategy may read a sibling of the port it edits

Short-circuit and eager conjunction have the same guest rules. Only the
eager strategy can fire the right-hand effect under a false left operand.
A different participant may replace that left value. After replacement by
a nonvalue, left-to-right evaluation must inspect the left operand first.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control (Declaration TermView)
open Control.Declaration (Slot)
open Control.AuthoredEvaluation
open Control.AuthoredEvaluation.Examples (node conjunction)
open EvaluationMetagraphValues (tree)
open Mettapedia.GSLT.Control.AuthoredEvaluation (lazyAnd eagerAnd scan)

protected def both (left right : Pattern) := Pattern.apply "And" [left,right]
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (both)
protected def loop := node "Loop"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (loop)
protected def boom := node "Boom"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (boom)
protected def off_ := node "False"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (off_)
protected abbrev eagerRoot := Root RelationEnv.empty eagerAnd.language eagerAnd.spec
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (eagerRoot)
protected abbrev shortRoot := Root RelationEnv.empty lazyAnd.language lazyAnd.spec
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (shortRoot)
protected abbrev eager := eagerAnd.spec.declaration
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (eager)
protected abbrev lazy_ := lazyAnd.spec.declaration
open Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls (lazy_)

private def answersAt (m : Machine) (p : Path) (s : Pattern) :=
  (edits m RelationEnv.empty (tree s) p).map (fun e => EvaluationMetagraphValues.term? e.2)

#guard answersAt eagerAnd [1] conjunction = [some (both off_ boom)]
#guard answersAt lazyAnd [1] conjunction = []
#guard answersAt lazyAnd [] conjunction = [some off_]
#guard answersAt eagerAnd [1] (both loop loop) = []
#guard answersAt eagerAnd [0] (both loop loop) = [some (both boom loop)]
#guard answersAt scan [] (node "Start") = [some (node "Spin"),some (node "Answer"),some (node "Answer")]

theorem eager_right : sourceAt eager eagerRoot conjunction [1] (both off_ boom) := by
  let slot : Slot TermView.ofPattern := ⟨"And",1,[off_],[]⟩
  have permitted_ : Declaration.Licensed (d := eager) slot :=
    (Declaration.licensed_iff (d := eager) (f := slot)).mpr (by decide_cbv)
  let frame : eager.signature.Frame () () := ⟨slot,permitted_⟩
  refine ⟨(),.cons .nil frame,loop,boom,rfl,rfl,(Declaration.ready_iff (d := eager) (t := loop)).mpr (by decide_cbv),?_,rfl⟩
  apply (contract_iff RelationEnv.empty eagerAnd _ _).mp
  rw [scan_order]
  decide_cbv

theorem short_excludes_right : ¬ ∃ p, sourceAt lazy_ shortRoot conjunction p (both off_ boom) := by
  intro existsStep
  have step := (erase_path lazy_ lazyAnd.admitted.strategy.wellFormed _ _ _).mp existsStep
  have hit := (machine_source_step lazyAnd RelationEnv.empty _ _).mpr step
  change both off_ boom ∈ (lazyAnd.listing RelationEnv.empty).step conjunction at hit
  rw [listing_eq] at hit
  exact (by decide_cbv : both off_ boom ∉ sourceNext RelationEnv.empty lazyAnd.language lazyAnd.spec conjunction) hit

theorem eager_after_left_edit : ¬ ∃ p, sourceAt eager eagerRoot (both loop loop) p (both loop boom) := by
  intro existsStep
  have step := (erase_path eager eagerAnd.admitted.strategy.wellFormed _ _ _).mp existsStep
  have hit := (machine_source_step eagerAnd RelationEnv.empty _ _).mpr step
  change both loop boom ∈ (eagerAnd.listing RelationEnv.empty).step (both loop loop) at hit
  rw [listing_eq] at hit
  exact (by decide_cbv : both loop boom ∉ sourceNext RelationEnv.empty eagerAnd.language eagerAnd.spec (both loop loop)) hit

theorem sibling_read (w : World Unit) (start : w.sees () = some (tree conjunction)) :
    (∃ next, physical eager eagerRoot w () [1] next ∧ next.sees () = some (tree (both off_ boom))) ∧
    (¬ ∃ next, physical lazy_ shortRoot w () [1] next ∧ next.sees () = some (tree (both off_ boom))) ∧
    ∃ changed, Changes w () [0] (tree loop) changed ∧ changed.sees () = some (tree (both loop loop)) ∧
      part? (tree (both loop loop)) [1] = some (tree loop) ∧
      ¬ ∃ next, physical eager eagerRoot changed () [1] next ∧ next.sees () = some (tree (both loop boom)) := by
  refine ⟨(physical_exact _ _ _ _ _ _ _ start).mpr eager_right,?_,?_⟩
  · intro step
    exact short_excludes_right ⟨_,(physical_exact _ _ _ _ _ _ _ start).mp step⟩
  · have edit : Edit (tree conjunction) [0] (tree loop) (tree (both loop loop)) :=
      (replace_exact ..).mp rfl
    obtain ⟨changed,work,_,other⟩ := realize_edit start edit
    have now_ : changed.sees () = some (tree (both loop loop)) := by simpa using other ()
    exact ⟨changed,work,now_,rfl,fun step =>
      eager_after_left_edit ⟨_,(physical_exact _ _ _ _ _ _ _ now_).mp step⟩⟩

/-- The starting world in the sibling test is realizable by actual
    allocation in the finite graph. -/
theorem initial_world : ∃ w : World Unit, w.sees () = some (tree conjunction) := by
  obtain ⟨h,vs,i,layout,atIndex⟩ := allocate_value (tree conjunction) Layout.empty
  have entry : vs[i]? = some (tree conjunction) := by simpa using atIndex
  let roots : Roots Unit Nat := ⟨{()},fun _ => i⟩
  let w : World Unit := ⟨h,vs,by simpa using layout,roots,fun _ _ => (List.getElem?_eq_some_iff.mp entry).choose⟩
  exact ⟨w,by simpa [w,World.sees,Roots.read,roots] using entry⟩
end Mettapedia.GSLT.Compilation.PositionedEvaluation.Controls
