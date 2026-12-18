module

public import Mettapedia.Validation.GSLT.FormationIndInputs
public import Mettapedia.GSLT.Compilation.Correctness.FormationIndRepresentatives
public import Mathlib.CategoryTheory.WithTerminal.Basic
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# A filtered parallel pair distinguishes supplied proofs of one goal
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationInd.Parallel

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Transport
open _root_.CategoryTheory hiding Arrow
open _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)

open Mettapedia.Validation.GSLT.FormationActions.Identification
open Mettapedia.GSLT.LanguageDef (mapPattern)
open WalkingParallelPair
open Transport.Limit (present loss moved_iff failed_iff)

/- Two routes with different actions on the very same comparison
become equal after the merge. -/
namespace Data

variable (d : Data)

def parallel : WalkingParallelPair ⥤ Stage :=
  parallelPair (show d.P ⟶ d.M from d.first) d.second

def join : ∀ i, d.parallel.obj i ⟶ d.Q
  | zero => d.first.comp d.last
  | WalkingParallelPair.one => d.last

theorem commute (i j : WalkingParallelPair) (a : i ⟶ j) :
    d.parallel.map a ≫ d.join j = d.join i := by
  cases a with
  | id => exact (d.parallel.map_id _ ▸ Category.id_comp (d.join _))
  | left => rfl
  | right => exact (equalized d.left d.right d.finish d.empty).symm

abbrev diagram : IndDiagram Stage where
  I := WithTerminal WalkingParallelPair
  F := WithTerminal.lift d.parallel d.join d.commute

abbrev start : WithTerminal WalkingParallelPair := .of zero
abbrev branch : WithTerminal WalkingParallelPair := .of WalkingParallelPair.one
abbrev finishAt : WithTerminal WalkingParallelPair := .star

theorem different :
    (d.tested.move d.first).isSome ∧ d.tested.move d.second = none := by
  constructor
  · rw [moved_iff,d.ab]
    have names := (renameFirst.legal _ _ d.left).2.1
    rw [List.forall_mem_singleton]
    change mapPattern d.first.symbols (lit "A") ≠ mapPattern d.first.symbols (lit "B")
    rw [names]
    decide +kernel
  · rw [failed_iff,d.ab]
    refine ⟨_,List.mem_singleton_self _,?_⟩
    change mapPattern d.second.symbols (lit "A") = mapPattern d.second.symbols (lit "B")
    rw [(early.legal _ _ d.right).2.1]
    rfl

theorem representatives :
    d.first ≠ d.second ∧
    IndDiagram.Represents (𝟙 d.diagram.value) start branch d.first ∧
    IndDiagram.Represents (𝟙 d.diagram.value) start branch d.second := by
  refine ⟨?_,?_,?_⟩
  · intro eq
    exact (Option.isSome_iff_ne_none.mp d.different.1)
      ((congrArg (fun a => d.tested.move a) eq).trans d.different.2)
  · unfold IndDiagram.Represents
    rw [Category.comp_id]
    exact d.diagram.ι_naturality (WithTerminal.incl.map WalkingParallelPairHom.left)
  · unfold IndDiagram.Represents
    rw [Category.comp_id]
    exact d.diagram.ι_naturality (WithTerminal.incl.map WalkingParallelPairHom.right)

theorem final_image (x : Certified d.P) :
    present d.diagram start (some x) = loss d.diagram.value ↔
      x.move (d.first.comp d.last) = none :=
  Transport.Limit.terminal_iff (X := d.diagram) (i := start) (j := finishAt)
    WithTerminal.starTerminal default x

theorem retained_live : present d.diagram start (some d.retained) ≠ loss d.diagram.value := by
  rw [Ne,d.final_image]
  apply Option.isSome_iff_ne_none.mp
  rw [moved_iff,d.ac,List.forall_mem_singleton]
  change mapPattern (d.first.symbols.comp d.last.symbols) (lit "A") ≠
    mapPattern (d.first.symbols.comp d.last.symbols) (lit "C")
  rw [(renameFirst.legal _ _ d.left).2.1,(mergeNext.legal _ _ d.finish).2.1]
  decide +kernel

/-- Two certified proofs with the same initial conclusion have distinct
classes. One reaches a failure along the parallel arrows, even though
the other survives with that same conclusion. -/
theorem contrast :
    d.tested.goal = d.alternative.goal ∧
    present d.diagram start (some d.tested) = loss d.diagram.value ∧
    present d.diagram start (some d.alternative) ≠ loss d.diagram.value ∧
    present d.diagram start (some d.retained) ≠ loss d.diagram.value := by
  refine ⟨d.common,?_,Transport.Limit.no_comparisons _ d.alternative d.clear,d.retained_live⟩
  rw [d.final_image,equalized d.left d.right d.finish d.empty,d.tested.move_comp,d.different.2]
  rfl

#print axioms representatives
#print axioms final_image
#print axioms contrast

end Data

end Mettapedia.Validation.GSLT.FormationInd.Parallel
