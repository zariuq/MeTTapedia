module

public import Mettapedia.Validation.GSLT.FormationIndParallel
meta import Mettapedia.Validation.GSLT.FormationIndParallel

/-!
# Erased evidence and shifted declaration ordinals
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationInd.Controls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Transport
open _root_.CategoryTheory hiding Arrow
open _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)

open Transport.Limit (action submit present loss)
open Mettapedia.Validation.GSLT.FormationActions.Inventory (word inclusion)
open Mettapedia.Validation.GSLT.FormationLaws.Controls (left aliasTerm here cited)
open Parallel (Data inputs certify)
open Judgments.Meaning (declIndex)

theorem parallel_result (ok : inputs.isOk) :
    ∃ d : Data, inputs = .ok d ∧
      d.first ≠ d.second ∧
      (d.tested.move d.first).isSome ∧ d.tested.move d.second = none ∧
      d.tested.goal = d.alternative.goal ∧
      present d.diagram Data.start (some d.tested) = loss d.diagram.value ∧
      present d.diagram Data.start (some d.alternative) ≠ loss d.diagram.value ∧
      present d.diagram Data.start (some d.retained) ≠ loss d.diagram.value := by
  cases h : inputs with
  | error msg => rw [h] at ok; contradiction
  | ok d =>
    exact ⟨d,rfl,d.representatives.1,d.different.1,d.different.2,d.contrast⟩

def parallelChecks : Except String Bool := do
  let d ← inputs
  let a := d.first.comp d.last
  return (d.tested.move d.first).isSome && (d.tested.move d.second).isNone &&
    (d.tested.move a).isNone && (d.alternative.move a).isSome && (d.retained.move a).isSome &&
    word d.tested.proof == [3,1,0,0].map (true,·) &&
    ((d.retained.move a).map fun y => word y.proof) == some ([3,2,1,1].map (true,·))

#guard parallelChecks.toOption == some true

/-- A receiving declaration interval may move even when all guard
positions within the supplied proof remain unchanged. -/
structure Shift where
  P : Stage
  Q : Stage
  map : Arrow P Q
  old : Certified P
  new : Certified Q
  sent : old.move map = some new
  root : Nat
  later : 10 < root
  initial : word old.proof = [10,4,5,0,3].map (true,·)
  received : word new.proof = [root,4,5,0,3].map (true,·)

def shift (P Q : Stage) (root : Nat) : Except String Shift := do
  let some f := (inclusion P Q).read P Q | throw "no checked inclusion"
  let some i := declIndex P.heads "convertible" | throw "no comparison head"
  let goal : P.goal := ⟨(0:Nat),[],(i,[left,aliasTerm,here])⟩
  let some x := certify P goal (cited P.program 3) | throw "source citation failed"
  match moved : x.val.move f with
  | none => throw "the citation vanished"
  | some y =>
    if valid : 10 < root ∧ word x.val.proof = [10,4,5,0,3].map (true,·) ∧
        word y.proof = [root,4,5,0,3].map (true,·) then
      return ⟨P,Q,f,x,y,moved,root,valid.1,valid.2.1,valid.2.2⟩
    else throw "unexpected root or child positions"

namespace Shift

variable (s : Shift)

abbrev diagram : IndDiagram Stage where
  I := WithTerminal (Discrete Unit)
  F := WithTerminal.lift ((Functor.const (Discrete Unit)).obj s.P)
    (fun _ => (show s.P ⟶ s.Q from s.map))
    (fun _ _ _ => Category.id_comp _)

abbrev start : WithTerminal (Discrete Unit) := .of ⟨()⟩
abbrev finish : WithTerminal (Discrete Unit) := .star

theorem colimit :
    word s.old.proof ≠ word s.new.proof ∧
    present s.diagram start (some s.old) = present s.diagram finish (some s.new) ∧
    present s.diagram start (some s.old) ≠ loss s.diagram.value := by
  refine ⟨?_,?_,?_⟩
  · rw [s.initial,s.received]
    intro eq
    have same := (Prod.mk.inj (List.cons.inj eq).1).2
    exact (Nat.ne_of_lt s.later) same
  · exact (Transport.Limit.advance (X := s.diagram) (i := start) (j := finish)
      default (some s.old)).trans (congrArg (present s.diagram finish) s.sent)
  · intro gone
    have failed : s.old.move s.map = none :=
      (Transport.Limit.terminal_iff (X := s.diagram) (i := start) (j := finish)
        WithTerminal.starTerminal default s.old).mp gone
    rw [s.sent] at failed
    contradiction

theorem mapped :
    action.map (Ind.yoneda.map (show s.P ⟶ s.Q from s.map)) (submit (𝟙 _) (some s.old)) =
      submit (𝟙 _) (some s.new) := by
  rw [Transport.Limit.on_generators,s.sent]

end Shift

#print axioms parallel_result
#print axioms Shift.colimit
#print axioms Shift.mapped

end Mettapedia.Validation.GSLT.FormationInd.Controls
