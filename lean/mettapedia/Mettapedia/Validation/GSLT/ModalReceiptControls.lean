module

public import Mettapedia.GSLT.Compilation.Correctness.ModalReceiptSearch
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.OSLF.Framework.TypeSynthesis

/-!
# An unfinished frontier with two distinct results

The authored FairAlternatives theory has three physical occurrences at
Start. Two produce Answer. Run the existing native evaluator on prefixes
of that enumeration, with each receipt retaining its occurrence index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ModalReceiptControls

open Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
open Mettapedia.GSLT.Control.AuthoredEvaluation (searchLanguage)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Examples (node)
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.MeTTaIL Syntax Engine ContextualStep
open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core

abbrev system := langGSLT searchLanguage

def outputs (x : Pattern) := rewriteStepWithPremises searchLanguage x

theorem issued : outputs (node "Start") = [node "Spin",node "Answer",node "Answer"] := by
  decide +kernel

theorem outputs_iff (x y : Pattern) : y ∈ outputs x ↔ system.Step x y := by
  refine mem_rootFrontier_iff_langGSLTUsing_step RelationEnv.empty searchLanguage
    (by decide +kernel) ?_ x y
  intro r h
  rcases List.mem_cons.mp h with rfl|h
  · exact .nil
  rcases List.mem_cons.mp h with rfl|h
  · exact .nil
  rcases List.mem_cons.mp h with rfl|h
  · exact .nil
  rcases List.mem_cons.mp h with rfl|h
  · exact .nil
  · contradiction

/-- The first unit opens the frontier and each later unit admits one
physical occurrence. The equation-free enumeration works on all terms. -/
def backend : Backend system (fun x => x ∈ (Set.univ : Set Pattern)) where
  Receipt x := Fin (outputs x).length
  target x := (outputs x).get
  frontier k x := (List.finRange (outputs x).length).take (k-1)
  closed k x := decide ((outputs x).length + 1 ≤ k)
  sound _ x r _ := (outputs_iff ..).mp (List.get_mem (outputs x) r)
  coverage k x closed y step := by
    have le := of_decide_eq_true closed
    have bound : (List.finRange (outputs x).length).length ≤ k-1 := by
      rw [List.length_finRange]
      omega
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((outputs_iff ..).mpr step)
    exact ⟨i,by rw [List.take_of_length_le bound]; exact List.mem_finRange i,
      system.equations.iseqv.refl _⟩
  target_admitted _ _ _ _ _ := Set.mem_univ _
  completionBudget x := (outputs x).length + 1
  complete_at _ _ := decide_eq_true le_rfl
  frontier_stable x k le := by
    rw [List.take_of_length_le (by rw [List.length_finRange]; omega),
      List.take_of_length_le (by rw [List.length_finRange]; omega)]
  closed_stable _ _ le := by simp [le]

def tests (a : Pattern) : Test system (fun x => x ∈ (Set.univ : Set Pattern)) :=
  Test.ofBoolean (point system a) (fun (x : Pattern) => decide (x = a)) (fun (x : Pattern) =>
    decide_eq_true_iff.trans (langGSLT_equiv_iff_eq_of_equation_free
      (lang := searchLanguage) (by decide +kernel) x a).symm)

def run (k : Nat) (φ : Formula Pattern) (x := node "Start") :=
  (check backend tests φ x k).answer

/-- One step suffices for the two decisive polarities. The other
polarities remain pending even with constant continuations. -/
theorem first_edge :
    run 2 (.possibility .top) = some true ∧
    run 2 (.outgoingUniversal .bottom) = some false ∧
    run 2 (.possibility .bottom) = none ∧
    run 2 (.outgoingUniversal .top) = none ∧
    run 3 (.disj (.possibility .bottom) (.possibility .top)) = some true := by
  decide +kernel

def continuing : Formula Pattern :=
  .outgoingUniversal (.disj (.atom (node "Answer")) (.possibility (.atom (node "Spin"))))

theorem settled :
    run 5 continuing = some true ∧
    run 4 (.possibility .bottom) = some false ∧
    run 4 (.outgoingUniversal .top) = some true ∧
    run 3 (.conj (.outgoingUniversal .bottom) (.neg (.possibility .top)))
      (node "Answer") = some true := by
  decide +kernel

abbrev readings := Search.recording backend tests

theorem nested_receipt : Nonempty (Receipt readings
    (every (either (.atom (node "Answer")) (.dia () (.atom (node "Spin"))))) (node "Start") true) :=
  Search.of_check backend tests (φ := continuing) (k := 5) rfl settled.1

def row (i : Fin 3) : readings.Edge (node "Start") :=
  ⟨4,⟨i.val,by rw [issued]; exact i.isLt⟩,by
    change _ ∈ (List.finRange (outputs (node "Start")).length).take (4-1)
    rw [List.take_of_length_le (by rw [List.length_finRange,issued]; decide)]
    exact List.mem_finRange _⟩

theorem targets (x : Pattern) (step : system.Step (node "Start") x) :
    x ∈ [node "Spin",node "Answer"] := by
  have inside := (outputs_iff ..).mpr step
  simpa [issued] using inside

theorem physical_targets :
    (readings.target (row 0) : Pattern) = node "Spin" ∧
    (readings.target (row 1) : Pattern) = node "Answer" ∧
    (readings.target (row 2) : Pattern) = node "Answer" := by
  have read (i : Fin 3) : readings.target (row i) =
      [node "Spin",node "Answer",node "Answer"][i.val]'i.isLt := by
    change (outputs (node "Start"))[i.val]'(by rw [issued]; exact i.isLt) = _
    simp [issued]
  exact ⟨read 0,read 1,read 2⟩

/-- Each of the two answers can discharge its row, in either order. -/
theorem alternate :
    row 1 ≠ row 2 ∧ readings.target (row 1) = readings.target (row 2) ∧
    Covers readings [row 0,row 1] ∧ Covers readings [row 2,row 0] := by
  obtain ⟨spin,one,two⟩ := physical_targets
  refine ⟨?_,one.trans two.symm,covers_of_targets readings targets ?_,
    covers_of_targets readings targets ?_⟩
  · intro eq
    have clash := congrArg (fun e : readings.Edge (node "Start") => e.2.val.val) eq
    exact (by decide : (1 : Nat) ≠ 2) clash
  · rw [List.map_cons,List.map_cons,List.map_nil,spin,one]
    exact List.Perm.refl _
  · rw [List.map_cons,List.map_cons,List.map_nil,two,spin]
    exact List.Perm.swap _ _ []

/-- A repeated result cannot discharge the missing successor. -/
theorem omitted :
    ¬ Covers readings [row 1] ∧ ¬ Covers readings [row 1,row 2] := by
  have step : system.Step (node "Start") (node "Spin") :=
    (outputs_iff ..).mp (by simp [issued])
  have clash : ¬ system.Equiv (node "Spin") (node "Answer") := fun eq =>
    (by decide : node "Spin" ≠ node "Answer")
      ((langGSLT_equiv_iff_eq_of_equation_free (lang := searchLanguage)
        (by decide +kernel) _ _).mp eq)
  constructor
  · intro closed
    obtain ⟨e,hit,same⟩ := closed _ step
    obtain rfl := List.mem_singleton.mp hit
    exact clash (physical_targets.2.1 ▸ same)
  · intro closed
    obtain ⟨e,hit,same⟩ := closed _ step
    rcases List.mem_cons.mp hit with rfl|tail
    · exact clash (physical_targets.2.1 ▸ same)
    · obtain rfl := List.mem_singleton.mp tail
      exact clash (physical_targets.2.2 ▸ same)

open Mettapedia.GSLT.IndexedOperational (logic)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes

/-- Answer has no successors and has an incoming edge from Start. -/
theorem directions :
    (logic (point system)).sat (every (.neg .top)) (node "Answer") ∧
    ¬ semanticBox system (formulaPredicate (logic (point system)) (.neg .top)) (node "Answer") := by
  have observed : run 2 (.outgoingUniversal .bottom) (node "Answer") = some true := by
    decide +kernel
  obtain ⟨r⟩ := Search.of_check backend tests (φ := .outgoingUniversal .bottom)
    (p := every (.neg .top)) (k := 2) (x := node "Answer") rfl observed
  refine ⟨r.sound.mpr rfl,?_⟩
  intro prior
  have edge : system.Step (node "Start") (node "Answer") :=
    (outputs_iff ..).mp (by simp [issued])
  exact (gsltBox_spec ..).mp prior (node "Start") edge trivial

/-- A decisive left disjunct cannot license an unsupported question. -/
theorem unsupported :
    Search.question (Atom := Pattern) (.disj .top (.separating 0 .top .bottom)) = none := by
  rfl

#print axioms directions
#print axioms first_edge
#print axioms nested_receipt
#print axioms alternate
#print axioms omitted

end Mettapedia.Validation.GSLT.ModalReceiptControls
