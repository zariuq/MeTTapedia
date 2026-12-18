module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.InventoryRealization
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.ExhaustibleResources
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.NumberedGraph

/-!
# Materializing coherent families of typed withdrawal experiments

Both tables are constructed from operational answers, without first
reading the limiting stock. For the graph of successful tests, being
in the image of the well-founded embedding characterizes exactly the
records of a single finite stock. The graph recording every answer
separates the same records but never has this property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.InventoryDecoration

open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory.ObservationPresheaf
open Mettapedia.Coalgebra StreamFinality ExhaustibleStream
open Mettapedia.Logic.WorldModel LedgerLimit QuestionLedger
open Mettapedia.TypeTheory.MaterialSets.Hypersets ExhaustibleResources
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open TwoLedgerReadings LedgerTrinity LedgerCompletion InventoryRealization

variable {m : ℕ} {Δ : SharedJudgmentInterpretation.Context common m}
    (a : Alphabet Δ) (z : Process a)

noncomputable abbrev probes (i : ℕ) : Coalgebra.{0,0} Bool where
  Carrier := ℕ
  observe := ask a z i
  next := Nat.succ

theorem experiment (i k n : ℕ) :
    unfold (probes a z i) k n = ask a z i (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    exact (ih (k+1)).trans (congrArg (ask a z i) (by omega))

theorem stays_empty (i : ℕ) : persistent (probes a z i) := by
  intro (k : ℕ)
  change ask a z i k = false → ask a z i (k+1) = false
  rw [program_answer,program_answer]
  intro empty
  simp only [test,decide_eq_false_iff_not,not_lt] at *
  exact empty.trans (by exact_mod_cast Nat.le_succ k)

theorem reading (i : ℕ) :
    stopped (probes a z i) 0 = chain ((programLimit a z).val i) := by
  rw [unfold_chain _ (stays_empty a z i)]
  apply congrArg chain
  exact test_ext fun k => by rw [exposes,experiment,zero_add,program_answer]

noncomputable def successes : HSet.{0} :=
  NumberedGraph.table .choice fun i => stopped (probes a z i) 0

noncomputable def history : HSet.{0} :=
  NumberedGraph.table .choice fun i => answers (probes a z i) 0

theorem specifies (i : ℕ) (n : ℕ∞) :
    HSet.kpair (HSet.numeralLabel i) (chain n) ∈ successes a z ↔
      ∀ k, ask a z i k = test n k := by
  rw [successes,NumberedGraph.lookup,reading,chain_injective.eq_iff]
  simp only [program_answer]
  exact ⟨fun e k => congrArg (fun x => test x k) e,test_ext⟩

theorem success_exact : Function.Injective (successes a) := by
  intro z w e
  apply (programLimit a).injective
  apply Subtype.ext
  funext i
  have h := congrFun ((NumberedGraph.same ..).mp e) i
  rw [reading,reading] at h
  exact chain_injective h

theorem history_exact : Function.Injective (history a) := by
  intro z w e
  apply success_exact a
  exact (NumberedGraph.same ..).mpr (funext fun i =>
    (same_tests _ (stays_empty a z i) (stays_empty a w i) 0 0).mpr
      (congrFun ((NumberedGraph.same ..).mp e) i))

theorem history_never : ¬ (history a z).WF :=
  fun hw => not_wf_answers _ _ ((NumberedGraph.well_founded ..).mp hw 0)

def witness (x : Stock) :=
  ∀ b, (represent (program a)).app (op b) x =
    Limits.limit.π (records (program a)).toFunctor (op b) z

theorem single (x : Stock) :
    witness a z x ↔ ∀ b, capped b x = sequenceOf (programLimit a z).val b := by
  unfold witness
  apply forall_congr'
  intro b
  obtain ⟨y,e⟩ := onto (program a) (op b)
    (Limits.limit.π (records (program a)).toFunctor (op b) z)
  have read : sequenceOf (programLimit a z).val b = capped b y := by
    funext i
    rw [sequenceOf,at_program,← e,present_mk,computed]
    rfl
  rw [← e,read,represented_program]

theorem one_iff : (∃ x, witness a z x) ↔ ∀ i, (programLimit a z).val i ≠ ⊤ := by
  simp only [single]
  change oneStock (sequenceOf (programLimit a z).val) ↔ _
  rw [finite_exact,and_iff_right (programLimit a z).property]

theorem material_iff :
    (∃ s : ZFSet.{0}, HSet.ofZFSet s = successes a z) ↔ ∃ x, witness a z x := by
  rw [one_iff,successes,NumberedGraph.material]
  exact forall_congr' fun i => by rw [reading,well_founded]

/-- Every stock has a single well-founded table of successful tests, and
its table of all answers is a different hyperset. -/
theorem finite_source (x : Stock) :
    ∃ z, witness a z x ∧ (∃ s : ZFSet.{0}, HSet.ofZFSet s = successes a z) ∧
      successes a z ≠ history a z := by
  obtain ⟨z,e⟩ := (programLimit a).surjective (points (finite x))
  have ok : witness a z x := (single a z x).mpr fun b => by
    funext i
    rw [sequenceOf,e,finite_coordinates]
    rfl
  obtain ⟨s,eq⟩ := (material_iff a z).mpr ⟨x,ok⟩
  refine ⟨z,ok,⟨s,eq⟩,?_⟩
  intro same
  exact history_never _ _ (by rw [← same,← eq]; exact HSet.wf_ofZFSet _)

/-- Finite approximability does not imply a well-founded success graph. -/
theorem no_source :
    ∃ z, (∀ b, ∃ x : Stock, (represent (program a)).app (op b) x =
      Limits.limit.π (records (program a)).toFunctor (op b) z) ∧
      ¬ ∃ s : ZFSet.{0}, HSet.ofZFSet s = successes a z := by
  obtain ⟨z,_,fails⟩ := always_present a
  exact ⟨z,fun b => onto (program a) (op b) _,fun e => fails ((material_iff a z).mp e)⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.InventoryDecoration
