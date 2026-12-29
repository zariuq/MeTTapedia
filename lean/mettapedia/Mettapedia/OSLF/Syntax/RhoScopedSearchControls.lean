module

public import Mettapedia.OSLF.Syntax.RhoScopedJointQuestions
public import Mettapedia.OSLF.Syntax.RhoScopedStepWords
public import Mettapedia.OSLF.Syntax.RhoScopedPayloadControls
public import Mettapedia.OSLF.Syntax.RhoScopedReactionReceiptControls
public import Mettapedia.OSLF.Syntax.RhoScopedDropSuccessors

/-!
# Controls for executable open rho observations

One source has two reflection outcomes. Two messages have every immediate
outcome in common and different payloads. A request can still tell them
apart by looking inside the same firing. The quotation in the last input
uses the name bound by the input itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open RhoScopedPayloadObservations.Messages (packet unique_reading same_immediate_results)
open RhoScopedReactionReceiptControls
open RhoScopedInstanceReadout (receive)
open Mettapedia.GSLT.HigherOrderModal (Holds)

def communicationOnly : SourceRule → Bool
  | .communication => true
  | .reflection => false

theorem all_iff : allows allRules = withReflection :=
  funext fun _ => propext (iff_true_intro rfl)

theorem core_iff : allows communicationOnly = core := by
  funext i
  cases i
  · exact propext (iff_true_intro rfl)
  · exact propext (iff_false_intro Bool.false_ne_true)

theorem drop_iff (permit : SourceRule → Bool) (n : Name Γ) (y : Process Γ) :
    y ∈ successors permit (drop n) (zero Γ) ↔
      allows permit .reflection ∧ quote y = n := by
  rw [successors_iff, ← RhoScopedFiniteSuccessors.mem_successors_iff,
    RhoScopedDropSuccessors.mem_drop_successors,
    ← RhoFiniteQuotationOrigins.quotation_fibre_iff]

theorem two_reflections :
    visible ∈ successors allRules suspended (zero []) ∧
      suspended ∈ successors allRules suspended (zero []) ∧
      suspended ≠ visible ∧
      successors communicationOnly suspended (zero []) = [] := by
  refine ⟨(drop_iff _ _ _).mpr ⟨rfl,rfl⟩,
    (drop_iff _ _ _).mpr ⟨rfl,same_actual_name⟩, suspended_not_visible, ?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t h
  exact Bool.false_ne_true ((drop_iff _ _ _).mp h).1

theorem required_self (r : Reading Γ) : required r.source r = zero Γ := by
  unfold required difference
  rw [tsub_self, write_zero]

theorem result_self (r : Reading Γ) : result r.source r = r.target := by
  unfold result difference
  rw [tsub_self, write_zero, join_zero_right, contract_eq]

theorem quoted_bound_accepted :
    quotedBoundTarget ∈ successors communicationOnly quotedBoundRoot.source (zero []) := by
  rw [successors_iff, core_iff, ← RhoScopedFiniteSuccessors.mem_successors_iff]
  exact actual_quoted_bound_outcome

/-- Adding an extra copy to a least partner still permits a whole-process
step but loses leastness for this communication reading. -/
theorem least_partner (n : Name Γ) (p : Process Γ) (c : Process (Srt.nm :: Γ)) :
    let r := Reading.communication n p c
    let x := outputClass n p
    let y := inputClass n c
    r ∈ enabled allRules x y ∧ r ∉ enabled allRules x (join y y) := by
  intro r x y
  have req : required x r = y := by
    unfold required difference
    change write (read (join x y) - read x) = y
    rw [read_join, add_comm, Multiset.add_sub_cancel_right, write_read]
  rw [enabled_exact, enabled_exact, req]
  refine ⟨⟨rfl,rfl⟩, fun h => ?_⟩
  have eq := congrArg components h.2
  unfold y at eq
  rw [join_components, input_components] at eq
  have impossible := congrArg Multiset.card eq
  simp at impossible

namespace Joint

/-- An arbitrary nested payload question, applied to one isolated message.
The other two postconditions still have their full meaning. -/
theorem packet_question (n : Name Γ) (p : Process Γ) (c : Process (Srt.nm :: Γ))
    (payload : FormulaAt (proc Γ)) (body : FormulaAt (proc (Srt.nm :: Γ)))
    (after : FormulaAt (proc Γ)) :
    (machine allRules).eval (communication (zero Γ) n payload body after) (packet n p c) =
      true ↔ Holds (semantics allRules) payload p ∧ Holds (semantics allRules) body c ∧
        Holds (semantics allRules) after (receive (quote p) c) := by
  rw [communication_iff]
  constructor
  · rintro ⟨x,b,h,k,hp,hc,hu⟩
    have mem := (enabled_exact allRules (packet n p c) (zero Γ) (.communication n x b)).mpr ⟨h,k⟩
    have fit := ((readings_iff _ _ _).mp (List.mem_filter.mp mem).1).1
    rw [join_zero_right] at fit
    cases unique_reading n p c fit
    change Holds (semantics allRules) after (result (Reading.communication n p c).source _) at hu
    rw [result_self] at hu
    exact ⟨hp,hc,hu⟩
  · rintro ⟨hp,hc,hu⟩
    refine ⟨p,c,rfl,required_self (.communication n p c),hp,hc,?_⟩
    change Holds (semantics allRules) after (result (Reading.communication n p c).source _)
    rw [result_self]
    exact hu

theorem joint_separates (n : Name []) (c : Process [Srt.nm]) :
    let q := communication (zero []) n (exactly (representative visible)) .top .top
    (∀ y : Process [], y ∈ successors allRules (packet n visible c) (zero []) ↔
      y ∈ successors allRules (packet n suspended c) (zero [])) ∧
    (machine allRules).eval q (packet n visible c) = true ∧
    (machine allRules).eval q (packet n suspended c) = false := by
  intro q
  refine ⟨fun y => ?_, ?_, ?_⟩
  · rw [step_iff, step_iff, all_iff]
    exact same_immediate_results n c y
  · apply (packet_question _ _ _ _ _ _).mpr
    exact ⟨(evaluates _ _ _).mp ((exactly_iff _ _ _).mpr (project_representative _)),
      trivial,trivial⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    have reads := ((packet_question _ _ _ _ _ _).mp h).1
    exact suspended_not_visible (((exactly_iff _ _ _).mp
      ((evaluates _ _ _).mpr reads)).symm.trans (project_representative visible))

end Joint

end Mettapedia.OSLF.Binding.RhoScopedSearch

