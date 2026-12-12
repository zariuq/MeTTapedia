module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows
public import Mettapedia.Languages.MeTTa.SpaceTheory.EvaluationObservations

/-!
# The interpreter is the machine: HE and PeTTa evaluation reported by the derived machine

The Transform theories of HE (`HEControlOnTransform.theory`) and of live PeTTa
(`PeTTaLiveOnTheStep.theory`) are the step theory of a list of rules with relation conditions,
specialized at the rows of the relations' graph (`Rows.program`). Their rule lists are the rule
programs the machine runs; a store holds the encoded configuration. The relations are the part of
each step that is not a rule: HE's world services, dispatch, lookup and policy, and PeTTa's query
catalogue over the live program. On the machine they are computed conditions whose answers are a
parameter, `list`: the values offered for a condition's call row at the current bindings.

The two final theorems read: **the machine, running the dialect's rules, reports exactly what the
dialect's evaluation reports, at every demand** (`he_machine_reports_iff`,
`petta_machine_reports_iff`). Each composes the dialect's observation theorem
(`EvaluationObservations.he_reports_iff`, `EvaluationObservations.petta_reports_iff`) with the
machine's correspondence to the Transform theory (`Rows.reports_iff`). The hypotheses on `list` are
that its values are rows of the relations' graph (`Conditions.Sound`) and that it loses no such row
at the stores the machine reaches (`Conditions.CompleteAt`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports

open Mettapedia.GSLT
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm)
open Mettapedia.Machines.TIsa.Derivation (Store Matcher)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires Sound CompleteAt)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers bagOf
  machineSystem Fragment exists_readsBag reports_iff program)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result Policy WorldEnvironment)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (WorldConfiguration)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (SState readsAs_unique)
open RuleSyntax.Machines (ReadsBag)
open RuleSyntax.ComputedConditions (Condition relationGraph)
open HENativeOnTransform (Presentation)
open EvaluationObservations (heView heEmit pettaView pettaEmit)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- **The store holding one row.** -/
def single (e : Expr) : Store Expr := ⟨[(0, e)], 1⟩

theorem single_wellFormed (e : Expr) : (single e).WellFormed :=
  ⟨by simp [single], by simp [single]⟩

theorem bagOf_single (e : Expr) : bagOf (single e) = {e} := rfl

theorem readsBag_unique {O : Type} [DecidableEq O] {st : SState O} {first second : Multiset Expr}
    (one : ReadsBag st first) (two : ReadsBag st second) : first = second :=
  readsAs_unique one.readsAs.1 one.readsAs.2 two.readsAs.2

/-! ## HE -/

section HE

variable {Context World : Type}

/-- **HE's rules have the shape the bridge needs.** -/
theorem he_fragment : Fragment HEControlOnTransform.rules :=
  ⟨fun _ member => (HEControlOnTransform.ordinary_rule_shape member).1,
    fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.1,
    fun _ member => (HEControlOnTransform.ordinary_rule_shape member).2.2⟩

/-- **HE's Transform theory is the step theory of its rule list** at the graph of its relations. -/
theorem he_theory_eq (O : Type) [DecidableEq O] (code : Presentation Context World)
    (env : WorldEnvironment Context World) (policy : Policy) :
    HEControlOnTransform.theory O code env policy =
      RuleSyntax.ComputedConditions.programSystem O
        (program (HEControlOnTransform.operations code env policy) HEControlOnTransform.rules) :=
  rfl

/-- **A store shows an HE configuration** when it holds exactly the configuration's encoding. -/
def heStoreShows (code : Presentation Context World) (c : WorldConfiguration Context World)
    (s : Store Expr) : Prop :=
  bagOf s = {HEControlOnTransform.encodeFocus code (HEFocused.focus c)}

/-- **The machine, running HE's rules, reports exactly what HE's evaluation reports**, at every demand:
started from the store holding the configuration's encoding, with condition answers that offer only
rows of HE's relations and lose none at the stores the machine reaches. -/
theorem he_machine_reports_iff (env : WorldEnvironment Context World) (policy : Policy)
    (code : Presentation Context World) (list : Condition ℕ RTm → Bindings → List Expr)
    (sound : Sound semantics (answers list) (relationGraph (HEControlOnTransform.operations code env policy)))
    (source : WorldConfiguration Context World)
    (complete : ∀ s, Relation.ReflTransGen (Fires matcher (answers list) HEControlOnTransform.rules)
        (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source))) s →
      CompleteAt semantics (answers list) (relationGraph (HEControlOnTransform.operations code env policy))
        HEControlOnTransform.rules s)
    (demand : Demand) (answer : Contracts.OccurrenceObservers.Result Result demand) :
    reports (completed (sys := HEControlOnTransform.source env policy) heView
      (·.finished = true) heEmit source) demand answer ↔
    reports (readCompleted (sys := machineSystem list HEControlOnTransform.rules)
      (ofTerm (heStoreShows code) heView) (·.finished = true) heEmit
      (single (HEControlOnTransform.encodeFocus code (HEFocused.focus source)))) demand answer := by
  let e := HEControlOnTransform.encodeFocus code (HEFocused.focus source)
  obtain ⟨start, reads⟩ := exists_readsBag (single e) (single_wellFormed e).1
  have shown : HEControlOnTransform.Shows code source start := reads
  refine (EvaluationObservations.he_reports_iff (O := ℕ) env policy code shown demand answer).trans ?_
  refine reports_iff (R := HEControlOnTransform.operations code env policy) he_fragment sound
    (single_wellFormed e) reads complete (ofTerm (HEControlOnTransform.Shows code) heView)
    (ofTerm (heStoreShows code) heView) ?_ (·.finished = true) heEmit demand answer
  intro st s x readsHere
  constructor
  · rintro ⟨c, shownC, rfl⟩
    exact ⟨c, readsBag_unique readsHere shownC, rfl⟩
  · rintro ⟨c, storedC, rfl⟩
    refine ⟨c, ?_, rfl⟩
    change ReadsBag st {_}
    rw [← storedC]
    exact readsHere

end HE

/-! ## PeTTa -/

/-- **PeTTa's rules have the shape the bridge needs.** -/
theorem petta_fragment : Fragment PeTTaLiveOnTheStep.rules :=
  ⟨fun _ member => (PeTTaLiveOnTheStep.rule_shape member).1,
    fun _ member => (PeTTaLiveOnTheStep.rule_shape member).2.1,
    fun _ member => (PeTTaLiveOnTheStep.rule_shape member).2.2⟩

/-- **PeTTa's live Transform theory is the step theory of its rule list** at the graph of its
relations. -/
theorem petta_theory_eq (O : Type) [DecidableEq O] :
    PeTTaLiveOnTheStep.theory O =
      RuleSyntax.ComputedConditions.programSystem O
        (program PeTTaLiveOnTheStep.operations PeTTaLiveOnTheStep.rules) :=
  rfl

/-- **A store shows a PeTTa configuration** when it holds exactly the configuration's encoding for some
cell names that cover its cells. -/
def pettaStoreShows (c : Eval.Configuration) (s : Store Expr) : Prop :=
  ∃ cells : List String, NamedSpaces.Store.EmptyTail c.state [] ∧
    (∀ name, name ∉ cells → c.state.cells name = none) ∧
    bagOf s = {PeTTaLiveOnTheStep.configurationCode c cells}

/-- **The machine, running PeTTa's rules, reports exactly what PeTTa's evaluation reports**, at every
demand: started from the store holding the configuration's encoding for cell names that cover its
cells, with condition answers that offer only rows of PeTTa's relations and lose none at the stores
the machine reaches. -/
theorem petta_machine_reports_iff (list : Condition ℕ RTm → Bindings → List Expr)
    (sound : Sound semantics (answers list) (relationGraph PeTTaLiveOnTheStep.operations))
    (source : Eval.Configuration) (cells : List String)
    (vacant : NamedSpaces.Store.EmptyTail source.state [])
    (covers : ∀ name, name ∉ cells → source.state.cells name = none)
    (complete : ∀ s, Relation.ReflTransGen (Fires matcher (answers list) PeTTaLiveOnTheStep.rules)
        (single (PeTTaLiveOnTheStep.configurationCode source cells)) s →
      CompleteAt semantics (answers list) (relationGraph PeTTaLiveOnTheStep.operations)
        PeTTaLiveOnTheStep.rules s)
    (demand : Demand) (answer : Contracts.OccurrenceObservers.Result Atom demand) :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source)
      demand answer ↔
    reports (readCompleted (sys := machineSystem list PeTTaLiveOnTheStep.rules)
      (ofTerm pettaStoreShows pettaView) (·.isSome = true) pettaEmit
      (single (PeTTaLiveOnTheStep.configurationCode source cells))) demand answer := by
  let e := PeTTaLiveOnTheStep.configurationCode source cells
  obtain ⟨start, reads⟩ := exists_readsBag (single e) (single_wellFormed e).1
  have shown : EvalOnTheStep.Shows source start := ⟨cells, vacant, covers, reads⟩
  refine (EvaluationObservations.petta_reports_iff (O := ℕ) shown demand answer).trans ?_
  refine reports_iff (R := PeTTaLiveOnTheStep.operations) petta_fragment sound
    (single_wellFormed e) reads complete (ofTerm EvalOnTheStep.Shows pettaView)
    (ofTerm pettaStoreShows pettaView) ?_ (·.isSome = true) pettaEmit demand answer
  intro st s x readsHere
  constructor
  · rintro ⟨c, ⟨names, vacantC, coversC, shownC⟩, rfl⟩
    exact ⟨c, ⟨names, vacantC, coversC, readsBag_unique readsHere shownC⟩, rfl⟩
  · rintro ⟨c, ⟨names, vacantC, coversC, storedC⟩, rfl⟩
    refine ⟨c, ⟨names, vacantC, coversC, ?_⟩, rfl⟩
    rw [← storedC]
    exact readsHere

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
