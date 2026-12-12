module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableService
public import Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedAsks

/-!
# Retaining a proof table after a theory edit

A variant selects answer keys. Only a stamp on the actual question's reads
justifies keeping their meaning after an edit. The stamp does not cache the
answer list, the continuation, or permission to publish. The continuation
uses the selected view even when it sees a change the table did not read.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableRetention

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Logic.LP
open RuleSyntax.ComputedConditions (Condition Tabulation)
open FirstOrderTerms (Bindings)
open ReadOnlyQuery (Observation)
open VersionedValidation ScopedTableService AnswerTable

variable {σ : LPSignature} {F V Key Cell Class : Type} {steps : Nat}

variable (query : Query F (Term σ) (Bindings σ) V Key Cell)
  (history : History steps Key Cell) (classOf : Key → Class) (version : Cut steps → Class → Nat)
  [DecidableEq Class]

structure Captured (before : Cut steps) where
  question : AskKey F (Term σ) (Bindings σ)
  stamp : Stamp Class
  recorded : stamp = takeStamp classOf version before (ReadOnlyQuery.run (history before) (query question)).reads

def capture (before : Cut steps) (key : AskKey F (Term σ) (Bindings σ)) :
    Captured query history classOf version before :=
  ⟨key, takeStamp classOf version before (ReadOnlyQuery.run (history before) (query key)).reads, rfl⟩

variable {query history classOf version} {before : Cut steps}

/-- A renamed variant may select the same proof keys, but cannot borrow the
other variant's stamp unless it also names the captured concrete question. -/
def Captured.accepts [DecidableEq F] [DecidableEq (Term σ)] [DecidableEq (Bindings σ)]
    (saved : Captured query history classOf version before) (now : Cut steps)
    (key : AskKey F (Term σ) (Bindings σ)) : Bool :=
  decide (before ≤ now) && decide (saved.question = key) && checkStamp version now saved.stamp

theorem Captured.accepted_run [DecidableEq F] [DecidableEq (Term σ)] [DecidableEq (Bindings σ)]
    (saved : Captured query history classOf version before) (law : IsVersioning history classOf version)
    {now : Cut steps} {key : AskKey F (Term σ) (Bindings σ)}
    (accepted : saved.accepts now key = true) :
    ReadOnlyQuery.run (history now) (query key) = ReadOnlyQuery.run (history before) (query key) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨earlier, same⟩, valid⟩ := accepted
  apply reuse_sound law earlier
  rw [← same, ← saved.recorded]
  exact (checkStamp_iff _ _ _).mp valid

theorem Captured.accepted_answers [DecidableEq F] [DecidableEq (Term σ)] [DecidableEq (Bindings σ)]
    (saved : Captured query history classOf version before) (law : IsVersioning history classOf version)
    {now : Cut steps} {c : Condition F (Term σ)} {θ : Bindings σ}
    (tabulation : Tabulation F (Term σ)) (accepted : saved.accepts now (.ofCondition c θ) = true) :
    (snapshotAnswers tabulation query (history now)).list c θ =
      (snapshotAnswers tabulation query (history before)).list c θ :=
  congrArg Observation.answer (saved.accepted_run law accepted)

variable {Scope : Type} {n : Nat} [DecidableEq F] [DecidableEq Scope] [DecidableEq V]
  [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

variable (saved : Captured query history classOf version before)
  (now : Cut steps) (entries : List (ScopedCallTable.Entry σ Scope F n)) (scope : Scope)
  (row : Fin n → V) (tabulation : Tabulation F (Term σ))
  (M : Matcher (Term σ) V (Bindings σ)) (store : Store V)
  (c : Condition F (Term σ)) (m : PointedMatch V (Bindings σ)) (rest : List (Goal F (Term σ)))

/-- Offer only a completed observation. Falling back leaves the source
question, its bindings, and its continuation untouched. -/
def offer (counts : SnapshotMachine.Outcome (Vector Nat n)) (support : SnapshotMachine.Outcome (Finset (Fin n))) :
    (d : Demand) → Option (Result (PointedMatch V (Bindings σ)) d) :=
  if saved.accepts now (.ofCondition c m.base.bindings) then
    terminal? entries scope row (snapshotAnswers tabulation query (history now)) M store c m rest counts support
  else fun _ => none

theorem rejects (counts : SnapshotMachine.Outcome (Vector Nat n)) (support : SnapshotMachine.Outcome (Finset (Fin n)))
    (rejected : saved.accepts now (.ofCondition c m.base.bindings) = false) (demand : Demand) :
    offer saved now entries scope row tabulation M store c m rest counts support demand = none := by
  simp [offer, rejected]

theorem exhausted_counts_none (partialCounts : Vector Nat n) (support : SnapshotMachine.Outcome (Finset (Fin n))) :
    offer saved now entries scope row tabulation M store c m rest (.exhausted partialCounts) support .count = none := by
  unfold offer
  split
  · change count? entries scope row (snapshotAnswers tabulation query (history now)) M store c m rest
      (.exhausted partialCounts) = none
    unfold count?
    cases selector entries scope c m.base.bindings <;> rfl
  · rfl

variable (program : List (Clause n))

theorem offered_count (law : IsVersioning history classOf version)
    {height : Nat} {values : Vector Nat n} (done : countMachine program height = .quiescent values)
    (support : SnapshotMachine.Outcome (Finset (Fin n)))
    (accepted : saved.accepts now (.ofCondition c m.base.bindings) = true)
    {keys : List (Fin n)} (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversCount entries scope row (snapshotAnswers tabulation query (history before)) program height) :
    offer saved now entries scope row tabulation M store c m rest (countMachine program height) support .count =
      some (solve M (snapshotAnswers tabulation query (history now)) store (.condition c :: rest) m).length := by
  rw [offer, if_pos accepted]
  apply count_agrees_of_perm _ _ _ _ program _ _ _ _ _ done hit
  rw [saved.accepted_answers law tabulation accepted]
  exact admits_count entries scope row _ program hit covered

private theorem current_witness (law : IsVersioning history classOf version)
    (accepted : saved.accepts now (.ofCondition c m.base.bindings) = true)
    {keys : List (Fin n)} (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversSupport entries scope row (snapshotAnswers tabulation query (history before)) program) :
    let A := snapshotAnswers tabulation query (history now)
    (∃ key ∈ keys, (∃ proof, Derives program key proof) ∧
      (!(TableConsumption.continueAt M A store c m rest (row key)).isEmpty) = true) ↔
      ∃ result, result ∈ solve M A store (.condition c :: rest) m := by
  apply ground_witness_iff_of_support
  intro point
  rw [saved.accepted_answers law tabulation accepted]
  exact admits_support entries scope row _ program hit covered point

theorem offered_presence (law : IsVersioning history classOf version)
    (counts : SnapshotMachine.Outcome (Vector Nat n))
    (accepted : saved.accepts now (.ofCondition c m.base.bindings) = true)
    {keys : List (Fin n)} (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversSupport entries scope row (snapshotAnswers tabulation query (history before)) program) :
    offer saved now entries scope row tabulation M store c m rest counts (presenceMachine program n) .presence =
      some true ↔
      ∃ result, result ∈ solve M (snapshotAnswers tabulation query (history now)) store (.condition c :: rest) m := by
  rw [offer, if_pos accepted]
  change present? entries scope row (snapshotAnswers tabulation query (history now)) M store c m rest
    (presenceMachine program n) = some true ↔ _
  rw [present?, hit, Option.bind_some]
  exact (TableConsumption.complete_presence_iff ..).trans
    (current_witness saved now entries scope row tabulation M store c m rest program law accepted hit covered)

theorem offered_absence (law : IsVersioning history classOf version)
    (counts : SnapshotMachine.Outcome (Vector Nat n))
    (accepted : saved.accepts now (.ofCondition c m.base.bindings) = true)
    {keys : List (Fin n)} (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversSupport entries scope row (snapshotAnswers tabulation query (history before)) program) :
    offer saved now entries scope row tabulation M store c m rest counts (presenceMachine program n) .absence =
      some true ↔
      ¬ ∃ result, result ∈ solve M (snapshotAnswers tabulation query (history now)) store (.condition c :: rest) m := by
  rw [offer, if_pos accepted]
  change (present? entries scope row (snapshotAnswers tabulation query (history now)) M store c m rest
    (presenceMachine program n)).map (! ·) = some true ↔ _
  rw [present?, hit, Option.bind_some]
  have negation (result : Option Bool) : result.map (! ·) = some true ↔ result = some false := by
    cases result with
    | none => simp
    | some found => cases found <;> decide
  rw [negation]
  exact (TableConsumption.complete_absence_iff ..).trans
    (not_congr (current_witness saved now entries scope row tabulation M store c m rest program law accepted hit covered))

end Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableRetention
