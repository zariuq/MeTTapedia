module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedCallTable
public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableConsumption
public import Mettapedia.GSLT.Contracts.OccurrenceObservers

/-!
# Serving covered condition calls from a scoped proof table

The scope and hydrated variant select the finite answer keys. A covered call can offer
its materialized bag to the ordinary evaluator, or answer a terminal count or existence query
after specified pure goals. The latter needs no list of proof occurrences. Membership and
multiplicity have different validation obligations: a productive cycle can satisfy the former
while its multiplicities never complete. An unsupported observer gets no answer from this path.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableService

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result)
open ScopedCallTable (Entry Request Same)
open FirstOrderTerms (Bindings)
open TableConsumption
open AnswerTable

variable {σ : LPSignature} {F Scope V : Type} {n : Nat}
  [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq Scope] [DecidableEq F]

def selector (entries : List (Entry σ Scope F n)) (scope : Scope) (c : Condition F (Term σ))
    (bindings : Bindings σ) : Option (List (Fin n)) :=
  ScopedCallTable.select entries (Request.ofCondition scope c bindings)

variable (entries : List (Entry σ Scope F n)) (scope : Scope) (row : Fin n → V)
  (A : Answers F (Term σ) V (Bindings σ)) (program : List (Clause n))

/-- A finite program's explicitly selected proofs cover the source occurrences at this depth.
The obligation is per representative and scoped variant, before evaluating the continuation. -/
def CoversCount (height : Nat) : Prop :=
  ∀ e ∈ entries, ∀ c bindings, Same e.call (Request.ofCondition scope c bindings) →
    (A.list c bindings).Perm (TableAnswers.expand program height e.answers row)

/-- For existence only, the proof program need not preserve the source's multiplicities. -/
def CoversSupport : Prop :=
  ∀ e ∈ entries, ∀ c bindings, Same e.call (Request.ofCondition scope c bindings) →
    ∀ point, point ∈ A.list c bindings ↔
      ∃ key ∈ e.answers, (∃ proof, Derives program key proof) ∧ row key = point

theorem admits_count {c : Condition F (Term σ)} {bindings : Bindings σ} {keys : List (Fin n)}
    (hit : selector entries scope c bindings = some keys) {height : Nat}
    (covered : CoversCount entries scope row A program height) :
    (A.list c bindings).Perm (TableAnswers.expand program height keys row) := by
  obtain ⟨e, inCatalog, same, rfl⟩ := ScopedCallTable.selected_from_variant _ _ hit
  exact covered e inCatalog c bindings same

theorem admits_support {c : Condition F (Term σ)} {bindings : Bindings σ} {keys : List (Fin n)}
    (hit : selector entries scope c bindings = some keys) (covered : CoversSupport entries scope row A program) :
    ∀ point, point ∈ A.list c bindings ↔ ∃ key ∈ keys, (∃ proof, Derives program key proof) ∧ row key = point := by
  obtain ⟨e, inCatalog, same, rfl⟩ := ScopedCallTable.selected_from_variant _ _ hit
  exact covered e inCatalog c bindings same

variable [DecidableEq V] (M : Matcher (Term σ) V (Bindings σ))
  (store : Store V) (c : Condition F (Term σ)) (m : PointedMatch V (Bindings σ)) (rest : List (Goal F (Term σ)))

theorem bag_service_perm (height : Nat) (covered : CoversCount entries scope row A program height) :
    (solve M A store (.condition c :: rest) m).Perm
      (solve M (TableAnswers.conditionService A (selector entries scope) row (countMachine program height))
        store (.condition c :: rest) m) := by
  apply TableAnswers.service_perm
  intro query bindings keys hit
  exact admits_count entries scope row A program hit covered

def count? (status : SnapshotMachine.Outcome (Vector Nat n)) : Option Nat :=
  (selector entries scope c m.base.bindings).bind fun keys =>
    completedCount keys row (continueAt M A store c m rest) status

def present? (status : SnapshotMachine.Outcome (Finset (Fin n))) : Option Bool :=
  (selector entries scope c m.base.bindings).bind fun keys =>
    completedPresence keys row (fun point => !(continueAt M A store c m rest point).isEmpty) status

/-- The direct answer is for observation only. Use `conditionService` if matches will later
be resumed. In particular a count cannot replace an ordered or fuel-sensitive reader. -/
def terminal? (counts : SnapshotMachine.Outcome (Vector Nat n))
    (support : SnapshotMachine.Outcome (Finset (Fin n))) :
    (demand : Demand) → Option (Result (PointedMatch V (Bindings σ)) demand)
  | .count => count? entries scope row A M store c m rest counts
  | .presence => present? entries scope row A M store c m rest support
  | .absence => (present? entries scope row A M store c m rest support).map (! ·)
  | _ => none

theorem count_agrees_of_perm {height : Nat} {values : Vector Nat n}
    (done : countMachine program height = .quiescent values) {keys : List (Fin n)}
    (hit : selector entries scope c m.base.bindings = some keys)
    (perm : (A.list c m.base.bindings).Perm (TableAnswers.expand program height keys row)) :
    count? entries scope row A M store c m rest (countMachine program height) =
      some (solve M A store (.condition c :: rest) m).length := by
  rw [count?, hit, solve_cons_eq]
  change completedCount keys row (continueAt M A store c m rest) (countMachine program height) = _
  rw [completedCount_eq program done keys row _ le_rfl]
  exact congrArg some (perm.flatMap_right _).length_eq.symm

theorem count_agrees {height : Nat} {values : Vector Nat n}
    (done : countMachine program height = .quiescent values) {keys : List (Fin n)}
    (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversCount entries scope row A program height) :
    count? entries scope row A M store c m rest (countMachine program height) =
      some (solve M A store (.condition c :: rest) m).length :=
  count_agrees_of_perm entries scope row A program M store c m rest done hit
    (admits_count entries scope row A program hit covered)

private theorem nonempty_iff_has {α : Type} (values : List α) :
    (!values.isEmpty) = true ↔ ∃ value, value ∈ values := by
  cases values <;> simp

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq Scope] [DecidableEq F] in
theorem ground_witness_iff_of_support {keys : List (Fin n)}
    (support : ∀ point, point ∈ A.list c m.base.bindings ↔
      ∃ key ∈ keys, (∃ proof, Derives program key proof) ∧ row key = point) :
    (∃ key ∈ keys, (∃ proof, Derives program key proof) ∧ (!(continueAt M A store c m rest (row key)).isEmpty) = true) ↔
      ∃ result, result ∈ solve M A store (.condition c :: rest) m := by
  rw [solve_cons_eq]
  constructor
  · rintro ⟨key, hkey, derives, success⟩
    obtain ⟨result, inTail⟩ := (nonempty_iff_has _).mp success
    exact ⟨result, List.mem_flatMap.mpr ⟨row key, (support _).mpr ⟨key, hkey, derives, rfl⟩, inTail⟩⟩
  · rintro ⟨result, member⟩
    obtain ⟨point, inCall, inTail⟩ := List.mem_flatMap.mp member
    obtain ⟨key, hkey, derives, rfl⟩ := (support _).mp inCall
    exact ⟨key, hkey, derives, (nonempty_iff_has _).mpr ⟨result, inTail⟩⟩

theorem ground_witness_iff {keys : List (Fin n)}
    (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversSupport entries scope row A program) :
    (∃ key ∈ keys, (∃ proof, Derives program key proof) ∧ (!(continueAt M A store c m rest (row key)).isEmpty) = true) ↔
      ∃ result, result ∈ solve M A store (.condition c :: rest) m :=
  ground_witness_iff_of_support row A program M store c m rest
    (admits_support entries scope row A program hit covered)

theorem presence_agrees {keys : List (Fin n)}
    (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversSupport entries scope row A program) :
    present? entries scope row A M store c m rest (presenceMachine program n) = some true ↔
      ∃ result, result ∈ solve M A store (.condition c :: rest) m := by
  simp only [present?, hit, Option.bind_some]
  exact (complete_presence_iff ..).trans (ground_witness_iff entries scope row A program M store c m rest hit covered)

theorem absence_agrees {keys : List (Fin n)}
    (hit : selector entries scope c m.base.bindings = some keys)
    (covered : CoversSupport entries scope row A program) :
    present? entries scope row A M store c m rest (presenceMachine program n) = some false ↔
      ¬ ∃ result, result ∈ solve M A store (.condition c :: rest) m := by
  simp only [present?, hit, Option.bind_some]
  exact (complete_absence_iff ..).trans
    (not_congr (ground_witness_iff entries scope row A program M store c m rest hit covered))

end Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableService
