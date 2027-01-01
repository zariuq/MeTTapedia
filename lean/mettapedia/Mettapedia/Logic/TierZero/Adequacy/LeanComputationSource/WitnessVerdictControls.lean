module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WitnessVerdicts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremProposalControls

/-!
# An added witness question and an order that cannot be changed

The same proposition is submitted first with a proof and then with a
sort in place of that proof. A separate example uses a local proof
of False to separate a mismatch from a disproof of the statement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WitnessVerdicts.Controls

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypeGeneration
open TheoremProposals.Controls (statement prop witness proven laws)
open EliminationInversion (empty_regular empty_sort_forallE_false)
open Mettapedia.Machines.DecisionOrder
open Rounds (Query schedule)

local notation "F" => Finding Theory.empty 0 _root_.Lean.DefinitionSafety.safe

def mismatch : F [] prop statement :=
  compare (B := .sort (.succ .zero)) empty_regular.generation laws.inversion .initial
    .sort (empty_sort_forallE_false (P := TheoremProposals.Controls.names) .initial)

theorem true_claim :
    Revision.Derives .empty 0 .safe [] witness witness statement ∧
      ¬ Revision.Derives .empty 0 .safe [] prop prop statement :=
  ⟨proven.2,mismatch.incompatible rfl⟩

/-- Only the second round has sufficient work in this example. -/
def search : Query → Option (F [] prop statement)
  | .witness n => if 8 ≤ n then some mismatch else none
  | _ => none

theorem absent :
    (schedule false [] [] 1 9).findSome? search = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro q h
  cases q with
  | witness n => simp [schedule,Rounds.absent] at h
  | _ => rfl

theorem extra :
    (schedule true [] [] 1 9).findSome? search = some mismatch := by
  have limits : Rounds.allowances 1 9 = [1,8] := by
    rw [Rounds.allowances,ite_eq_left (by decide),Rounds.allowances,ite_eq_left (by decide),
      Rounds.allowances,ite_eq_right (by decide)]
    rfl
  rw [schedule,limits]
  rfl

theorem earlier_success (ns : List Query) :
    (schedule true [.ordered 1] ns 1 9).findSome?
      (fun q => if q = .ordered 1 then some (Finding.typed (v := witness) statement proven.2 Path.same)
        else none) = some (.typed statement proven.2 Path.same) := by
  simp [schedule]

def contradictory := [LocalDecl.cdecl falseExpr]

def assumed : F contradictory (.bvar 0) falseExpr :=
  .typed falseExpr (.bvar .zeroC) .same

def competing : Query → Option (F contradictory (.bvar 0) falseExpr)
  | .ordered _ => some assumed
  | .diagnose _ => some (identity ..)
  | _ => none

/-- Even a well-formed local hypothesis can contradict the intended
interpretation. Both purported answers below have actual terms. -/
theorem order_matters :
    ReadbackTerms.Entered .introduced 0 TheoremProposals.Controls.names .empty .safe contradictory ∧
    ¬ preserves [.ordered 1,.diagnose 1] [.diagnose 1,.ordered 1] competing Finding.accepted := by
  refine ⟨.formed .initial (absurd_type ..),?_⟩
  intro stable
  obtain ⟨b,answer,equals⟩ := stable (a := assumed) rfl
  have forced : b = identity .. := Option.some.inj answer.symm
  subst b
  contradiction

theorem no_comparison (a : F contradictory (.bvar 0) falseExpr) : ¬ a.comparison :=
  fun hit => a.incompatible hit (assumed.accepts rfl)

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.WitnessVerdicts.Controls
