module

public import Mettapedia.GSLT.LanguageDef.Cost.WholeRedexPurse
public import Mettapedia.GSLT.LanguageDef.LayerCheck
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.SynchronousDecoration

/-!
# The rho calculus with a purse beside the process

Two ways in which the rho calculus has costs, both instances of a purse written into a definition
(`GSLT.LanguageDef.LayeredDefinition`):

* **A purse beside the whole process** (`rhoFuel`). A communication takes one coin, and the rewrite that lets a process
  go on beside others hands the purse on. Up to `@*x = x` and the laws of parallel composition, this is the rho calculus
  in which each step costs one coin, wherever in the process the communication is (`rhoFuel_iff`).
* **A funding beside the signed redex** (`cost_step_iff`), as the Cost construction builds it for synchronous
  communication: the redex pays with its own signature, at its place. This construction has no rewrite that lets a
  process go on beside others.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.PurseBesideProcess

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.RewriteFirings
open Mettapedia.GSLT.LanguageDef.LayeredDefinition
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (avoids)

/-- Fuel for processes, coin by coin. -/
def fuelPurse : Purse where
  pair := "Funded"
  held := "R"
  purseSort := .base "Fuel"
  pairSort := .base "Funded"
  types := ["Coin", "Fuel", "Funded"]
  terms := [
    { label := "Unit", category := "Coin", params := [], syntaxPattern := [.terminal "unit"] },
    { label := "Empty", category := "Fuel", params := [], syntaxPattern := [.terminal "empty"] },
    { label := "Coins", category := "Fuel", params := [.simple "c" (.base "Coin"), .simple "r" (.base "Fuel")],
      syntaxPattern := [.nonTerminal "c", .terminal ".", .nonTerminal "r"] },
    { label := "Funded", category := "Funded", params := [.simple "p" (.base "Proc"), .simple "r" (.base "Fuel")],
      syntaxPattern := [.terminal "<", .nonTerminal "p", .terminal "|", .nonTerminal "r", .terminal ">"] }]

/-- A communication costs one coin, and to let a process go on beside others costs nothing. -/
def cost (rewrite : RewriteRule) : ℕ := if rewrite.name = "Comm" then 1 else 0

def unit : Pattern := .apply "Unit" []

/-- The rho calculus with fuel. -/
def rhoFuel : LanguageDef.Source :=
  layered fuelPurse (fun rewrite => .price "Coins" (List.replicate (cost rewrite) unit)) rhoCalc

def funded (process fuel : Pattern) : Pattern := .apply "Funded" [process, fuel]
def coins (count : ℕ) : Pattern := fuel "Coins" "Empty" unit count

/-- **The text.** A communication takes a coin off the purse on top, and a process beside others hands the purse on. -/
theorem rhoFuel_rewrites : rhoFuel.rewrites = [
    { rhoCommRewrite with
      typeContext := rhoCommRewrite.typeContext ++ [("R", .base "Fuel")]
      left := funded rhoCommRewrite.left (.apply "Coins" [unit, .fvar "R"])
      right := funded rhoCommRewrite.right (.fvar "R") },
    { name := "ParCong", typeContext := [("R", .base "Fuel"), ("R'", .base "Fuel")],
      premises := [.congruence (funded (.fvar "S") (.fvar "R")) (funded (.fvar "T") (.fvar "R'"))],
      left := funded (.collection .hashBag [.fvar "S"] (some "rest")) (.fvar "R"),
      right := funded (.collection .hashBag [.fvar "T"] (some "rest")) (.fvar "R'") }] := by
  decide +kernel

theorem rhoFuel_valid : rhoFuel.validate = [] := by decide +kernel

/-- The purse can be laid over the rho calculus: it steps at processes only, no condition asks for a step of each
element of a collection, and `@*x = x` says nothing of the words of the purse. -/
theorem rhoFuel_accepted : accepts fuelPurse (fun rewrite => .price "Coins" (List.replicate (cost rewrite) unit))
    "Proc" rhoCalc = true := by decide +kernel

theorem fuel_fits : FitsAll fuelPurse (fun rewrite => .price "Coins" (List.replicate (cost rewrite) unit)) rhoCalc :=
  (accepts_parts rhoFuel_accepted).2.2.1

/-- The words of the purse are new to the rho calculus. -/
theorem fuel_new : New fuelPurse rhoCalc := (accepts_parts rhoFuel_accepted).2.2.2

/-- In a step of the rho calculus exactly one communication fires, however deep it is. -/
theorem fires_once {base : BasePremiseEvaluator} : ∀ {depth : ℕ} {source target : Pattern} {firing : Firing},
    StepFires base rhoCalc depth source target firing → firing.total (fun rewrite _ => cost rewrite) = 1
  | 0, _, _, _, fires => by cases fires
  | depth + 1, _, _, _, fires => by
      cases fires with
      | rewrite listed _ conditions _ =>
        rename_i rewrite _ _ _ _ _
        have two : rewrite = rhoCommRewrite ∨ rewrite = rhoParCongRewrite := by simpa [rhoCalc] using listed
        rcases two with rfl | rfl
        · cases conditions with
          | nil => simp [Firing.total, Firing.totals, cost, rhoCommRewrite]
        · cases conditions with
          | cons first rest =>
            cases first with
            | congruence step _ _ =>
              cases rest with
              | nil =>
                have free : cost rhoParCongRewrite = 0 := by decide +kernel
                simp only [List.append_nil, Firing.total, Firing.totals, free, fires_once step]
                rfl

/-- **The rho calculus with fuel is the rho calculus in which each communication costs one coin.** Up to `@*x = x` and
the laws of parallel composition, `P` with `m` coins goes to `Q` with `n` coins exactly when `P` goes to `Q` in the
rho calculus and `m = n + 1`, wherever in `P` the communication is. -/
theorem rhoFuel_iff (relations : RelationEnv) {P Q : Pattern} {m n : ℕ} (own : avoids fuelPurse.words P = true)
    (own' : avoids fuelPurse.words Q = true) :
    (gsltModuloEquations (engineBasePremises relations) rhoFuel).Step (funded P (coins m)) (funded Q (coins n)) ↔
      (gsltModuloEquations (engineBasePremises relations) rhoCalc).Step P Q ∧ m = n + 1 := by
  have layer := fuel_new.counted_iff (base := engineBasePremises relations) (local_engine relations) (cost := cost)
    (coin := "Coins") (nothing := "Empty") (token := unit) (fun _ => by simp [unit, applyBindings]) fuel_fits
    (by decide) (by decide) (by decide) (count := m) (left := n) own own'
  refine layer.trans ⟨?_, ?_⟩
  · rintro ⟨source, target, depth, firing, starts, fires, ends, counts⟩
    rw [fires_once fires] at counts
    exact ⟨⟨source, target, starts, ⟨depth, fires.holds⟩, ends⟩, by omega⟩
  · rintro ⟨⟨source, target, starts, ⟨depth, step⟩, ends⟩, rfl⟩
    obtain ⟨firing, fires⟩ := exists_stepFires step
    exact ⟨source, target, depth, firing, starts, fires, ends, by rw [fires_once fires]; omega⟩

/-- **Synchronous communication with costs.** Beside a funding, a signed pair of an input and an output communicates
exactly when it does so without, and its signature is the top of the funding; what is below it is left. -/
theorem cost_step_iff {base : BasePremiseEvaluator} (answers : Local base) {depth : ℕ} {term funding target : Pattern} :
    StepAt base Synchronous.communicationDecoration.costWholeLanguage depth
        (.apply GSLT.LanguageDef.costContactConstructorName [term, funding]) target ↔
      ∃ redex signature next tail, term = .apply GSLT.LanguageDef.costSignedConstructorName [redex, signature] ∧
        funding = .apply GSLT.LanguageDef.costFundingConstructorName
          [.apply GSLT.LanguageDef.costTokenStackConsConstructorName [signature, tail]] ∧
          target = .apply GSLT.LanguageDef.costContactConstructorName
            [next, .apply GSLT.LanguageDef.costFundingConstructorName [tail]] ∧
            StepAt base Synchronous.communicationDecoration.signedLanguage depth term next :=
  Synchronous.communicationDecoration.costWhole_step_iff answers

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.PurseBesideProcess
