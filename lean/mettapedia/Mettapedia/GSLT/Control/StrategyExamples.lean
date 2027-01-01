module

public import Mettapedia.GSLT.LanguageDef.Authoring
public import Mettapedia.GSLT.Control.Strategies
public import Mettapedia.GSLT.Control.StrategyModeExamples
public import Mettapedia.GSLT.Control.PairedComparisonControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls

/-! # A controlled language with the same underlying toss rules

The first catalogue gives the caller the decision to toss. The second
gives it the ability to select a face. Both have the same guest steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyLayer

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.LanguageDef.ExtensionComposition

namespace Example

open JudgmentControls (constantRule tossRule heads tails)

def coinGame : LanguageDef.Source :=
  { name := "TossGame", types := ["Face"],
    terms := [constantRule "H" "Face",constantRule "T" "Face",constantRule "Toss" "Face"],
    equations := [], rewrites := [tossRule "TossH" heads, tossRule "TossT" tails] }

def core : CoreLanguageDef := coinGame.toCore.toOption.get (by decide +kernel)

def tossBoth : LanguageDef strategies :=
  languageDef! (core) with layer (strategies) {
    [.command "toss" ⟨0,by decide⟩, .command "toss" ⟨1,by decide⟩] }

def chooseFace : LanguageDef strategies :=
  languageDef! (core) with layer (strategies) {
    [.command "heads" ⟨0,by decide⟩, .command "tails" ⟨1,by decide⟩] }

def written : LanguageDef declarations :=
  languageDef! (coinGame) with layer (declarations) {
    [.rule "toss" "TossH", .rule "toss" "TossT"] }

theorem resolve_both :
    read core [.rule "toss" "TossH", .rule "toss" "TossT"] = some tossBoth.extension := by
  have h : matchingRules core "TossH" = [⟨0,by decide⟩] := by decide +kernel
  have t : matchingRules core "TossT" = [⟨1,by decide⟩] := by decide +kernel
  simp only [read,List.mapM_cons,issue,h,t,List.mapM_nil]
  rfl

theorem install_both : install written = .ok tossBoth := by
  apply (install_iff tossBoth written).mpr
  refine ⟨?_,resolve_both,(disjoint_iff tossBoth).mp (by decide +kernel)⟩
  change coinGame.toCore = .ok core
  have fromOption {α ε : Type} (x : Except ε α) (h : x.toOption.isSome) :
      x = .ok (x.toOption.get h) := by
    cases x with
    | error _ => contradiction
    | ok _ => rfl
  exact fromOption _ _

theorem double_grant :
    (match install (languageDef! (coinGame) with layer (declarations) {
        [.rule "toss" "TossH", .rule "heads" "TossH"] }) with
      | .error (.inr .overlapping) => true
      | _ => false) = true := by decide +kernel

theorem unresolved_label :
    (match install (languageDef! (coinGame) with layer (declarations) {
        [.rule "toss" "Missing"] }) with
      | .error (.inr .unresolved) => true
      | _ => false) = true := by decide +kernel

inductive Point where | outside | h | t
  deriving DecidableEq

open Point

def edges : Point → List (Rule core × Point)
  | outside => [(⟨0,by decide⟩,h),(⟨1,by decide⟩,t)]
  | _ => []

def region := [outside,h,t]

theorem same_moves :
    (∀ x y, (∃ a, (table tossBoth.extension edges (· == h)).step x a y) ↔
      (∃ a, (table chooseFace.extension edges (· == h)).step x a y)) :=
  fun x y => (underlying_after_attachment tossBoth edges _ x y).trans
    (underlying_after_attachment chooseFace edges _ x y).symm

theorem control_matters :
    outside ∉ (table tossBoth.extension edges (· == h)).regionAt region 3 ∧
    outside ∈ (table chooseFace.extension edges (· == h)).regionAt region 3 := by decide +kernel

theorem absent_label : issue core (.rule "toss" "Missing") = none := by
  rfl


theorem can_and_cannot :
    (¬ ∃ p, forces tossBoth edges (· == h) outside p) ∧
       ∃ p, forces chooseFace edges (· == h) outside p := by
  have closed (d : LanguageDef strategies) (out : Point → List (Rule d.base × Point)) :
      (table d.extension out (· == h)).Closed region := by
    intro _ _ _ _ target _
    cases target <;> simp [region]
  have conclusion (d : LanguageDef strategies) (out : Point → List (Rule d.base × Point)) :
      outside ∈ (table d.extension out (· == h)).regionAt region region.length ↔
        ∃ p, forces d out (· == h) outside p :=
    ((table d.extension out (· == h)).exact_at region (closed d out) (by simp [region])).trans
      (Commands.winning_iff _ _ _)
  exact ⟨fun win => control_matters.1 ((conclusion _ _).mpr win),
    (conclusion _ _).mp control_matters.2⟩

/-- Two states seen through the same signal. At `outside` the first
rule requires the controller's command. At `t` the second rule can
fire by itself, retaining the two occurrences. -/
def oneCommand : LanguageDef strategies :=
  enrich core [.command "pass" ⟨0,by decide⟩]

def passages : Point → List (Rule core × Point)
  | outside => [(⟨0,by decide⟩,h)]
  | t => [(⟨1,by decide⟩,h),(⟨1,by decide⟩,h)]
  | h => []

theorem same_signal :
    let T := table oneCommand.extension passages (· == h)
    Commands.Memory.ready T.step (· = h) {outside,t} (some "pass") ∧
    T.replies t (some "pass") = [h,h] ∧
    ¬ Commands.Memory.ready T.step (· = h) {outside,t} none := by
  intro T
  refine ⟨?_,by decide +kernel,?_⟩
  · intro x member _
    rcases (show x = outside ∨ x = t from member) with rfl | rfl <;>
      exact ⟨h,by decide +kernel,by decide +kernel⟩
  · intro allowed
    obtain ⟨_,possible,_⟩ := allowed outside (by simp) (by decide)
    exact (by decide +kernel : none ∉ T.menu outside) possible

open AuthoredEvaluation AuthoredEvaluation.Named

def runBlock : StrategyBlock :=
  .named ⟨"Run","TossGame",[("H",0),("T",0)],[]⟩

def queryPlan : QuestionPlan :=
  ⟨[⟨"side",[some "x",none]⟩],none,[(some "side",[.word "all"]),(none,[.word "first"])]⟩

def queryBlock : StrategyBlock :=
  .structural "Run" "TossGame" [] (.questions queryPlan)

/-- One name with two uses, both over the same checked base. -/
def twoUses : LanguageDef strategies :=
  languageDef! (core) with layer (strategies) {
    [.block queryBlock (by decide), .block runBlock (by decide)] }

theorem separate_uses :
    (search twoUses "Run").toOption = some queryPlan ∧
    (evaluation twoUses "Run").toOption.isSome = true ∧
    GivenAnswers.wanted queryPlan "side" = some .all ∧
    GivenAnswers.wanted queryPlan "another" = some .first := by
  decide +kernel

theorem repeated_evaluation :
    (evaluation (enrich core (List.append (α := Entry core) twoUses.extension twoUses.extension)) "Run").toOption.isSome = false := by
  decide +kernel

theorem cross_language_refused :
    issue core (.attached (runBlock.renameTheory (fun _ => "Another"))) = none := by
  rfl

/-- Repeated proofs agree on existence and disagree on multiplicity.
One answer still distinguishes satisfaction from exhaustion. -/
theorem first_observations :
    let rows := ["H","H"]
    (AnswerDemand.first.observe rows .complete).answers ≠ [] ∧
    (AnswerDemand.first.observe rows .complete).answers ≠
       (AnswerDemand.all.observe rows .complete).answers ∧
    (AnswerDemand.first.observe ["H"] .complete).answers =
       (AnswerDemand.all.observe ["H"] .complete).answers ∧
    AnswerDemand.first.observe ["H"] .complete ≠ AnswerDemand.all.observe ["H"] .complete := by
  decide +kernel

open Comparison.Controls

/-- A later definition names the earlier one. Unfolding it first
exposes the shared head before either side needs its definition. -/
def aliases := pairs [(0,0,.var 7),(1,1,.name 0)]

theorem order_deadline :
    (aliases.order .later).answer 8 (.name 0) (.name 1) = none ∧
    (aliases.order .later).answer 9 (.name 0) (.name 1) = some true ∧
    (aliases.order .earlier).answer 12 (.name 0) (.name 1) = none ∧
    (aliases.order .earlier).answer 13 (.name 0) (.name 1) = some true := by
  decide +kernel

theorem order_site :
    let q : Comparison.Question Term Key := .ends (.stuck (.name 0) []) (.stuck (.name 1) [])
    (aliases.order .earlier).next q ≠ (aliases.order .later).next q ∧
    (aliases.order .earlier).next (.ends (.stuck (.name 0) []) (.stuck (.name 0) [])) =
      (aliases.order .later).next (.ends (.stuck (.name 0) []) (.stuck (.name 0) [])) := by
  decide +kernel

end Example
end Mettapedia.GSLT.Control.StrategyLayer
