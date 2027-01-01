module

public import Mettapedia.GSLT.Compilation.SortedRootObservation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.JudgmentControls

/-! # The two-sorted root observation of the authored Coins language

The public homogeneous elaborator requires a rule's two sides at one sort.
The authored observations of a coin return a side. Their root compiler emits
three ordinary Transform rules. A checked Coin input admits exactly the
Side observations specified by those rules.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option cbv.maxSteps 1000000

namespace Mettapedia.GSLT.Compilation.CoinsObservation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open JudgmentControls (heads tails toss showing tossRule showRule coin side)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RootRewritesOnTheStep (encode)
open Step.Bridges.Machines.Table (successors Schema)

#module_file "../../../artifacts/oslf-languages/Coins.module"

/-- Ordinary module composition and representation, before homogeneous sort inference. -/
def authoredRows : Except Error LanguageDef.Source := withEntry Coins.library Coins.module fun title v => .ok (represent title v)
def source : LanguageDef.Source := module_language_view% authoredRows.toOption

theorem loaded : authoredRows.toOption = some source := by decide +kernel

theorem same_judgment_language : source = {JudgmentControls.coins with «name» := "Coins.Coins"} := by decide +kernel

theorem authored_rules : source.rewrites = [tossRule "TossH" heads,tossRule "TossT" tails,showRule] := by decide +kernel

theorem homogeneous_refusal : (match Coins.language with
    | .error (.ruleSort "Reveal" (.illSorted "s" (.base "Side") (.base "Coin"))) => true
    | _ => false) = true := by decide +kernel

def schemas : List Schema := (RootRewritesOnTheStep.compile source).toOption.getD []

theorem compiled : RootRewritesOnTheStep.compile source = .ok schemas := by
  have yes : (RootRewritesOnTheStep.compile source).toOption.isSome = true := by decide +kernel
  unfold schemas
  cases h : RootRewritesOnTheStep.compile source with
  | error err => rw [h] at yes; contradiction
  | ok rows => rfl

theorem three_rules : schemas.length = 3 := by decide +kernel

abbrev RawStep := Step (engineBasePremises RelationEnv.empty) source

/-- All raw root moves, including those on inputs outside the Coin fibre. -/
theorem root_cases (p q : Pattern) :
    RawStep p q ↔ (p = toss ∧ (q = heads ∨ q = tails)) ∨ p = showing q := by
  have plain := RootRewritesOnTheStep.compile_plain compiled
  constructor
  · intro step
    obtain ⟨rule,mem,b,hs,ht⟩ := sides_of_step plain (fun r hr => by
      rw [authored_rules] at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide +kernel) step
    rw [authored_rules] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Or.inl ⟨by simpa [tossRule,toss,applyBindings] using hs,
        Or.inl (by simpa [tossRule,heads,applyBindings] using ht)⟩
    · exact Or.inl ⟨by simpa [tossRule,toss,applyBindings] using hs,
        Or.inr (by simpa [tossRule,tails,applyBindings] using ht)⟩
    · apply Or.inr
      rw [ht]
      simpa [showing,showRule,applyBindings] using hs
  · rintro (⟨rfl,rfl | rfl⟩ | rfl)
    · simpa [tossRule,toss,heads,applyBindings] using step_of_instance (relEnv := RelationEnv.empty) plain
        (rule := tossRule "TossH" heads) (by rw [authored_rules]; simp)
        (by decide +kernel) (by decide +kernel) (by simp [tossRule,heads,freeVars]) []
    · simpa [tossRule,toss,tails,applyBindings] using step_of_instance (relEnv := RelationEnv.empty) plain
        (rule := tossRule "TossT" tails) (by rw [authored_rules]; simp)
        (by decide +kernel) (by decide +kernel) (by simp [tossRule,tails,freeVars]) []
    · simpa [showRule,showing,applyBindings] using step_of_instance (relEnv := RelationEnv.empty) plain
        (rule := showRule) (by rw [authored_rules]; simp)
        (by decide +kernel) (by decide +kernel) (by simp [showRule,showing,freeVars]) [("s",q)]

def program : SortedRootObservation.Program := ⟨source,schemas,compiled⟩

/-- All encoded rows of the existing root program on a checked Coin input. -/
abbrev rows := program.rows coin

/-- The public two-sorted observation returns decoded Side terms. -/
abbrev answers := program.answers coin side

theorem rows_iff (p : Pattern) (row : NamesOnTheStep.Expr) :
    row ∈ rows p ↔ CarrierTyped source coin p ∧ ∃ q, row = encode q ∧
        ((p = toss ∧ (q = heads ∨ q = tails)) ∨ p = showing q) := by
  rw [rows,program.rows_iff RelationEnv.empty]
  constructor
  · rintro ⟨src,q,h,rfl⟩
    exact ⟨src,q,rfl,(root_cases p q).mp h⟩
  · rintro ⟨src,q,rfl,h⟩
    exact ⟨src,q,(root_cases p q).mpr h,rfl⟩

theorem answers_iff (p q : Pattern) : q ∈ answers p ↔
    CarrierTyped source coin p ∧ CarrierTyped source side q ∧
      ((p = toss ∧ (q = heads ∨ q = tails)) ∨ p = showing q) := by
  rw [answers,program.answers_iff RelationEnv.empty]
  exact and_congr_right (fun _ => and_congr_right (fun _ => root_cases p q))

/-- The nonbinding Show slot checks its one child at Side. -/
private theorem show_check (q : Pattern) :
    checkCarrierTyped source coin (showing q) = checkCarrierTyped source side q := by
  simp [checkCarrierTyped,showing,source,coin,side,CarrierWellSorted.checkHasType,
    CarrierWellSorted.checkArgumentsHaveTypes,WellSorted.checkScopeSafeAt,
    WellSorted.matchesParameterRepresentation?,WellSorted.parameterType?,WellSorted.usesBareCollection?,
    WellSorted.isObjectPattern,WellSorted.isObjectPatternList,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList,List.any]

private def collectionSlot (r : GrammarRule) : Bool :=
  match r.bareParams with
  | [.simple _ (.collection _ _)] => true
  | _ => false

private theorem coin_head {p : Pattern} {ty : TypeExpr}
    (typed : CarrierWellSorted.HasType source WellSorted.FreeTypeContext.empty [] p ty)
    (atCoin : ty = coin) (object : WellSorted.isObjectPattern p = true) :
    p = toss ∨ ∃ v, p = showing v := by
  cases typed with
  | bvar hb => simp at hb
  | fvar hf => simp [WellSorted.FreeTypeContext.empty] at hf
  | builtinAtom ha =>
    obtain ⟨d,hd,_,accepts⟩ := ha
    have ast : source.types.all (fun decl => decl.carrier == .ast) = true := by decide +kernel
    have carrier : d.carrier = .ast := beq_iff_eq.mp (List.all_eq_true.mp ast d hd)
    rw [carrier] at accepts
    contradiction
  | @constructor _ r args mem _ typedArgs =>
    have category : r.category = "Coin" := TypeExpr.base.inj atCoin
    have choices : source.terms.filter (fun r => r.category == "Coin") =
        [JudgmentControls.constantRule "Toss" "Coin",JudgmentControls.unaryRule "Show" "Coin" "s" "Side"] := by decide +kernel
    have found : r ∈ source.terms.filter (fun r => r.category == "Coin") :=
      List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr category⟩
    rw [choices] at found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl
    · cases typedArgs
      exact Or.inl rfl
    · cases typedArgs with
      | cons _ _ _ rest =>
        cases rest
        exact Or.inr ⟨_,rfl⟩
  | lambda => cases atCoin
  | multiLambda => cases atCoin
  | «subst» => simp [WellSorted.isObjectPattern] at object
  | collection => cases atCoin
  | @collectionConstructor _ r _ _ _ _ _ mem bare _ =>
    have simple : source.terms.all (fun r => !collectionSlot r) = true := by decide +kernel
    have := List.all_eq_true.mp simple r mem
    simp [collectionSlot,bare] at this

private theorem side_fibre {q : Pattern} (typed : CarrierTyped source side q) : q = heads ∨ q = tails := by
  have sides := mem_constants_of_carrierTyped (sort := "Side") (by decide +kernel) typed
  have literals : constants source "Side" = [heads,tails] := by decide +kernel
  rw [literals] at sides
  simpa using sides

/-- All closed inputs of the observation are covered by these three cases. -/
theorem coin_fibre (p : Pattern) :
    CarrierTyped source coin p ↔ p = toss ∨ p = showing heads ∨ p = showing tails := by
  constructor
  · intro h
    rcases coin_head h.1 rfl h.2.2.1 with root | ⟨q,rfl⟩
    · exact Or.inl root
    · have inner := checkCarrierTyped_eq_true_iff.mpr h
      rw [show_check] at inner
      rcases side_fibre (checkCarrierTyped_eq_true_iff.mp inner) with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> decide +kernel

/-- Every returned row has an actual Side inhabitant, and the closed side
fibre contains exactly the two constants. -/
theorem rows_are_sides {p : Pattern} {row : NamesOnTheStep.Expr} (member : row ∈ rows p) :
    ∃ q, row = encode q ∧ CarrierTyped source side q ∧ (q = heads ∨ q = tails) := by
  obtain ⟨input,q,hrow,move⟩ := (rows_iff p row).mp member
  have typed : CarrierTyped source side q := by
    rcases move with ⟨_,rfl | rfl⟩ | rfl
    · decide +kernel
    · decide +kernel
    · apply checkCarrierTyped_eq_true_iff.mp
      rw [←show_check]
      exact checkCarrierTyped_eq_true_iff.mpr input
  exact ⟨q,hrow,typed,side_fibre typed⟩

/-- The selected output sort retains every raw result from a valid input. -/
theorem rows_exactly_answers (p : Pattern) (row : NamesOnTheStep.Expr) :
    row ∈ rows p ↔ ∃ q ∈ answers p, row = encode q := by
  constructor
  · intro member
    obtain ⟨q,rfl,out,_⟩ := rows_are_sides member
    obtain ⟨src,v,h,move⟩ := (rows_iff p _).mp member
    obtain rfl := RootRewritesOnTheStep.encode_injective h
    exact ⟨_,(answers_iff p _).mpr ⟨src,out,move⟩,rfl⟩
  · rintro ⟨q,member,rfl⟩
    obtain ⟨src,_,move⟩ := (answers_iff p q).mp member
    exact (rows_iff p _).mpr ⟨src,q,rfl,move⟩

/-- At a state displaying this input row, the decoded answers are exactly
the two-sorted observations of one firing of the installed three rules. -/
theorem answers_firing {p q : Pattern} {state : SState Nat} (reads : ReadsBag state {encode p}) :
    q ∈ answers p ↔ CarrierTyped source coin p ∧ CarrierTyped source side q ∧
    ∃ firing : RuleSyntax.Firing Nat E (RuleSyntax.Program.ofList (rootRules schemas)) state.frame,
      ∃ admitted : (schematicStep Nat (rootRules schemas)).Admits firing,
        ReadsBag ((schematicStep Nat (rootRules schemas)).result firing admitted) {encode q} :=
  program.answers_iff_firing reads

theorem toss_answers : answers toss = [heads,tails] := by decide_cbv

theorem reveal_answers : answers (showing heads) = [heads] ∧ answers (showing tails) = [tails] := by decide_cbv

theorem has_answer {p : Pattern} (typed : CarrierTyped source coin p) : answers p ≠ [] := by
  rcases (coin_fibre p).mp typed with rfl | rfl | rfl <;> simp [toss_answers,reveal_answers.1,reveal_answers.2]

theorem wrong_source : answers heads = [] := by decide_cbv

/-- Without the input sort check the raw rule also reveals a natural number. -/
theorem wrong_payload : answers (showing JudgmentControls.zero) = [] ∧
    successors schemas (encode (showing JudgmentControls.zero)) = [encode JudgmentControls.zero] := by decide_cbv

theorem wrong_output_sort : program.answers coin (.base "Nat") toss = [] := by decide_cbv

/-- The same query accepts the explicit root reading and retains the
original homogeneous diagnostic when called with the ordinary reading. -/
theorem original_query (p : Pattern) :
    SortedRootObservation.run authoredRows coin side p = .ok (answers p) := by
  have ok : authoredRows = .ok source := by
    cases h : authoredRows with
    | error err => have := loaded; rw [h] at this; contradiction
    | ok l =>
      have same := loaded
      rw [h] at same
      exact congrArg Except.ok (Option.some.inj same)
  rw [ok]
  exact SortedRootObservation.run_ok program coin side p

theorem ordinary_query (p : Pattern) :
    SortedRootObservation.run Coins.language coin side p =
      .error (.source (.ruleSort "Reveal" (.illSorted "s" side coin))) := by
  have expected : Coins.language = .error (.ruleSort "Reveal" (.illSorted "s" side coin)) := by rfl
  rw [expected]
  rfl

end Mettapedia.GSLT.Compilation.CoinsObservation
