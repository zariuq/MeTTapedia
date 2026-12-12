module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies
public import Mettapedia.Data.List.OptionMapMReflection

/-!
# Evidence for a completed recursive type family

Argument inference is eager. Every eligible actual type contributes
its complete comparison word, and every reached binding contributes
its complete continuation word. A rejection requires the concatenated
comparison word to be empty, not an unfinished comparison.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Data.List (option_mapM_iff_forall₂ option_mapM_relation option_mapM_input option_mapM_of_forall₂)
open HEOrderedApplicability (Inferred)
open TypeReadSupply (Supply)

mutual

inductive ArgumentWord {Presentation : Type} (matcher : Matcher Presentation) (expression arrow range : Atom) :
    Nat → Presentation → List (ChildFamily × Atom) → List Inferred → Prop where
  | rangeType (position : Nat) (state : Presentation) :
      ArgumentWord matcher expression arrow range position state [] [.type (matcher.read state range)]
  | kept {position state child family formal later word} :
      acceptsByShape child formal family = true →
      ArgumentWord matcher expression arrow range (position + 1) state later word →
      ArgumentWord matcher expression arrow range position state (((child,family),formal) :: later) word
  | childDiagnostics {position state child family formal later} :
      acceptsByShape child formal family ≠ true → (validTypes family).isEmpty = true →
      ArgumentWord matcher expression arrow range position state (((child,family),formal) :: later) family
  | rejected {position state child family formal later comparisons} :
      acceptsByShape child formal family ≠ true → (validTypes family).isEmpty ≠ true →
      List.Forall₂ (fun actual word => matcher.reduced state actual formal = some word) (validTypes family) comparisons →
      comparisons.flatten.isEmpty = true →
      ArgumentWord matcher expression arrow range position state (((child,family),formal) :: later)
        ((validTypes family).map fun actual => .failure arrow (mkError expression (.badArgType position formal actual)))
  | compared {position state child family formal later comparisons words} :
      acceptsByShape child formal family ≠ true → (validTypes family).isEmpty ≠ true →
      List.Forall₂ (fun actual word => matcher.reduced state actual formal = some word) (validTypes family) comparisons →
      comparisons.flatten.isEmpty ≠ true →
      ArgumentContinuationWords matcher expression arrow range (position + 1) later comparisons.flatten words →
      ArgumentWord matcher expression arrow range position state (((child,family),formal) :: later) words.flatten

inductive ArgumentContinuationWords {Presentation : Type} (matcher : Matcher Presentation) (expression arrow range : Atom) :
    Nat → List (ChildFamily × Atom) → List Presentation → List (List Inferred) → Prop where
  | nil (position : Nat) (pending : List (ChildFamily × Atom)) :
      ArgumentContinuationWords matcher expression arrow range position pending [] []
  | cons {position pending state states word words} :
      ArgumentWord matcher expression arrow range position state pending word →
      ArgumentContinuationWords matcher expression arrow range position pending states words →
      ArgumentContinuationWords matcher expression arrow range position pending (state :: states) (word :: words)

end

private theorem continuations_iff {Presentation : Type} (matcher : Matcher Presentation) (expression arrow range : Atom)
    (position : Nat) (pending : List (ChildFamily × Atom)) (states : List Presentation) (words : List (List Inferred)) :
    ArgumentContinuationWords matcher expression arrow range position pending states words ↔
      List.Forall₂ (fun state word => ArgumentWord matcher expression arrow range position state pending word) states words := by
  induction states generalizing words with
  | nil =>
    constructor
    · intro reached
      cases reached
      exact .nil
    · intro reached
      cases reached
      exact .nil position pending
  | cons state rest ih =>
    constructor
    · intro reached
      cases reached with
      | cons first later => exact .cons first (ih _ |>.mp later)
    · intro reached
      cases reached with
      | cons first later => exact .cons first (ih _ |>.mpr later)

theorem argument_word_iff {Presentation : Type} (matcher : Matcher Presentation) (expression arrow range : Atom)
    (position : Nat) (state : Presentation) (pending : List (ChildFamily × Atom)) (word : List Inferred) :
    argumentTypes matcher expression arrow range position state pending = some word ↔
      ArgumentWord matcher expression arrow range position state pending word := by
  induction pending generalizing position state word with
  | nil =>
    constructor
    · intro read
      have fixed := Option.some.inj read
      subst word
      exact .rangeType position state
    · intro read
      cases read
      rfl
  | cons first later ih =>
    obtain ⟨⟨child,family⟩,formal⟩ := first
    have comparisonGraph (words : List (List Presentation)) :
        (validTypes family).mapM (fun actual => matcher.reduced state actual formal) = some words ↔
          List.Forall₂ (fun actual results => matcher.reduced state actual formal = some results) (validTypes family) words :=
      option_mapM_iff_forall₂ _ _ _
    have continuationGraph (states : List Presentation) (words : List (List Inferred)) :
        states.mapM (fun reached => argumentTypes matcher expression arrow range (position + 1) reached later) = some words ↔
          ArgumentContinuationWords matcher expression arrow range (position + 1) later states words :=
      (option_mapM_relation _ _ (fun reached results => ih (position + 1) reached results) _ _).trans
        (continuations_iff ..).symm
    constructor
    · intro read
      by_cases held : acceptsByShape child formal family = true
      · exact .kept held ((ih ..).mp (by simpa only [argumentTypes,ite_eq_left held] using read))
      by_cases empty : (validTypes family).isEmpty = true
      · have fixed : family = word := Option.some.inj (by simpa only [argumentTypes,ite_eq_right held,ite_eq_left empty] using read)
        subst word
        exact .childDiagnostics held empty
      simp only [argumentTypes,ite_eq_right held,ite_eq_right empty,Option.bind_eq_bind] at read
      obtain ⟨comparisons,finished,continues⟩ := Option.bind_eq_some_iff.mp read
      by_cases noMatch : comparisons.flatten.isEmpty = true
      · rw [ite_eq_left noMatch] at continues
        cases Option.some.inj continues
        exact .rejected held empty ((comparisonGraph comparisons).mp finished) noMatch
      · rw [ite_eq_right noMatch] at continues
        obtain ⟨words,visited,rfl⟩ := Option.map_eq_some_iff.mp continues
        exact .compared held empty ((comparisonGraph comparisons).mp finished) noMatch
          ((continuationGraph comparisons.flatten words).mp visited)
    · intro source
      cases source with
      | kept held tail => simpa only [argumentTypes,ite_eq_left held] using (ih ..).mpr tail
      | childDiagnostics needs empty => simp only [argumentTypes,ite_eq_right needs,ite_eq_left empty]
      | rejected needs hasType compared noMatch =>
        simp only [argumentTypes,ite_eq_right needs,ite_eq_right hasType,Option.bind_eq_bind, (comparisonGraph _).mpr compared,
          Option.bind_some,ite_eq_left noMatch]
      | compared needs hasType compared nonempty tail =>
        simp only [argumentTypes,ite_eq_right needs,ite_eq_right hasType,Option.bind_eq_bind, (comparisonGraph _).mpr compared,
          Option.bind_some,ite_eq_right nonempty,(continuationGraph _ _).mpr tail,Option.map_some]

theorem unfinished_comparison_blocks_argument {Presentation : Type} (matcher : Matcher Presentation)
    (expression arrow range child formal : Atom) (family : List Inferred) (position : Nat) (state : Presentation)
    (later : List (ChildFamily × Atom)) {actual : Atom}
    (needs : acceptsByShape child formal family = false) (present : actual ∈ validTypes family)
    (unfinished : matcher.reduced state actual formal = none) :
    argumentTypes matcher expression arrow range position state (((child,family),formal) :: later) = none := by
  have hasTypes : (validTypes family).isEmpty = false := by
    cases shapes : validTypes family with
    | nil => rw [shapes] at present; cases present
    | cons first rest => simp
  have blocked : (validTypes family).mapM (fun type_ => matcher.reduced state type_ formal) = none := by
    cases visit : (validTypes family).mapM (fun type_ => matcher.reduced state type_ formal) with
    | none => rfl
    | some words =>
      obtain ⟨_,complete⟩ := option_mapM_input _ _ visit actual present
      rw [unfinished] at complete
      cases complete
  simp only [argumentTypes, needs, hasTypes, Bool.false_eq_true, ite_false, Option.bind_eq_bind, blocked, Option.bind_none]

theorem completed_expression_checks_all_arrows {Key Reply Presentation : Type} (read : Key → Reply)
    (source : SourceReads Key Reply) (matcher : Matcher Presentation) (expression : Atom) (heads : List Inferred)
    (children : List ChildFamily) (supply reached : Supply) (word : List Inferred)
    (completed : (run read (expressionTypes source matcher expression heads children supply)).answer = (some word,reached)) :
    ∀ candidate ∈ heads.filter isArrow, ∃ results, applicationTypes matcher expression children candidate = some results := by
  have result := congrArg Prod.fst completed
  simp only [expressionTypes,run_map] at result
  obtain ⟨tupleWord,_,followed⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨applicationWords,finished,_⟩ := Option.map_eq_some_iff.mp followed
  exact option_mapM_input _ _ finished

/-- More comparison allowance may complete a formerly unfinished read;
it may not change a word that already completed. -/
structure Matcher.Extends {Presentation : Type} (older newer : Matcher Presentation) : Prop where
  empty : newer.empty = older.empty
  read : newer.read = older.read
  comparison : ∀ state actual formal word, older.reduced state actual formal = some word →
    newer.reduced state actual formal = some word

theorem ArgumentWord.extend {Presentation : Type} {older newer : Matcher Presentation}
    (coverage : older.Extends newer) {expression arrow range : Atom} {position : Nat} {state : Presentation}
    {pending : List (ChildFamily × Atom)} {word : List Inferred}
    (completed : ArgumentWord older expression arrow range position state pending word) :
    ArgumentWord newer expression arrow range position state pending word := by
  induction pending generalizing position state word with
  | nil =>
    cases completed
    simpa only [coverage.read] using ArgumentWord.rangeType (matcher := newer)
      (expression := expression) (arrow := arrow) (range := range) position state
  | cons first later ih =>
    obtain ⟨⟨child,family⟩,formal⟩ := first
    cases completed with
    | kept held tail => exact .kept held (ih tail)
    | childDiagnostics needs empty => exact .childDiagnostics needs empty
    | rejected needs typed comparisons empty =>
      exact .rejected needs typed (comparisons.imp (fun actual word seen => coverage.comparison _ actual _ word seen)) empty
    | compared needs typed comparisons nonempty tail =>
      have branches := (continuations_iff ..).mp tail
      have more := branches.imp (fun _ _ observed => ih observed)
      exact .compared needs typed
        (comparisons.imp (fun actual word seen => coverage.comparison _ actual _ word seen)) nonempty
        ((continuations_iff ..).mpr more)

theorem argumentTypes_completed_replay {Presentation : Type} {older newer : Matcher Presentation}
    (coverage : older.Extends newer) {expression arrow range : Atom} {position : Nat} {state : Presentation}
    {pending : List (ChildFamily × Atom)} {word : List Inferred}
    (completed : argumentTypes older expression arrow range position state pending = some word) :
    argumentTypes newer expression arrow range position state pending = some word :=
  (argument_word_iff ..).mpr (((argument_word_iff ..).mp completed).extend coverage)

theorem applicationTypes_completed_replay {Presentation : Type} {older newer : Matcher Presentation}
    (coverage : older.Extends newer) {expression : Atom} {children : List ChildFamily} {operator : Inferred}
    {word : List Inferred} (completed : applicationTypes older expression children operator = some word) :
    applicationTypes newer expression children operator = some word := by
  cases parsed : FirstSuccessRecursiveStrategy.readPolicy (ascribed operator) with
  | none => simpa only [applicationTypes,parsed] using completed
  | some signature =>
    by_cases arity : children.length = signature.argumentTypes.length
    · simp only [applicationTypes,parsed,ite_eq_left arity] at completed ⊢
      rw [coverage.empty]
      exact argumentTypes_completed_replay coverage completed
    · simpa only [applicationTypes,parsed,ite_eq_right arity] using completed

theorem expressionTypes_completed_replay {Key Reply Presentation : Type} (store : Key → Reply)
    (source : SourceReads Key Reply) {older newer : Matcher Presentation} (coverage : older.Extends newer)
    (expression : Atom) (heads : List Inferred) (children : List ChildFamily) (supply : Supply) {word : List Inferred}
    (completed : (run store (expressionTypes source older expression heads children supply)).answer.1 = some word) :
    run store (expressionTypes source newer expression heads children supply) =
      run store (expressionTypes source older expression heads children supply) := by
  simp only [expressionTypes,run_map] at completed ⊢
  generalize run store (tuples source expression (heads.filter fun answer => !isArrow answer)
    (heads.filter isArrow) children supply) = filmed at completed ⊢
  rcases filmed with ⟨⟨family,after⟩,observed⟩
  cases family with
  | none => cases completed
  | some tupleWord =>
    change (((heads.filter isArrow).mapM (applicationTypes older expression children)).map
      (fun words => preferSearchLimits (tupleWord ++ words.flatten))) = some word at completed
    obtain ⟨words,reads,_⟩ := Option.map_eq_some_iff.mp completed
    have branches := (option_mapM_iff_forall₂ ..).mp reads
    have fresh : (heads.filter isArrow).mapM (applicationTypes newer expression children) = some words :=
      option_mapM_of_forall₂ _ (branches.imp (fun _ _ occurs => applicationTypes_completed_replay coverage occurs))
    simp only [fresh,reads,Option.bind_some,Option.map_some]

#print axioms argument_word_iff
#print axioms unfinished_comparison_blocks_argument
#print axioms completed_expression_checks_all_arrows
#print axioms argumentTypes_completed_replay
#print axioms expressionTypes_completed_replay

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilies
