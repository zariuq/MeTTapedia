module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages
public import Mettapedia.GSLT.LanguageDef.FormationFibred.CheckedFrames
public import Mettapedia.GSLT.Corpus.Rho

/-!
# Rho as an authored language

The rho calculus as authored (`Corpus.rho`) is an instance of the authored-language signature:
parallel congruence only, `Comm`, and inert quotes.

* A parallel bag has element frames at `Proc`, and a name has none (`rho_element_frames`). The bag
  flattens, with `PZero` for its unit, so it has cuts at `Proc` (`rho_cuts`).
* Rho declares no argument frame and no port, at any constructor (`rho_no_arguments`). No name has
  element frames or cuts (`rho_name_unframed`).
* `{for(x ← @0){*x} | @0!(0)}` steps to `{*@0}` by `Comm` (`rho_comm_step`). The two are converted
  at `Proc`, and so are bags holding them, through the parallel congruence
  (`rho_parCong_conversion`).
* Quotes are inert: the fibred conversion at `Name` is equality (`rho_names_inert`), since every
  rule rewrites a bag and no name is one. Converted processes quote unconverted names
  (`rho_quote_inert`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open Mettapedia.GSLT.Control (SortedFrameSet FrameSet binderOf withBody binderOf_eq_some
  binderOf_lambda exists_fresh_names packPart)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice Laws)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel matchRel_complete matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings mergeBindings)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRuleUsing
  applyBindingsForRuleUsing_empty_eq_applyBindings)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames openContext contextSorts
  openContext_typed_iff openNames_shape closeNames)
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.Logic.Relation.Guarded (GuardedConversion)

open Mettapedia.GSLT.Corpus (rho)
open Mettapedia.GSLT.Control (FramedAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)

/-- Rho's sort of processes, in the empty context. -/
def rhoProc : Index := (FreeTypeContext.empty, .base "Proc")

theorem rho_deterministic : Deterministic rho := .of_check (by decide +kernel) (by decide +kernel)

/-- **Rho's parallel bag has cuts, at `Proc`**, with `PZero` for its unit; a name has none. -/
theorem rho_cuts (free : FreeTypeContext) (elems : List Pattern) (rest : Option String) :
    (frames rho).group (free, .base "Proc") .hashBag elems rest =
        some (some "PZero", (free, .base "Proc")) ∧
      (frames rho).group (free, .base "Name") .hashBag elems rest = none :=
  ⟨rfl, rfl⟩

/-- **Rho's parallel bag has element frames at `Proc`**, and a name has none. -/
theorem rho_element_frames (free : FreeTypeContext) (elems : List Pattern) (rest : Option String)
    (i : Nat) :
    (frames rho).element (free, .base "Proc") .hashBag elems rest i = some (free, .base "Proc") ∧
      (frames rho).element (free, .base "Name") .hashBag elems rest i = none :=
  ⟨rfl, rfl⟩

/-- Rho's signature. -/
abbrev rhoSignature : Signature Index := signature rho rho_deterministic

/-- Rho's fibred conversion, with its sorted steps as laws. -/
abbrev rhoConversion (base : BasePremiseEvaluator) :=
  Conversion (rhoSignature.declaration (rhoSignature.induced (laws base rho)))

/-- **Rho's only frames are its parallel congruence**: it declares no argument frame and no port,
at any constructor. -/
theorem rho_no_arguments (s : Index) (c : String) (args : List Pattern) (i : Nat) :
    (frames rho).argument s c args i = none ∧ (frames rho).port s c args i = none :=
  ⟨rfl, rfl⟩

/-- **No name has element frames or cuts.** -/
theorem rho_name_unframed (free : FreeTypeContext) (ct : CollType) (elems : List Pattern)
    (rest : Option String) (i : Nat) :
    (frames rho).element (free, .base "Name") ct elems rest i = none ∧
      (frames rho).group (free, .base "Name") ct elems rest = none := by
  cases ct <;> exact ⟨rfl, rfl⟩

/-- Rho's `Comm`: an input and an output on one name synchronize, and the output's process, quoted,
replaces the input's bound name. -/
def commRule : RewriteRule := rho.rewrites[0]'(by decide +kernel)

theorem commRule_premises : commRule.premises = [] :=
  List.eq_nil_of_length_eq_zero (by decide +kernel)

/-- The scope of `Comm`: the input's body lives under one bound name. -/
def commScope : BinderScope := fun name => if name = "p" then [.base "Name"] else []

/-- `0`. -/
def pzero : Pattern := .apply "PZero" []

/-- `@0`, the name quoting `0`. -/
def atZero : Pattern := .apply "NQuote" [pzero]

/-- `{for(x ← @0){*x} | @0!(0)}`: an input that drops its bound name, beside an output on the
same name. -/
def commRedex : Pattern :=
  .collection .hashBag [.apply "PInput" [atZero, .lambda none (.apply "PDrop" [.bvar 0])],
    .apply "POutput" [atZero, pzero]] none

/-- `{*@0}`. -/
def commResult : Pattern := .collection .hashBag [.apply "PDrop" [atZero]] none

/-- The bindings of `Comm` at `commRedex`. -/
def commBindings : List (String × Pattern) :=
  [("q", pzero), ("rest", .collection .hashBag [] none), ("p", .apply "PDrop" [.bvar 0]),
    ("n", atZero)]

/-- **`Comm` fires**: `{for(x ← @0){*x} | @0!(0)}` steps to `{*@0}`, as a sorted step at `Proc`.
The rule types at `Proc` with its body under one bound name. -/
theorem rho_comm_step (base : BasePremiseEvaluator) :
    SortedStep base rho FreeTypeContext.empty [] (.base "Proc") commRedex commResult := by
  refine ⟨1, .rule (rule := commRule) (scope := commScope) (initialBindings := commBindings)
    (finalBindings := commBindings) (List.getElem_mem _) (by decide +kernel) ?_
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  rw [commRule_premises]
  exact .nil _

theorem commRedex_formed : Formed rho rhoProc commRedex :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem commResult_formed : Formed rho rhoProc commResult :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **`{for(x ← @0){*x} | @0!(0)}` and `{*@0}` are converted at `Proc`.** -/
theorem rho_comm_conversion (base : BasePremiseEvaluator) :
    rhoConversion base rhoProc ⟨commRedex, commRedex_formed⟩ ⟨commResult, commResult_formed⟩ :=
  contains (D := rhoSignature.declaration (rhoSignature.induced (laws base rho)))
    (.inl ⟨rfl, commRedex_formed, rho_comm_step base⟩)

theorem rho_nested_formed {p : Pattern} (formed : Formed rho rhoProc p) :
    Formed rho rhoProc (.collection .hashBag [p, pzero] none) :=
  element_refill (s' := rhoProc) (elems := [pzero, pzero]) (i := 0) rho_deterministic
    (checkOpenPatternWellSorted_sound (by decide +kernel)) rfl formed

/-- **Through the parallel congruence**: a `Comm` redex inside a bag converts there. -/
theorem rho_parCong_conversion (base : BasePremiseEvaluator) :
    rhoConversion base rhoProc ⟨_, rho_nested_formed commRedex_formed⟩
      ⟨_, rho_nested_formed commResult_formed⟩ :=
  Mettapedia.Logic.Relation.Fibred.frame
    (D := rhoSignature.declaration (rhoSignature.induced (laws base rho)))
    (.inr (⟨.hashBag, [commRedex, pzero], none, 0, rho_nested_formed commRedex_formed, rfl⟩ :
      rhoSignature.ElementFrame rhoProc rhoProc))
    (rho_comm_conversion base)

theorem rho_no_name_bags (ct : CollType) :
    rho.terms.all (fun rule => rule.category != "Name" || (bareElement? ct rule).isNone) = true := by
  cases ct <;> decide +kernel

/-- **No name is a collection**: no bare collection of Rho has the category of names. -/
theorem rho_name_not_collection {free : FreeTypeContext} {ct : CollType} {elems : List Pattern}
    {rest : Option String} (formed : Formed rho (free, .base "Name") (.collection ct elems rest)) :
    False := by
  obtain ⟨typed, -⟩ := formed
  rcases hasType_collection_inversion typed with ⟨_, sort, -⟩ |
      ⟨rule, name, element, member, shape, sort, -⟩
  · cases sort
  · have checked := List.all_eq_true.mp (rho_no_name_bags ct) rule member
    have category : rule.category = "Name" := (TypeExpr.base.inj sort).symm
    have shaped : bareElement? ct rule = some element := by simp [bareElement?, shape]
    simp [category, shaped] at checked

/-- Every rule of Rho rewrites a bag. -/
theorem rho_rules_bags : ∀ rule ∈ rho.rewrites, ∃ ct es r, rule.left = .collection ct es r := by
  have check : rho.rewrites.all (fun rule => match rule.left with
      | .collection _ _ _ => true
      | _ => false) = true := by decide +kernel
  intro rule member
  have holds := List.all_eq_true.mp check rule member
  revert holds
  split
  · rename_i ct es r same
    exact fun _ => ⟨ct, es, r, same⟩
  · intro holds
    cases holds

theorem matchRel_bag_target {ct : CollType} {es : List Pattern} {r : Option String} {t : Pattern}
    {bs : Bindings} (matched : MatchRel (.collection ct es r) t bs) :
    ∃ ct' es' r', t = .collection ct' es' r' := by
  cases matched <;> exact ⟨_, _, _, rfl⟩

/-- **No step of Rho starts at a name**: every rule of Rho rewrites a bag, and no name is one. -/
theorem rho_no_step_at_name (base : BasePremiseEvaluator) {free : FreeTypeContext} {x y : Pattern}
    (formed : Formed rho (free, .base "Name") x)
    (step : SortedStep base rho free [] (.base "Name") x y) : False := by
  obtain ⟨_, step⟩ := step
  cases step with
  | rule member matched _ _ _ _ _ =>
      rw [matchPatternForRule_eq_syntactic] at matched
      have related := matchPattern_sound matched
      obtain ⟨ct, es, r, left⟩ := rho_rules_bags _ member
      rw [left] at related
      obtain ⟨_, _, _, rfl⟩ := matchRel_bag_target related
      exact rho_name_not_collection formed

/-- **Quotes are inert**: Rho's fibred conversion at the sort of names is equality. A name converts
only to itself, whatever its quoted process converts to. -/
theorem rho_names_inert (base : BasePremiseEvaluator) {free : FreeTypeContext}
    {x y : rhoSignature.Carrier (free, .base "Name")}
    (related : rhoConversion base (free, .base "Name") x y) : x = y := by
  refine least (D := rhoSignature.declaration (rhoSignature.induced (laws base rho)))
    (R := fun s x y => s.2 = .base "Name" → x = y) (fun _ _ => rfl)
    (fun h name => (h name).symm) (fun h h' name => (h name).trans (h' name)) ?_ ?_ related rfl
  · intro s x y holds name
    obtain ⟨free', type⟩ := s
    simp only at name
    subst name
    rcases holds with law | port | dep | cut
    · obtain ⟨-, formedX, step⟩ := law
      exact (rho_no_step_at_name base formedX step).elim
    · cases port with
      | port _ _ _ frame =>
          exact absurd (frame.symm.trans (rho_no_arguments _ _ _ _).2) (by simp)
    · cases dep with
      | argument _ _ _ _ _ dependent => cases dependent
    · cases cut with
      | group _ _ _ _ frame =>
          exact absurd (frame.symm.trans (rho_name_unframed _ _ _ _ 0).2) (by simp)
      | segment _ _ _ _ frame =>
          exact absurd (frame.symm.trans (rho_name_unframed _ _ _ _ 0).2) (by simp)
  · intro i j f a b _ name
    obtain ⟨free', type⟩ := j
    simp only at name
    subst name
    rcases f with f | f
    · exact absurd (f.declared.symm.trans (rho_no_arguments _ _ _ _).1) (by simp)
    · exact absurd (f.declared.symm.trans (rho_name_unframed _ _ _ _ _).1) (by simp)

theorem quoteRedex_formed :
    Formed rho (FreeTypeContext.empty, .base "Name") (.apply "NQuote" [commRedex]) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem quoteResult_formed :
    Formed rho (FreeTypeContext.empty, .base "Name") (.apply "NQuote" [commResult]) :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **Negative control: converted processes, unconverted names.** `{for(x ← @0){*x} | @0!(0)}`
and `{*@0}` are converted at `Proc`, but their quotes are distinct names, so they are not converted
at `Name`. -/
theorem rho_quote_inert (base : BasePremiseEvaluator) :
    rhoConversion base rhoProc ⟨commRedex, commRedex_formed⟩ ⟨commResult, commResult_formed⟩ ∧
      ¬ rhoConversion base (FreeTypeContext.empty, .base "Name")
        ⟨.apply "NQuote" [commRedex], quoteRedex_formed⟩
        ⟨.apply "NQuote" [commResult], quoteResult_formed⟩ :=
  ⟨rho_comm_conversion base, fun related =>
    absurd (congrArg Subtype.val (rho_names_inert base related)) (by decide +kernel)⟩

/-! ## Addressed firings keep formation -/

theorem rho_declaredSorted : declaredSortedCheck rho = true := by decide +kernel

theorem rho_noSets (s : Index) (elems : List Pattern) (rest : Option String) (i : Nat) :
    (frames rho).element s .hashSet elems rest i = none := rfl

/-- **Every addressed firing of Rho keeps formation**: from a term formed at a base sort, a firing
at any address, rooted in the authored steps, lands at a term formed there, converted to the start. -/
theorem rho_addressed_formed (base : BasePremiseEvaluator) {s : Index} (baseSort : BaseSort s)
    {a b : Pattern} {p : Address} (ha : Formed rho s a)
    (step : FramedAt (FrameSet.declared rho) (sortedRoot base rho) a p b) :
    ∃ hb : Formed rho s b, rhoConversion base s ⟨a, ha⟩ ⟨b, hb⟩ :=
  framedAt_formed rho_deterministic rho_declaredSorted base rho_noSets baseSort ha step

/-! ## Axiom audit -/

#print axioms rho_element_frames
#print axioms rho_cuts
#print axioms rho_no_arguments
#print axioms rho_comm_step
#print axioms rho_parCong_conversion
#print axioms rho_names_inert
#print axioms rho_quote_inert
#print axioms rho_declaredSorted
#print axioms rho_addressed_formed

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
