module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages
public import Mettapedia.GSLT.LanguageDef.FormationFibred.CheckedFrames
public import Mettapedia.GSLT.Corpus.FullLambda

/-!
# FullLambda as an authored language

The λ-calculus as authored (`Corpus.fullLambda`) is an instance of the authored-language signature.

* Its declared frames are both arguments of `App`. The body of `Lam` is a binder, so it is no
  argument frame, and no sort but `Term` has `App` frames (`fullLambda_frames`).
* Its `Beta` rule types at `Term` with the body under one binder, and `(λx. x) ok` steps to `ok`
  by it (`fullLambda_beta_step`). So the two are converted at `Term`, intrinsically and
  extrinsically (`fullLambda_beta_conversion`, `fullLambda_beta_guarded`), and so are
  `((λx. x) ok) err` and `ok err`, through the frame at the function of `App`
  (`fullLambda_frame_conversion`).
* A dangling bound variable is formed at no sort, so no conversion relates it
  (`fullLambda_dangling_unrelated`).

**Ports.**
* The body of `Lam` is a port, opened at `Term` (`fullLambda_port`).
* `λx. ((λy. y) ok)` and `λx. ok` are converted through it (`fullLambda_port_conversion`). Opened
  at any fresh name, the body is `(λy. y) ok`, which steps by `Beta` in every context
  (`fullLambda_beta_step_at`).
* A name the body already uses is refused. Opening there conflates the bound variable with the
  free one, and closing back does not recover the body (`fullLambda_collision`).
* A redex that consumes the bound name converts too: `λx. (λy. y) x` and `λx. x`
  (`fullLambda_body_conversion`). The step `(λy. y) x ~> x` holds at every name `x` of sort `Term`
  (`fullLambda_beta_open`), by relational matching (`sortedStep_of_matchRel`). In the empty context
  the opened body is formed nowhere (`fullLambda_open_redex_unformed`).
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

open Mettapedia.GSLT.Corpus (fullLambda)
open Mettapedia.GSLT.Control (FramedAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)

theorem fullLambda_deterministic : Deterministic fullLambda :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- FullLambda's signature. -/
abbrev lambdaSignature : Signature Index := signature fullLambda fullLambda_deterministic

/-- FullLambda's sort of terms, in the empty context. -/
def term : Index := (FreeTypeContext.empty, .base "Term")

/-- **The frames FullLambda declares**: both arguments of `App`, at `Term`. The binder of `Lam` is
no argument frame, and a sort other than `Term` has no `App` frame. -/
theorem fullLambda_frames (free : FreeTypeContext) (f a b : Pattern) :
    (frames fullLambda).argument (free, .base "Term") "App" [f, a] 0 = some (free, .base "Term") ∧
      (frames fullLambda).argument (free, .base "Term") "App" [f, a] 1 =
        some (free, .base "Term") ∧
      (frames fullLambda).argument (free, .base "Term") "Lam" [b] 0 = none ∧
      (frames fullLambda).argument (free, .base "Name") "App" [f, a] 0 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `ok`. -/
def ok : Pattern := .apply "Ok" []

/-- `err`. -/
def err : Pattern := .apply "Err" []

/-- `(λx. x) ok`. -/
def idOk : Pattern := .apply "App" [.apply "Lam" [.lambda none (.bvar 0)], ok]

/-- FullLambda's `Beta`: `App(Lam(^.body), argument) ~> [argument/#0]body`. -/
def betaRule : RewriteRule := fullLambda.rewrites[0]'(by decide +kernel)

/-- The scope of `Beta`: its body lives under one binder of sort `Term`. -/
def betaScope : BinderScope := fun name => if name = "body" then [.base "Term"] else []

theorem betaRule_premises : betaRule.premises = [] :=
  List.eq_nil_of_length_eq_zero (by decide +kernel)

/-- **`(λx. x) ok` steps to `ok` by `Beta` in every context**, as a sorted step at `Term`: the rule
types at `Term` with its body under one binder, and its bindings are sorted. They are closed, so
they are sorted in every context. -/
theorem fullLambda_beta_step_at (base : BasePremiseEvaluator) (free : FreeTypeContext) :
    SortedStep base fullLambda free [] (.base "Term") idOk ok := by
  refine ⟨1, .rule (rule := betaRule) (scope := betaScope)
    (initialBindings := [("argument", ok), ("body", .bvar 0)])
    (finalBindings := [("argument", ok), ("body", .bvar 0)])
    (List.getElem_mem _) (by decide +kernel) ?_ (ruleTyping_of_check (by decide +kernel)) ?_
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  · rw [betaRule_premises]
    exact .nil _
  · intro name type member
    obtain ⟨typed, canonical, object, inScope⟩ :=
      (sortedBindings_of_check (language := fullLambda) (free := FreeTypeContext.empty) (bound := [])
        (scope := betaScope) (typeContext := instanceContext betaRule)
        (bindings := [("argument", ok), ("body", .bvar 0)]) (by decide +kernel)) name type member
    exact ⟨typed.recontextualizeFree fun _ present => by simp [FreeTypeContext.empty] at present,
      canonical, object, inScope⟩

/-- **`(λx. x) ok` steps to `ok` by `Beta`** in the empty context. -/
theorem fullLambda_beta_step (base : BasePremiseEvaluator) :
    SortedStep base fullLambda FreeTypeContext.empty [] (.base "Term") idOk ok :=
  fullLambda_beta_step_at base FreeTypeContext.empty

theorem idOk_formed : Formed fullLambda term idOk :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem ok_formed : Formed fullLambda term ok :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- FullLambda's fibred conversion, with its sorted steps as laws. -/
abbrev lambdaConversion (base : BasePremiseEvaluator) :=
  Conversion (lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))

/-- **`(λx. x) ok` and `ok` are converted at `Term`.** -/
theorem fullLambda_beta_conversion (base : BasePremiseEvaluator) :
    lambdaConversion base term ⟨idOk, idOk_formed⟩ ⟨ok, ok_formed⟩ :=
  contains (D := lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))
    (.inl ⟨rfl, idOk_formed, fullLambda_beta_step base⟩)

/-- **Extrinsically too**: the guarded conversion relates the raw judgments. -/
theorem fullLambda_beta_guarded (base : BasePremiseEvaluator) :
    GuardedConversion (lambdaSignature.extrinsic (laws base fullLambda)) (term, idOk) (term, ok) :=
  (bridge base fullLambda fullLambda_deterministic).mpr (fullLambda_beta_conversion base)

theorem app_formed {f : Pattern} (formed : Formed fullLambda term f) :
    Formed fullLambda term (.apply "App" [f, err]) :=
  argument_refill (s' := term) (args := [ok, err]) (i := 0) fullLambda_deterministic
    (checkOpenPatternWellSorted_sound (by decide +kernel)) rfl formed

/-- **Through a frame**: `((λx. x) ok) err` and `ok err` are converted at `Term`, by the frame at
the function of `App`. -/
theorem fullLambda_frame_conversion (base : BasePremiseEvaluator) :
    lambdaConversion base term ⟨.apply "App" [idOk, err], app_formed idOk_formed⟩
      ⟨.apply "App" [ok, err], app_formed ok_formed⟩ :=
  Mettapedia.Logic.Relation.Fibred.frame
    (D := lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))
    (.inl ⟨"App", [idOk, err], 0, app_formed idOk_formed, rfl, rfl⟩)
    (fullLambda_beta_conversion base)

/-- `λx. ((λy. y) ok)`: a redex under a binder. -/
def lamIdOk : Pattern := .apply "Lam" [.lambda none idOk]

/-- `λx. ok`. -/
def lamOk : Pattern := .apply "Lam" [.lambda none ok]

theorem lamIdOk_formed : Formed fullLambda term lamIdOk :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem lamOk_formed : Formed fullLambda term lamOk :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

/-- **The body of `Lam` is a port**: opened at names, it lives in the context extended by the names
at `Term`. -/
theorem fullLambda_port (free : FreeTypeContext) (b : Pattern) :
    (frames fullLambda).port (free, .base "Term") "Lam" [b] 0 =
      some fun names => (extend free (names.map fun name => (name, .base "Term")), .base "Term") :=
  rfl

theorem openNames_idOk (x : String) : openNames 0 [x] idOk = idOk := by
  simp [openNames, idOk, ok, Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]

theorem openNames_ok (x : String) : openNames 0 [x] ok = ok := by
  simp [openNames, ok, Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]

/-- **Through a port**: `λx. ((λy. y) ok)` and `λx. ok` are converted at `Term`. Opened at every
fresh name, the body steps by `Beta` in the context extended by that name. -/
theorem fullLambda_port_conversion (base : BasePremiseEvaluator) :
    lambdaConversion base term ⟨lamIdOk, lamIdOk_formed⟩ ⟨lamOk, lamOk_formed⟩ :=
  contains (D := lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))
    (.inr (.inl (.port
      (opened := fun names =>
        (extend FreeTypeContext.empty (names.map fun name => (name, .base "Term")), .base "Term"))
      (c := "Lam") (args := [.lambda none idOk]) (i := 0) (b := .lambda none idOk) (n := 1)
      (body := idOk) (body' := ok) [] ⟨lamIdOk, lamIdOk_formed⟩ ⟨lamOk, lamOk_formed⟩
      rfl rfl rfl rfl rfl fun xs length _ _ => by
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
        refine ⟨⟨idOk, formed_closed idOk_formed⟩, ⟨ok, formed_closed ok_formed⟩,
          (openNames_idOk x).symm, (openNames_ok x).symm, ?_⟩
        exact contains (D := lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))
          (.inl ⟨rfl, formed_closed idOk_formed, fullLambda_beta_step_at base _⟩))))

/-- **Negative control: a name the body already uses is refused.** In `λx. x y`, the name `y` is
free in the body, so the port avoids it. Opening at `y` would conflate the bound variable with the
free `y`: closing back does not recover the body. -/
theorem fullLambda_collision :
    "y" ∈ (Pattern.apply "App" [.bvar 0, .fvar "y"]).freeFvarNames ∧
      closeNames 0 ["y"] (openNames 0 ["y"] (.apply "App" [.bvar 0, .fvar "y"])) ≠
        .apply "App" [.bvar 0, .fvar "y"] := by
  decide +kernel

theorem betaRule_left :
    betaRule.left = .apply "App" [.apply "Lam" [.lambda none (.fvar "body")], .fvar "argument"] := by
  decide +kernel

theorem betaRule_right : betaRule.right = .subst (.fvar "body") (.fvar "argument") := by
  decide +kernel

theorem betaRule_aligned : Mettapedia.OSLF.MeTTaIL.Match.ruleDepthAligned betaRule = true := by
  decide +kernel

theorem betaRule_context :
    instanceContext betaRule = [("argument", .base "Term"), ("body", .base "Term")] := by
  decide +kernel

/-- The bindings of `Beta` at `(λy. y) x`. -/
def openBetaBindings (x : String) : Bindings := [("argument", .fvar x), ("body", .bvar 0)]

/-- **`Beta` matches `(λy. y) x` relationally**, at a symbolic name `x`. -/
theorem beta_matches (x : String) :
    MatchRel betaRule.left (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .fvar x])
      (openBetaBindings x) := by
  rw [betaRule_left]
  exact .apply (.cons (.apply (.cons (.lambda .fvar) .nil rfl) rfl) (.cons .fvar .nil rfl)
    (by simp [mergeBindings, openBetaBindings])) rfl

/-- **`(λy. y) x` steps to `x` by `Beta`, at any name `x` of sort `Term`**, as a sorted step. The
match is relational, and the substitution is computed by its equations. -/
theorem fullLambda_beta_open (base : BasePremiseEvaluator) {free : FreeTypeContext} {x : String}
    (named : free x = some (.base "Term")) :
    SortedStep base fullLambda free [] (.base "Term")
      (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .fvar x]) (.fvar x) := by
  refine sortedStep_of_matchRel (rule := betaRule) (scope := betaScope) (List.getElem_mem _)
    betaRule_premises
    (beta_matches x) (ruleTyping_of_check (by decide +kernel)) ?_ ?_ ?_
  · intro name type member
    rw [betaRule_context] at member
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have value : applyBindings (openBetaBindings x) (.fvar "argument") = .fvar x := by
        simp [applyBindings, openBetaBindings]
      rw [value]
      exact ⟨.fvar named, rfl, rfl, rfl⟩
    · have value : applyBindings (openBetaBindings x) (.fvar "body") = .bvar 0 := by
        simp [applyBindings, openBetaBindings]
      rw [value]
      exact ⟨.bvar (by simp [betaScope]), rfl, rfl,
        by simp [betaScope, ScopeSafeAt, Pattern.isWellScopedAt]⟩
  · intro name member
    rw [betaRule_right] at member
    simp [restNames] at member
  · show applyBindingsForRuleUsing .empty betaRule (openBetaBindings x) = .fvar x
    rw [applyBindingsForRuleUsing_empty_eq_applyBindings _ _ betaRule_aligned, betaRule_right]
    simp [applyBindings, openBetaBindings, Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVar,
      Mettapedia.OSLF.MeTTaIL.Substitution.instantiateBVarAt,
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars]

/-- **Negative control: in the empty context, `(λy. y) x` is formed nowhere.** The name must come
from the context, which a port extends. -/
theorem fullLambda_open_redex_unformed (x : String) :
    ¬ Formed fullLambda term (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .fvar x]) := by
  rintro ⟨typed, -⟩
  obtain ⟨rule, -, -, -, -, arguments⟩ := hasType_apply_inversion typed
  generalize rule.params = params at arguments
  cases arguments with
  | cons _ _ _ rest =>
      cases rest with
      | cons _ _ argumentTyped _ =>
          cases argumentTyped with
          | fvar named => simp [term, FreeTypeContext.empty] at named

/-- `λx. (λy. y) x`. -/
def lamRedex : Pattern :=
  .apply "Lam" [.lambda none (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0])]

/-- `λx. x`. -/
def lamId : Pattern := .apply "Lam" [.lambda none (.bvar 0)]

theorem lamRedex_formed : Formed fullLambda term lamRedex :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem lamId_formed : Formed fullLambda term lamId :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem openNames_redexBody (x : String) :
    openNames 0 [x] (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0]) =
      .apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .fvar x] := by
  simp [openNames, Mettapedia.OSLF.MeTTaIL.Substitution.openBVar]

theorem extend_named (x : String) :
    extend FreeTypeContext.empty ([x].map fun name => (name, .base "Term")) x =
      some (.base "Term") := by
  simp [extend, FreeTypeContext.ofList]

/-- **The bound variable consumed through the port**: `λx. (λy. y) x` and `λx. x` are converted at
`Term`. Opened at every fresh name `x`, the body `(λy. y) x` steps to `x` by `Beta` in the context
extended by `x`. -/
theorem fullLambda_body_conversion (base : BasePremiseEvaluator) :
    lambdaConversion base term ⟨lamRedex, lamRedex_formed⟩ ⟨lamId, lamId_formed⟩ := by
  obtain ⟨avoid, formedRedex⟩ := port_content fullLambda_deterministic lamRedex_formed
    (fullLambda_port FreeTypeContext.empty _) rfl (binderOf_lambda _ _)
  obtain ⟨avoid', formedId⟩ := port_content fullLambda_deterministic lamId_formed
    (fullLambda_port FreeTypeContext.empty _) rfl (binderOf_lambda _ _)
  refine contains (D := lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))
    (.inr (.inl (.port
      (opened := fun names =>
        (extend FreeTypeContext.empty (names.map fun name => (name, .base "Term")), .base "Term"))
      (c := "Lam") (args := [.lambda none (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0])])
      (i := 0) (b := .lambda none (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0]))
      (n := 1) (body := .apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0])
      (body' := .bvar 0) (avoid ++ avoid') ⟨lamRedex, lamRedex_formed⟩ ⟨lamId, lamId_formed⟩
      rfl rfl rfl rfl rfl fun xs length nodup fresh => ?_)))
  have u := formedRedex xs length nodup fun name member inside =>
    fresh name member (List.mem_append_left _ inside)
  have v := formedId xs length nodup fun name member inside =>
    fresh name member (List.mem_append_right _ inside)
  refine ⟨⟨_, u⟩, ⟨_, v⟩, rfl, rfl, ?_⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
  refine contains (D := lambdaSignature.declaration (lambdaSignature.induced (laws base fullLambda)))
    (.inl ⟨rfl, u, ?_⟩)
  show SortedStep base fullLambda
    (extend FreeTypeContext.empty ([x].map fun name => (name, .base "Term"))) [] (.base "Term")
    (openNames 0 [x] (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0]))
    (openNames 0 [x] (.bvar 0))
  have opened : openNames 0 [x] (.bvar 0) = .fvar x :=
    Mettapedia.GSLT.LanguageDef.NamedFreeContext.openNames_named 0 [x] ⟨0, by simp⟩
  rw [openNames_redexBody, opened]
  exact fullLambda_beta_open base (extend_named x)

/-- **Negative control: a dangling bound variable is formed at no sort.** -/
theorem fullLambda_dangling (s : Index) : ¬ Formed fullLambda s (.bvar 0) := by
  rintro ⟨-, -, -, inScope⟩
  simp [ScopeSafeAt, Pattern.isWellScopedAt] at inScope

/-- **So no conversion relates it**, at any sort: the guard of formation keeps it out. -/
theorem fullLambda_dangling_unrelated (base : BasePremiseEvaluator) (s : Index) (b : Index × Pattern) :
    ¬ GuardedConversion (lambdaSignature.extrinsic (laws base fullLambda)) (s, .bvar 0) b :=
  fun related => fullLambda_dangling s
    (Signature.guarded_sound (lawsSound base fullLambda fullLambda_deterministic) related).2.1

/-! ## Addressed firings keep formation -/

theorem fullLambda_declaredSorted : declaredSortedCheck fullLambda = true := by decide +kernel

theorem fullLambda_noSets (s : Index) (elems : List Pattern) (rest : Option String) (i : Nat) :
    (frames fullLambda).element s .hashSet elems rest i = none := rfl

/-- **Every addressed firing of FullLambda keeps formation**: from a term formed at a base sort, a
firing at any address, rooted in the authored steps, lands at a term formed there, converted to the
start. -/
theorem fullLambda_addressed_formed (base : BasePremiseEvaluator) {s : Index} (baseSort : BaseSort s)
    {a b : Pattern} {p : Address} (ha : Formed fullLambda s a)
    (step : FramedAt (FrameSet.declared fullLambda) (sortedRoot base fullLambda) a p b) :
    ∃ hb : Formed fullLambda s b, lambdaConversion base s ⟨a, ha⟩ ⟨b, hb⟩ :=
  framedAt_formed fullLambda_deterministic fullLambda_declaredSorted base fullLambda_noSets baseSort ha
    step

theorem app_category : fullLambda.terms.all (fun rule => rule.label != "App" || rule.category == "Term") =
    true := by
  decide +kernel

/-- `(λx. x) ok` steps to `ok` at every sort where it is formed. -/
theorem idOk_sortedRoot (base : BasePremiseEvaluator) : sortedRoot base fullLambda idOk ok := by
  intro s formed
  obtain ⟨typed, -⟩ := formed
  obtain ⟨rule, member, label, -, category, -⟩ := hasType_apply_inversion typed
  have term := List.all_eq_true.mp app_category rule member
  simp only [← label, bne_self_eq_false, Bool.false_or, beq_iff_eq] at term
  obtain ⟨free, type⟩ := s
  simp only at category
  rw [category, term]
  exact fullLambda_beta_step_at base free

/-- **A firing at an address**: `((λx. x) ok) err` fires at the function of `App`. -/
theorem fullLambda_firing (base : BasePremiseEvaluator) :
    FramedAt (FrameSet.declared fullLambda) (sortedRoot base fullLambda) (.apply "App" [idOk, err])
      [.argument 0] (.apply "App" [ok, err]) :=
  .argument rfl rfl (.root (idOk_sortedRoot base))

/-- **The firing keeps formation**: its result is formed at `Term`, converted to the start. -/
theorem fullLambda_firing_formed (base : BasePremiseEvaluator) :
    ∃ hb : Formed fullLambda term (.apply "App" [ok, err]),
      lambdaConversion base term ⟨_, app_formed idOk_formed⟩ ⟨_, hb⟩ :=
  fullLambda_addressed_formed base ⟨"Term", rfl⟩ (app_formed idOk_formed) (fullLambda_firing base)

/-- **Reading the hole types.** The type at the function of `App` is `Term`, and so is the type in
the body of `Lam` read through its port, unopened. `Lam`'s argument is no argument frame, so no type is
read there. -/
theorem fullLambda_typeAt :
    typeAt fullLambda (.base "Term") (.apply "App" [idOk, err]) [.argument 0] = some (.base "Term") ∧
      typeAt fullLambda (.base "Term") lamRedex [.port 0, .argument 1] = some (.base "Term") ∧
      typeAt fullLambda (.base "Term") lamRedex [.argument 0] = none := by
  decide +kernel

/-! ## Axiom audit -/

#print axioms fullLambda_frames
#print axioms fullLambda_beta_step
#print axioms fullLambda_beta_guarded
#print axioms fullLambda_frame_conversion
#print axioms fullLambda_dangling_unrelated
#print axioms fullLambda_port
#print axioms fullLambda_port_conversion
#print axioms fullLambda_collision
#print axioms fullLambda_beta_open
#print axioms fullLambda_open_redex_unformed
#print axioms fullLambda_body_conversion
#print axioms fullLambda_declaredSorted
#print axioms fullLambda_addressed_formed
#print axioms fullLambda_firing_formed
#print axioms fullLambda_typeAt

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
