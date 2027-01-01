module

public import Mettapedia.GSLT.LanguageDef.LayeredDefinition
public import Mettapedia.GSLT.LanguageDef.FreeWords
public import Mettapedia.GSLT.LanguageDef.Interaction.Freeness
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Extensions

/-!
# A purse in a language with equations

`LayeredDefinition` writes a purse into a language definition and shows that its rewrites do what they should. Here the
equations of the language are in force as well: a step may first replace a term by an equal one, and so may its result.

* **The definition with a purse is the layer over the language, with the equations in force** (`modulo_iff`). Up to the
  equations, a term beside a purse has the steps of the layered language, neither more nor fewer. The language is taken
  with the words of the purse in its grammar (`withWords`), because the laws of collections depend on the grammar.
  That there are no fewer needs nothing of the equations but that they have no conditions (`step_of_layer`).
* **For the terms of the language itself** the same holds without those words (`New.modulo_iff`), and where prices are
  numbers of coins, the number of coins that all that has fired costs is subtracted (`New.counted_iff`).

What is needed is that terms beside purses are equal only part by part (`PairsFree`). This is not obvious: an equation
may have a bare variable on one side, such as `@*x = x`, and since equations are read without sorts it applies to a term
beside a purse too. It does no harm: **a word that no equation mentions is free** (`FreeWords.free_word`), also when the
equations have bare variables, rests of collections and variables that move across binders, and when collections have
laws. The equations hold without conditions and contain no substitution. For pairs this is enough
(`pairsFree_of_ignores`); for the purses each equation has the same variables on both sides (`FreeWords.Keeps`).

**What the plain form of a definition lacks is sorts in equations.** The equation `x = a`, meant for the terms of one
sort, also says that each purse is `a`, so that the empty purse is as good as a full one (`Controls.equal_purses`).
`LayeredAtSorts` uses each equation at its own sort, and then nothing is asked of the form of the equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.LayeredDefinition

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.RewriteFirings
open Mettapedia.GSLT.LanguageDef.FreeWords (Free Ignores free_word avoids_equal parts_equal free_sound)

/-! ## The language with the words of a purse in its grammar -/

/-- **The language, with the words of a purse in its grammar**: the same equations, and the same rewrites. A definition
with a purse differs from it only in its rewrites. -/
def withWords (w : Purse) (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with types := language.types ++ w.types, terms := language.terms ++ w.terms }

/-- The labels of the words of a purse. -/
def Purse.words (w : Purse) : List String := w.terms.map (·.label)

/-- The equations hold without conditions. -/
def Unconditional (language : LanguageDef.Source) : Prop := ∀ equation ∈ language.equations, equation.premises = []

section Words

variable {base : BasePremiseEvaluator} {w : Purse} {toll : RewriteRule → Toll} {language : LanguageDef.Source}

theorem equal_mono {here there : LanguageDef.Source} (included : here.terms ⊆ there.terms)
    (equations : here.equations = there.equations) (unconditional : Unconditional here) {first second : Pattern}
    (equal : EquationEquiv base here first second) : EquationEquiv base there first second :=
  Relation.EqvGen.mono (fun _ _ step => RestrictionBlocks.step_mono (second := there) included
    (fun _ listed => equations ▸ listed) unconditional step) _ _ equal

/-- The same is equal in the definition with a purse. -/
theorem equal_layered_iff (unconditional : Unconditional language) {first second : Pattern} :
    EquationEquiv base (layered w toll language) first second ↔
    EquationEquiv base (withWords w language) first second :=
  ⟨equal_mono (here := layered w toll language) (there := withWords w language) (fun _ listed => listed) rfl
  unconditional,
    equal_mono (here := withWords w language) (there := layered w toll language) (fun _ listed => listed) rfl
    unconditional⟩

/-- What is equal in the language is equal with the words of a purse. -/
theorem equal_withWords (unconditional : Unconditional language) {first second : Pattern}
    (equal : EquationEquiv base language first second) : EquationEquiv base (withWords w language) first second :=
  equal_mono (here := language) (there := withWords w language) (fun _ listed => List.mem_append_left _ listed) rfl
    unconditional equal

theorem equal_beside {term next purse rest : Pattern} (terms : EquationEquiv base language term next)
    (purses : EquationEquiv base language purse rest) :
    EquationEquiv base language (w.beside term purse) (w.beside next rest) :=
  equationEquiv_apply_of_forall₂ w.pair (.cons terms (.cons purses .nil))

/-- **Terms beside purses are equal only part by part.** -/
def PairsFree (base : BasePremiseEvaluator) (w : Purse) (language : LanguageDef.Source) : Prop :=
  ∀ {term next purse rest : Pattern},
  EquationEquiv base (withWords w language) (w.beside term purse) (w.beside next rest) →
    EquationEquiv base (withWords w language) term next ∧ EquationEquiv base (withWords w language) purse rest

/-- That is so when the equations ignore the word for pairs, and no other word is applied to pairs. -/
theorem pairsFree_of_ignores (ignores : ∀ equation ∈ language.equations, Ignores [w.pair] equation)
    (apart : FreeWords.Apart [w.pair] (withWords w language)) : PairsFree base w language := by
  intro term next purse rest equal
  have part := parts_equal (base := base) (language := withWords w language) ignores apart
    (List.mem_singleton_self _) (List.mem_singleton_self _) equal
  exact ⟨part 0, part 1⟩

/-- It is also so when each side of each equation begins with a word other than the pair, and no collection has laws. -/
theorem pairsFree_of_heads (heads : EquationHeadsAvoid (withWords w language) w.pair)
    (lawless : (withWords w language).hasAlgebraDeclarations = false) : PairsFree base w language :=
  fun equal => (equationEquiv_binary_iff heads lawless).mp equal

/-- What has fired takes from what is at hand and puts back, where purses that are equal are the same. -/
def Spends (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) (language : LanguageDef.Source) (firing :
    Firing)
    (before after : Pattern) : Prop :=
  ∃ first last, EquationEquiv base (withWords w language) before first ∧ Pays base w toll firing first last ∧
    EquationEquiv base (withWords w language) last after

/-- **The purse as a layer** over the language with the words of a purse. -/
def purseLayer (base : BasePremiseEvaluator) (w : Purse) (toll : RewriteRule → Toll) (language : LanguageDef.Source) :
    Causality.ResourceLayers.Layer (firings base (withWords w language)) Pattern where
  uses := fun e before after => Spends base w toll language e.1 before after

/-- **Each layered step is a step of the definition with a purse**, whatever the equations say. -/
theorem step_of_layer (answers : Local base) (fit : FitsAll w toll language) (unconditional : Unconditional language)
    {term next before after : Pattern}
    (step : (purseLayer base w toll language).language.Step (term, before) (next, after)) :
    (gsltModuloEquations base (layered w toll language)).Step (w.beside term before) (w.beside next after) := by
  obtain ⟨_, _, _, ⟨firing, _, depth, found, result, starts, fires, ends⟩, one, other, purse, rest, first, pays, last⟩ :=
    step
  refine ⟨w.beside found purse, w.beside result rest, ?_, ⟨depth, ?_⟩, ?_⟩
  · exact (equal_layered_iff unconditional).mpr (equal_beside (.trans _ _ _ one starts) first)
  · exact (step_iff answers (language := withWords w language) fit rfl).mpr ⟨_, _, firing, rfl, fires, pays⟩
  · exact (equal_layered_iff unconditional).mpr (equal_beside (.trans _ _ _ ends other) last)

/-- **The definition with a purse is the layer, with the equations in force.** Up to the equations of the language, the
steps of a term beside a purse are the steps of the layered language: neither more nor fewer. -/
theorem modulo_iff (answers : Local base) (fit : FitsAll w toll language) (unconditional : Unconditional language)
    (free : PairsFree base w language) {term next before after : Pattern} :
    (gsltModuloEquations base (layered w toll language)).Step (w.beside term before) (w.beside next after) ↔
      (purseLayer base w toll language).language.Step (term, before) (next, after) := by
  constructor
  · rintro ⟨source, target, starts, ⟨depth, step⟩, ends⟩
    rw [equal_layered_iff unconditional] at starts ends
    obtain ⟨found, purse, rfl⟩ := beside_of_step answers fit rfl step
    obtain ⟨result, rest, firing, rfl, fires, pays⟩ :=
      (step_iff answers (language := withWords w language) fit rfl).mp step
    obtain ⟨termsStart, pursesStart⟩ := free starts
    obtain ⟨termsEnd, pursesEnd⟩ := free ends
    cases fires with
    | rewrite listed matched conditions built =>
      exact ⟨term, next, ⟨_, listed⟩,
          ⟨_, rfl, _, found, result, termsStart, .rewrite listed matched conditions built, termsEnd⟩,
        .refl _, .refl _, purse, rest, pursesStart, pays, pursesEnd⟩
  · exact step_of_layer answers fit unconditional

/-! ### The language itself -/

/-- **The words of a purse are new to the language**: neither its grammar nor its equations know them, and among them
there is no collection. -/
structure New (w : Purse) (language : LanguageDef.Source) : Prop where
  pair : w.pair ∈ w.words
  free : Free w.words (withWords w language)
  extension : RestrictionBlocks.TermExtension language (withWords w language) w.words

/-- The same as a computation. -/
def new (w : Purse) (language : LanguageDef.Source) : Bool :=
  decide (w.pair ∈ w.words) && FreeWords.free w.words (withWords w language) &&
    w.terms.all (fun rule => rule.params.all fun parameter =>
      [CollType.vec, .hashBag, .hashSet].all fun kind => !parameter.typeExpr.mentionsCollection kind) &&
    language.terms.all fun rule => decide (rule.label ∉ w.words) && match rule.algebra? with
      | none => true
      | some algebra => algebra.unit.all fun unit => decide (unit ∉ w.words)

theorem new_sound (checked : new w language = true) : New w language := by
  simp only [new, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨pair, free⟩, flat⟩, apart⟩ := checked
  have good := free_sound free
  refine ⟨pair, good, fun _ listed => List.mem_append_left _ listed, fun rule listed foreign => ?_,
    fun rule listed foreign parameter inside kind => ?_, fun rule listed => ?_, rfl,
    fun equation listed => (good.equations equation listed).unconditional⟩
  · exact List.mem_map_of_mem ((List.mem_append.mp listed).resolve_left foreign)
  · exact flat rule ((List.mem_append.mp listed).resolve_left foreign) parameter inside kind (by cases kind <;> simp)
  · refine ⟨(apart rule listed).1, fun algebra declared unit named => ?_⟩
    have there := (apart rule listed).2
    simp only [declared, named, Option.all_some, decide_eq_true_eq] at there
    exact there

theorem New.unconditional (fresh : New w language) : Unconditional language := fun equation listed =>
  (fresh.free.equations equation listed).unconditional

theorem New.pairsFree (fresh : New w language) : PairsFree base w language := by
  intro term next purse rest equal
  obtain ⟨_, parts⟩ := free_word (base := base) fresh.free fresh.pair fresh.pair equal
  cases parts with
  | cons terms more => cases more with | cons purses _ => exact ⟨terms, purses⟩

/-- For terms of the language, the words of a purse in the grammar make nothing equal that is not equal already. -/
theorem New.equal_iff (fresh : New w language) {first second : Pattern}
    (own : RestrictionBlocks.avoids w.words first = true) :
    EquationEquiv base (withWords w language) first second ↔ EquationEquiv base language first second := by
  refine ⟨fun equal => ?_, equal_withWords fresh.unconditional⟩
  induction equal with
  | rel _ _ step => exact .rel _ _ (fresh.extension.step_restrict step own)
  | refl _ => exact .refl _
  | symm _ _ equal earlier => exact .symm _ _ (earlier ((avoids_equal fresh.free equal).mpr own))
  | trans _ _ _ first _ one two => exact .trans _ _ _ (one own) (two ((avoids_equal fresh.free first).mp own))

/-- **The same for the language itself.** Beside a purse, a term of the language goes to a term of the language exactly
when it does so in the language, up to its equations, and what has fired takes from the purse and puts back. -/
theorem New.modulo_iff (fresh : New w language) (answers : Local base) (fit : FitsAll w toll language)
    {term next before after : Pattern} (own : RestrictionBlocks.avoids w.words term = true)
    (own' : RestrictionBlocks.avoids w.words next = true) :
    (gsltModuloEquations base (layered w toll language)).Step (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing), EquationEquiv base language term source ∧
        StepFires base language depth source target firing ∧ EquationEquiv base language target next ∧
          Spends base w toll language firing before after := by
  constructor
  · rintro ⟨source, target, starts, ⟨depth, step⟩, ends⟩
    rw [equal_layered_iff fresh.unconditional] at starts ends
    obtain ⟨found, purse, rfl⟩ := beside_of_step answers fit rfl step
    obtain ⟨result, rest, firing, rfl, fires, pays⟩ := (step_layered_iff answers fit).mp step
    obtain ⟨termsStart, pursesStart⟩ := fresh.pairsFree starts
    obtain ⟨termsEnd, pursesEnd⟩ := fresh.pairsFree ends
    exact ⟨found, result, depth, firing, (fresh.equal_iff own).mp termsStart, fires,
      .symm _ _ ((fresh.equal_iff own').mp (.symm _ _ termsEnd)), purse, rest, pursesStart, pays, pursesEnd⟩
  · rintro ⟨found, result, depth, firing, starts, fires, ends, purse, rest, first, pays, last⟩
    refine ⟨w.beside found purse, w.beside result rest, ?_, ⟨depth, ?_⟩, ?_⟩
    · exact (equal_layered_iff fresh.unconditional).mpr
        (equal_beside (equal_withWords fresh.unconditional starts) first)
    · exact (step_layered_iff answers fit).mpr ⟨_, _, firing, rfl, fires, pays⟩
    · exact (equal_layered_iff fresh.unconditional).mpr (equal_beside (equal_withWords fresh.unconditional ends) last)

/-! ### Numbers of coins, with the equations in force -/

section Counted

variable {coin nothing : String} {token : Pattern}

/-- What equals so many coins, and has tokens on top, has a rest that equals the coins that are left. -/
theorem fuel_equal_stack {larger : LanguageDef.Source} {words : List String} (free : Free words larger)
    (one : coin ∈ words) (none : nothing ∈ words) (different : nothing ≠ coin) {rest : Pattern} :
    ∀ {tokens : List Pattern} {count : ℕ},
      EquationEquiv base larger (fuel coin nothing token count) (stack coin tokens rest) →
        ∃ left, count = tokens.length + left ∧ EquationEquiv base larger (fuel coin nothing token left) rest
  | [], count, equal => ⟨count, by simp, equal⟩
  | first :: tokens, 0, equal => absurd (free_word (base := base) free none one equal).1 different
  | first :: tokens, count + 1, equal => by
      obtain ⟨_, parts⟩ := free_word (base := base) (label := coin) (other := coin)
        (parts := [token, fuel coin nothing token count]) (others := [first, stack coin tokens rest]) free one
        one equal
      cases parts with
      | cons _ more =>
        cases more with
        | cons below _ =>
          obtain ⟨left, counts, equal⟩ := fuel_equal_stack free one none different below
          exact ⟨left, by rw [List.length_cons]; omega, equal⟩

/-- Equal numbers of coins are the same number. -/
theorem fuel_equal {larger : LanguageDef.Source} {words : List String} (free : Free words larger) (one : coin ∈ words)
    (none : nothing ∈ words) (different : nothing ≠ coin) {count other : ℕ}
    (equal : EquationEquiv base larger (fuel coin nothing token count) (fuel coin nothing token other)) :
    count = other := by
  obtain ⟨left, counts, below⟩ := fuel_equal_stack (base := base) free one none different equal
  cases left with
  | zero => simpa using counts
  | succ left => exact absurd (free_word (base := base) free one none below).1.symm different

/-- **With the equations in force, a step costs what has fired in it, coin by coin.** -/
theorem New.counted_iff (fresh : New w language) (answers : Local base) {cost : RewriteRule → ℕ}
    (closed : ∀ bindings, applyBindings bindings token = token)
    (fit : FitsAll w (fun rewrite => .price coin (List.replicate (cost rewrite) token)) language) (one : coin ∈ w.words)
    (none : nothing ∈ w.words) (different : nothing ≠ coin) {term next : Pattern} {count left : ℕ}
    (own : RestrictionBlocks.avoids w.words term = true) (own' : RestrictionBlocks.avoids w.words next = true) :
    (gsltModuloEquations base
    (layered w (fun rewrite => .price coin (List.replicate (cost rewrite) token)) language)).Step
        (w.beside term (fuel coin nothing token count)) (w.beside next (fuel coin nothing token left)) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing), EquationEquiv base language term source ∧
        StepFires base language depth source target firing ∧ EquationEquiv base language target next ∧
          count = firing.total (fun rewrite _ => cost rewrite) + left := by
  rw [fresh.modulo_iff answers fit own own']
  have key : ∀ firing : Firing,
      Spends base w (fun rewrite => .price coin (List.replicate (cost rewrite) token)) language
      firing (fuel coin nothing token count) (fuel coin nothing token left) ↔
        count = firing.total (fun rewrite _ => cost rewrite) + left := by
    intro firing
    constructor
    · rintro ⟨first, last, starts, pays, ends⟩
      rw [pays_price_iff (price := fun rewrite => List.replicate (cost rewrite) token), bill_counted closed] at pays
      subst pays
      obtain ⟨rest, counts, below⟩ := fuel_equal_stack (base := base) fresh.free one none different starts
      rw [counts, List.length_replicate,
          fuel_equal (base := base) fresh.free one none different (below.trans _ _ _ ends)]
    · rintro rfl
      refine ⟨_, fuel coin nothing token left, .refl _, ?_, .refl _⟩
      rw [pays_price_iff (price := fun rewrite => List.replicate (cost rewrite) token), bill_counted closed]
      simp only [fuel, List.replicate_add, stack_append]
  simp only [key]

end Counted

end Words

/-! ## Examples -/

namespace Controls

/-- Each term equals `a`. -/
def allEqual : LanguageDef.Source := { wrapping with
  equations := [{ name := "all", typeContext := [("x", .base "T")], premises := [], left := .fvar "x", right := a }] }

/-- **An equation has no sort in this reading**, so one that says that each term of `T` equals `a` says it also of each
purse. Then `go` can be made with an empty purse, although it costs one coin; and the equation does not keep the words
of the purse (`FreeWords.keeps`). -/
theorem equal_purses : (priced allEqual).validate = [] ∧ allEqual.equations.all (FreeWords.keeps gas.words) = false ∧
    (gsltModuloEquations base (priced allEqual)).Step (paid a (coins 0)) (paid b (coins 0)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have every : ∀ purse, EquationEquiv base (priced allEqual) purse a := fun purse => .rel _ _ (.inContext .hole (.inl
    ⟨0, .forward (equation := ⟨"all", [("x", .base "T")], [], .fvar "x", a, none⟩) (initialBindings := [("x", purse)])
      (.head _) (by decide +kernel) (by simp [matchPattern]) (.nil _) (by simp [applyBindings, a])
      (by decide +kernel)⟩))
  refine ⟨paid a (coins 1), paid b (coins 0), ?_, ⟨1, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩, .refl _⟩
  exact equationEquiv_apply_of_forall₂ "paid"
      (.cons (.refl _) (.cons (.trans _ _ _ (every _) (.symm _ _ (every _))) .nil))

end Controls

end Mettapedia.GSLT.LanguageDef.LayeredDefinition
