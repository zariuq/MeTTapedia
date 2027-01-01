module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws.Matching

/-!
# The steps of a term, as a list

A step of a definition starts at any term that is equal to the given one. If the equations of the definition are the
laws of its constructors (`Laws`), it is enough to put the term in its canonical form and to try each rewrite

* at the whole term,
* and, if the members of the collection `{...}` are a context, at some parts of its members: one member if the left side
  begins with another constructor, as many members as it lists if there is no rest, every part if it drops the rest or
  lists an unknown, and none if it only hands the rest on (`Laws.asks`),

with the matches up to the laws, and in the same way for the steps that its conditions ask for. `Laws.nexts` is this
list, for conditions that are nested so deep.

* **Nothing is missed** (`nexts_of_step` in `EveryStep`): the canonical form of what any step makes is in the list.
* **Nothing is wrong** (`step_of_nexts` in `EveryEntry`): each entry is made by a step up to the laws (`StepUpTo`).
* **It ends** (`nexts_bound` in `Depth`) if the conditions ask only for steps of what stands inside the left side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open SortedRewriting (restNames)
open LayeredDefinition (Local asked conditionNames)

/-! ## The steps in conditions -/

/-- The step that a condition asks for: where it starts, and what its end has to look like. -/
def stepOf? : Premise → Option (Pattern × Pattern)
  | .congruence source target => some (source, target)
  | .scopedStep step => if step.binders = [] then some (step.source, step.target) else none
  | _ => none

theorem stepOf_asked {condition : Premise} (outside : asked condition = true) : stepOf? condition = none := by
  cases condition <;> first | rfl | cases outside

/-- **The conditions of a rewrite hold**, one after the other, when a step in a condition is read as `step`. -/
inductive Holds (base : BasePremiseEvaluator) (language : LanguageDef.Source) (step : Pattern → Pattern → Prop) :
    Bindings → List Premise → Bindings → Prop where
  | nil (found : Bindings) : Holds base language step found [] found
  | ask {condition : Premise} {conditions : List Premise} {first middle last : Bindings}
      (outside : asked condition = true) (answer : middle ∈ base language first condition)
      (later : Holds base language step middle conditions last) :
      Holds base language step first (condition :: conditions) last
  | go {condition : Premise} {conditions : List Premise} {source target next : Pattern}
      {first more middle last : Bindings} (asks : stepOf? condition = some (source, target))
      (one : step (applyBindings first source) next) (fits : MatchRel target next more)
      (merged : mergeBindings first more = some middle) (later : Holds base language step middle conditions last) :
      Holds base language step first (condition :: conditions) last

theorem Holds.mono {base : BasePremiseEvaluator} {language : LanguageDef.Source} {step other : Pattern → Pattern → Prop}
    (weaker : ∀ first second, step first second → other first second) {first last : Bindings}
    {conditions : List Premise} (holds : Holds base language step first conditions last) :
    Holds base language other first conditions last := by
  induction holds with
  | nil found => exact .nil found
  | ask outside answer _ later => exact .ask outside answer later
  | go asks one fits merged _ later => exact .go asks (weaker _ _ one) fits merged later

/-- **One step up to the laws**: they are used before it, after it, and in the same way for the steps in its
conditions. -/
def StepUpTo (base : BasePremiseEvaluator) (language : LanguageDef.Source) (laws : Laws) : ℕ → Pattern → Pattern → Prop
  | 0, _, _ => False
  | fuel + 1, first, second => ∃ rewrite ∈ language.rewrites, ∃ (source : Pattern) (found values : Bindings),
      laws.canonical source = laws.canonical first ∧ MatchRel rewrite.left source found ∧
        Holds base language (StepUpTo base language laws fuel) found rewrite.premises values ∧
          laws.canonical (applyRuleBindings rewrite values) = laws.canonical second

/-! ## The list -/

namespace Laws

variable (laws : Laws)

/-- **The congruence of the collection**: `if S ~> T then {S | ...rest} ~> {T | ...rest}`. -/
def frame (rewrite : RewriteRule) : Bool :=
  match rewrite.premises, rewrite.left, rewrite.right with
  | [.congruence (.fvar source) (.fvar target)], .collection kind [.fvar from'] (some rest),
      .collection kind' [.fvar to'] (some rest') =>
      kind = laws.kind && kind' = laws.kind && from' = source && to' = target && rest' = rest && source ≠ target &&
        source ≠ rest && target ≠ rest
  | _, _, _ => false

/-- **The form begins with a constructor** that no law takes away. -/
def firm : Pattern → Bool
  | .apply label arguments => !(arguments.isEmpty && laws.unit = some label) &&
      laws.cancels.all fun pair => pair.1 ≠ label
  | .collection kind _ _ => kind ≠ laws.kind
  | .fvar _ | .subst _ _ => false
  | _ => true

/-- The rewrite hands on the rest of the collection on its left side, and names it nowhere else. -/
def passes (rewrite : RewriteRule) (takes : List Pattern) (rest : String) : Bool :=
  match rewrite.right with
  | .collection kind makes (some other) => kind = laws.kind && other = rest &&
      (takes ++ makes).all (fun form => rest ∉ form.freeFvarNames) &&
        rewrite.premises.all fun condition => rest ∉ conditionNames condition
  | _ => false

/-- **Whether a rewrite has to be tried at a part of the members**, beside the others. -/
def asks (rewrite : RewriteRule) (part : List Pattern) : Bool :=
  if laws.firm rewrite.left then part.length = 1
  else match rewrite.left with
    | .collection _ takes (some rest) => !laws.passes rewrite takes rest
    | .collection _ takes none =>
        if takes.all laws.firm then
          if laws.kind = .hashSet then part.length ≤ takes.length else part.length = takes.length
        else true
    | .apply label [] => if laws.unit = some label then part = [] else true
    | _ => true

variable (base : BasePremiseEvaluator) (language : LanguageDef.Source)

/-- **The values with which the conditions hold**, if `next` lists the steps of a term. -/
def holding (next : Pattern → List Pattern) : List Premise → Bindings → List Bindings
  | [], found => [found]
  | condition :: conditions, found =>
      (match stepOf? condition with
        | some (source, target) => (next (laws.canonical (applyBindings found source))).flatMap fun term =>
            (laws.matchModulo target term).filterMap fun more => mergeBindings found more
        | none => if asked condition then base language found condition else []).flatMap (holding next conditions)

/-- **What a rewrite makes of a term**, in the canonical form. -/
def results (next : Pattern → List Pattern) (rewrite : RewriteRule) (term : Pattern) : List Pattern :=
  (laws.matchModulo rewrite.left term).flatMap fun found =>
    (laws.holding base language next rewrite.premises found).map fun values =>
      laws.canonical (applyRuleBindings rewrite values)

/-- **The steps of a term** in its canonical form, with conditions nested at most so deep: each rewrite is tried at the
whole term and at the parts of its members that it asks for. -/
def nexts : ℕ → Pattern → List Pattern
  | 0, _ => []
  | fuel + 1, term => (language.rewrites.filter fun rewrite => !laws.frame rewrite).flatMap fun rewrite =>
      laws.results base language (nexts fuel) rewrite term ++
        if language.rewrites.any laws.frame then
          ((laws.divisions (laws.members term)).filter fun division =>
              laws.asks rewrite division.1 && division.2 ≠ []).flatMap fun division =>
            (laws.results base language (nexts fuel) rewrite (laws.compose division.1)).map fun made =>
              laws.canonical (laws.whole (made :: division.2))
        else []

end Laws

/-! ## What is asked of a definition -/

/-- The names that stand for the rest of a collection in a rewrite. -/
def restsOf (rewrite : RewriteRule) : List String :=
  restNames rewrite.left ++ rewrite.premises.flatMap fun condition => match stepOf? condition with
    | some (_, target) => restNames target
    | none => []

/-- **What is asked of a rewrite**: each name stands for terms or for rests, its forms have no other collections, and
each condition asks for a step or is answered from outside. -/
def Laws.reads (laws : Laws) (rewrite : RewriteRule) : Bool :=
  roles (restsOf rewrite) rewrite.left && laws.plain rewrite.left && roles (restsOf rewrite) rewrite.right &&
    rewrite.premises.all fun condition => match stepOf? condition with
      | some (source, target) => roles (restsOf rewrite) source && roles (restsOf rewrite) target && laws.plain target
      | none => asked condition

/-- **What is asked of a definition.** The answers from outside have to be the same for canonical values. -/
structure Readable (base : BasePremiseEvaluator) (language : LanguageDef.Source) (laws : Laws) : Prop where
  unordered : laws.kind ≠ .vec
  apart : laws.Apart
  reads : ∀ rewrite ∈ language.rewrites, laws.reads rewrite = true
  answers : Local base
  respects : ∀ rewrite ∈ language.rewrites, ∀ condition ∈ rewrite.premises, asked condition = true →
    ∀ {found result : Bindings}, result ∈ base language found condition →
      laws.shown (restsOf rewrite) result ∈ base language (laws.shown (restsOf rewrite) found) condition

section Complete

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {laws : Laws}

theorem mem_holding {next : Pattern → List Pattern} {condition : Premise} {conditions : List Premise}
    {found values : Bindings} : values ∈ laws.holding base language next (condition :: conditions) found ↔
      ∃ middle, ((∃ source target, stepOf? condition = some (source, target) ∧
          ∃ term ∈ next (laws.canonical (applyBindings found source)), ∃ more ∈ laws.matchModulo target term,
            mergeBindings found more = some middle) ∨
          asked condition = true ∧ middle ∈ base language found condition) ∧
        values ∈ laws.holding base language next conditions middle := by
  simp only [Laws.holding, List.mem_flatMap]
  refine exists_congr fun middle => and_congr_left fun _ => ?_
  cases shape : stepOf? condition with
  | some both =>
    obtain ⟨source, target⟩ := both
    have inside : ¬ asked condition = true := fun outside => by rw [stepOf_asked outside] at shape; cases shape
    simp only [List.mem_flatMap, List.mem_filterMap, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro found; exact .inl ⟨_, _, ⟨rfl, rfl⟩, found⟩
    · rintro (⟨_, _, ⟨rfl, rfl⟩, found⟩ | ⟨outside, _⟩)
      · exact found
      · exact absurd outside inside
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, false_or]
    split <;> simp_all

theorem mem_results {next : Pattern → List Pattern} {rewrite : RewriteRule} {term made : Pattern} :
    made ∈ laws.results base language next rewrite term ↔ ∃ found ∈ laws.matchModulo rewrite.left term,
      ∃ values ∈ laws.holding base language next rewrite.premises found,
        laws.canonical (applyRuleBindings rewrite values) = made := by
  simp only [Laws.results, List.mem_flatMap, List.mem_map]

theorem mem_nexts {fuel : ℕ} {term made : Pattern} : made ∈ laws.nexts base language (fuel + 1) term ↔
    ∃ rewrite ∈ language.rewrites, laws.frame rewrite = false ∧
      (made ∈ laws.results base language (laws.nexts base language fuel) rewrite term ∨
        (∃ rewrite ∈ language.rewrites, laws.frame rewrite = true) ∧
          ∃ part others, (part, others) ∈ laws.divisions (laws.members term) ∧
            (laws.asks rewrite part = true ∧ others ≠ []) ∧
              ∃ result ∈ laws.results base language (laws.nexts base language fuel) rewrite (laws.compose part),
                laws.canonical (laws.whole (result :: others)) = made) := by
  simp only [Laws.nexts, List.mem_flatMap, List.mem_filter, List.mem_append, Bool.not_eq_true', and_assoc]
  refine exists_congr fun rewrite => and_congr_right fun _ => and_congr_right fun _ => or_congr_right ?_
  by_cases context : language.rewrites.any laws.frame = true
  · have known : ∃ rewrite ∈ language.rewrites, laws.frame rewrite = true := by simpa using context
    simp only [context, ite_true, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.exists, known, true_and,
      and_assoc, Bool.and_eq_true, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  · have none : ¬ ∃ rewrite ∈ language.rewrites, laws.frame rewrite = true := by simpa using context
    simp [context, none]

/-- The entries of the list are canonical forms. -/
theorem nexts_canonical {fuel : ℕ} {term made : Pattern} (found : made ∈ laws.nexts base language fuel term) :
    laws.canonical made = made := by
  cases fuel with
  | zero => cases found
  | succ fuel =>
    obtain ⟨_, _, _, here | ⟨_, _, _, _, _, _, _, rfl⟩⟩ := mem_nexts.mp found
    · obtain ⟨_, _, _, _, rfl⟩ := mem_results.mp here
      exact canonical_canonical _
    · exact canonical_canonical _

/-! ## Nothing is missed -/

theorem reads_facts {rewrite : RewriteRule} (reads : laws.reads rewrite = true) :
    roles (restsOf rewrite) rewrite.left = true ∧ laws.plain rewrite.left = true ∧
      roles (restsOf rewrite) rewrite.right = true ∧
        ∀ condition ∈ rewrite.premises, (∀ source target, stepOf? condition = some (source, target) →
          roles (restsOf rewrite) source = true ∧ roles (restsOf rewrite) target = true ∧
            laws.plain target = true) ∧ (stepOf? condition = none → asked condition = true) := by
  simp only [Laws.reads, Bool.and_eq_true, List.all_eq_true] at reads
  obtain ⟨⟨⟨one, two⟩, three⟩, four⟩ := reads
  refine ⟨one, two, three, fun condition inside => ?_⟩
  have here := four condition inside
  constructor
  · intro source target shape
    simp only [shape, Bool.and_eq_true] at here
    exact ⟨here.1.1, here.1.2, here.2⟩
  · intro shape
    simpa only [shape] using here

/-- **If the conditions hold, they hold with canonical values**, and `next` finds the steps that they ask for. -/
theorem holding_of_holds (readable : Readable base language laws) {rewrite : RewriteRule}
    (listed : rewrite ∈ language.rewrites) {step : Pattern → Pattern → Prop} {next : Pattern → List Pattern}
    (finds : ∀ first second, step first second → laws.canonical second ∈ next (laws.canonical first))
    {found values : Bindings} {conditions : List Premise} (holds : Holds base language step found conditions values) :
    (∀ condition ∈ conditions, condition ∈ rewrite.premises) →
      laws.shown (restsOf rewrite) values ∈
        laws.holding base language next conditions (laws.shown (restsOf rewrite) found) := by
  have facts := (reads_facts (readable.reads rewrite listed)).2.2.2
  induction holds with
  | nil found => intro _; simp [Laws.holding]
  | @ask condition _ _ _ _ outside answer _ later =>
    intro inside
    have here := inside condition List.mem_cons_self
    exact mem_holding.mpr ⟨_, .inr ⟨outside, readable.respects rewrite listed condition here outside answer⟩,
      later fun other known => inside other (List.mem_cons_of_mem _ known)⟩
  | @go condition _ source target _ first _ _ _ asks one fits merged _ later =>
    intro inside
    obtain ⟨role, last, plain⟩ := (facts condition (inside condition List.mem_cons_self)).1 _ _ asks
    refine mem_holding.mpr ⟨_, .inl ⟨source, target, asks, _, ?_, _,
      matchModulo_of_match readable.unordered last plain fits, merge_mapped merged⟩,
      later fun other known => inside other (List.mem_cons_of_mem _ known)⟩
    rw [← canonical_applied readable.apart first _ role]
    exact finds _ _ one

/-- **What a rewrite makes of a term is found at its canonical form.** -/
theorem results_of_contract (readable : Readable base language laws) {rewrite : RewriteRule}
    (listed : rewrite ∈ language.rewrites) {step : Pattern → Pattern → Prop} {next : Pattern → List Pattern}
    (finds : ∀ first second, step first second → laws.canonical second ∈ next (laws.canonical first))
    {source : Pattern} {found values : Bindings} (matched : MatchRel rewrite.left source found)
    (holds : Holds base language step found rewrite.premises values) :
    laws.canonical (applyRuleBindings rewrite values) ∈
      laws.results base language next rewrite (laws.canonical source) := by
  obtain ⟨role, plain, right, _⟩ := reads_facts (readable.reads rewrite listed)
  refine mem_results.mpr ⟨_, matchModulo_of_match readable.unordered role plain matched, _,
    holding_of_holds readable listed finds holds fun _ inside => inside, ?_⟩
  exact (canonical_instance readable.apart rewrite.left values _ rewrite.right 0 right).symm

/-! ## More depth finds more -/

theorem holding_mono {next other : Pattern → List Pattern} (more : ∀ term, next term ⊆ other term) :
    ∀ (conditions : List Premise) (found : Bindings),
      laws.holding base language next conditions found ⊆ laws.holding base language other conditions found
  | [], _ => fun _ inside => inside
  | condition :: conditions, found => by
      intro values inside
      obtain ⟨middle, how, later⟩ := mem_holding.mp inside
      refine mem_holding.mpr ⟨middle, how.imp ?_ id, holding_mono more conditions middle later⟩
      rintro ⟨source, target, shape, term, there, rest⟩
      exact ⟨source, target, shape, term, more _ there, rest⟩

theorem results_mono {next other : Pattern → List Pattern} (more : ∀ term, next term ⊆ other term)
    (rewrite : RewriteRule) (term : Pattern) :
    laws.results base language next rewrite term ⊆ laws.results base language other rewrite term := by
  intro made inside
  obtain ⟨found, matched, values, holds, same⟩ := mem_results.mp inside
  exact mem_results.mpr ⟨found, matched, values, holding_mono more _ _ holds, same⟩

theorem nexts_succ : ∀ (fuel : ℕ) (term : Pattern),
    laws.nexts base language fuel term ⊆ laws.nexts base language (fuel + 1) term
  | 0, _ => fun _ inside => absurd inside List.not_mem_nil
  | fuel + 1, term => by
      intro made inside
      obtain ⟨rewrite, listed, plain, how⟩ := mem_nexts.mp inside
      refine mem_nexts.mpr ⟨rewrite, listed, plain, how.imp (results_mono (nexts_succ fuel) rewrite term ·) ?_⟩
      rintro ⟨context, part, others, division, asked, result, there, same⟩
      exact ⟨context, part, others, division, asked, result, results_mono (nexts_succ fuel) rewrite _ there, same⟩

theorem nexts_mono {fuel more : ℕ} (less : fuel ≤ more) (term : Pattern) :
    laws.nexts base language fuel term ⊆ laws.nexts base language more term := by
  induction less with
  | refl => exact fun _ inside => inside
  | step _ earlier => exact fun _ inside => nexts_succ _ _ (earlier inside)

end Complete

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
