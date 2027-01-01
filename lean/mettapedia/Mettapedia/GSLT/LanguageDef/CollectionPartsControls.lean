module

public import Mettapedia.GSLT.LanguageDef.CollectionMembers
public import Mettapedia.GSLT.Corpus.AmbientComm
public import Mettapedia.GSLT.Corpus.AmbientNu
public import Mettapedia.GSLT.Corpus.CCS
public import Mettapedia.GSLT.Corpus.CCSRec
public import Mettapedia.GSLT.Corpus.CCSRep
public import Mettapedia.GSLT.Corpus.Pi
public import Mettapedia.GSLT.Corpus.Rho
public import Mettapedia.GSLT.Corpus.Rholang

/-!
# Where a rewrite has to be tried: examples

*No part has to be asked for:*

* in the ρ-calculus, Rholang, the π-calculus, CCS and mobile ambients each rewrite hands on the rest of a parallel
  composition or begins with another constructor, so it is tried at single members and at the whole composition only
  (`calculi_need_no_parts`);
* in a set this holds too, and what a rewrite takes may stay: `{a | b}` goes to `{c | b}` and to `{c | a | b}`, both by
  the rewrite of the whole set (`set_keeps`).

*Parts with so many members have to be asked for:*

* those with two, if the rewrite lists two members, `{a | b} ~> c`: `{a | b | d}` goes to `{c | d}` (`two_members`);
* the one without members, if the left side is the unit, `0 ~> c`: `{a | b}` goes to `{c | a | b}`, and `a` alone goes
  to `{c | a}`, because `a` is also `{0 | a}` (`no_members`).

*Every part has to be asked for*. In each of these definitions `{a | b | d}` goes to a term that neither a rewrite of
the whole nor a step of a single member makes:

* the rest is dropped, `{a | ...rest} ~> c`: it goes to `{c | d}` (`dropped_rest`);
* the rest is used inside another term, `{a | ...rest} ~> f({...rest})`: it goes to `{f({b}) | d}` (`rest_inside`);
* a condition names the rest, `if q({...rest}) then {a | ...rest} ~> {c | ...rest}`: it goes to `{c | b | d}`, if `q`
  holds for `{b}` alone (`rest_in_a_condition`);
* a member is an unknown and there is no rest, `{x | a} ~> c`: it goes to `{c | d}` (`unknown_member`).

*In a vector the others stand on both sides*: `[a | ...rest] ~> [c | ...rest]` hands on its rest, and `[b | a]` goes to
`[b | c]` by a step of its part `[a]`, but the rewrite does not take the whole vector anywhere (`vector_sides`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionParts.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv relationQueryStep)
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (Local local_engine)
open RestMatching

/-! ## A small definition -/

/-- `{ps}`, a collection of this kind that flattens, with the unit `0`. -/
def composition (kind : CollType) : GrammarRule where
  label := "Par"
  category := "P"
  params := [.simple "ps" (.collection kind (.base "P"))]
  syntaxPattern := []
  algebra? := some ⟨true, some "0"⟩

/-- A constant of the sort `P`. -/
def constant (name : String) : GrammarRule where
  label := name
  category := "P"
  params := []
  syntaxPattern := []

/-- `f(p)`. -/
def unary : GrammarRule where
  label := "f"
  category := "P"
  params := [.simple "p" (.base "P")]
  syntaxPattern := []

/-- Collections of this kind, `0`, `a`, `b`, `c`, `d` and `f(p)`, with these rewrites and without equations. -/
def toy (kind : CollType) (rewrites : List RewriteRule) : LanguageDef.Source where
  name := "Toy"
  types := ["P"]
  terms := [composition kind, constant "0", constant "a", constant "b", constant "c", constant "d", unary]
  equations := []
  rewrites := rewrites

abbrev a : Pattern := .apply "a" []
abbrev b : Pattern := .apply "b" []
abbrev c : Pattern := .apply "c" []
abbrev d : Pattern := .apply "d" []
abbrev f (term : Pattern) : Pattern := .apply "f" [term]
abbrev bag (terms : List Pattern) : Pattern := .collection .hashBag terms none

/-- `if S ~> T then {S | ...rest} ~> {T | ...rest}`. -/
def through (kind : CollType) : RewriteRule where
  name := "Through"
  typeContext := [("S", .base "P"), ("T", .base "P"), ("rest", .collection kind (.base "P"))]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .collection kind [.fvar "S"] (some "rest")
  right := .collection kind [.fvar "T"] (some "rest")

/-- `{takes | ...rest} ~> right`, or without the rest. -/
def takes (kind : CollType) (forms : List Pattern) (rest : Option String) (right : Pattern) : RewriteRule where
  name := "R"
  typeContext := [("x", .base "P"), ("rest", .collection kind (.base "P"))]
  premises := []
  left := .collection kind forms rest
  right := right

section Toy

variable {kind : CollType} {rewrites : List RewriteRule}

theorem carrier : Carrier (toy kind rewrites) (composition kind) kind (some "0") := by
  refine carrier_of_bare ⟨List.mem_cons_self, rfl, ⟨"ps", rfl⟩, ?_⟩ rfl ?_
  · rintro unit same
    cases same
    exact ⟨constant "0", by simp [toy], rfl, rfl, rfl⟩
  · intro other listed _ name elementType shape
    simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [GrammarRule.bareParams, composition, List.cons.injEq, TermParam.simple.injEq,
        TypeExpr.collection.injEq, true_and, and_true] at shape
      exact shape.2.symm
    all_goals simp [GrammarRule.bareParams, constant, unary] at shape

theorem only : OnlyLaws (toy kind rewrites) (composition kind) kind (some "0") where
  bare := rfl
  only := by
    intro other listed _ name elementType shape
    simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [GrammarRule.bareParams, composition, List.cons.injEq, TermParam.simple.injEq,
        TypeExpr.collection.injEq, true_and, and_true] at shape
      exact shape.2.symm
    all_goals simp [GrammarRule.bareParams, constant, unary] at shape
  laws := by
    intro other kind' algebra declared _
    have listed := declared.authored
    have law := declared.declared
    obtain ⟨name, shape⟩ := declared.selfSorted
    simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [composition, List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, and_true] at shape
      cases law
      exact ⟨shape.2.symm, rfl, fun _ named => named⟩
    all_goals cases law
  between := fun _ listed => absurd listed List.not_mem_nil

theorem through_congruence : Congruence (composition kind) kind (through kind) :=
  ⟨"S", "T", "rest", by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- A term is formed if the computed typing says so. -/
theorem formed_of_check {term : Pattern}
    (checked : checkOpenPatternWellSorted (toy kind []) FreeTypeContext.empty [] (.base "P") term = true) :
    Formed (toy kind rewrites) [] (.base "P") term :=
  openSorted_of_terms_subset (small := toy kind []) (large := toy kind rewrites) (fun _ inside => inside)
    (checkOpenPatternWellSorted_sound checked)

end Toy

/-! ## Counting members -/

section Count

variable {base : BasePremiseEvaluator} {rewrites : List RewriteRule}

/-- How many members a term has. -/
def count (term : Pattern) : ℕ := (membersOf .hashBag (some "0") term).length

theorem count_eq {first second : Pattern} (equal : EqualIn base (toy .hashBag rewrites) [] (.base "P") first second)
    (formed : Formed (toy .hashBag rewrites) [] (.base "P") first) : count first = count second :=
  (members_of_equal only equal formed.2.2.1).length_eq (by decide)

theorem count_bag (terms : List Pattern) : count (bag terms) = (terms.map count).sum := by
  simp only [count, membersOf_collection, List.length_flatMap]
  rfl

/-- If the rewrite always makes one member, every step makes at least one. -/
theorem makes_some {rewrite : RewriteRule} (answers : Local base)
    (makes : ∀ {fuel source target},
      ContractsAt base (toy .hashBag [rewrite, through .hashBag]) fuel rewrite source target →
        count target = 1) : ∀ (fuel : ℕ) {source target : Pattern},
        StepAt base (toy .hashBag [rewrite, through .hashBag]) fuel source target → 1 ≤ count target
  | 0, _, _, step => by cases step
  | fuel + 1, _, _, step => by
      obtain ⟨other, listed, contracts⟩ := stepAt_iff.mp step
      simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · exact (makes contracts).ge
      · obtain ⟨_, _, _, next, others, _, _, inner, rfl⟩ :=
          through_congruence.inverts (by decide) answers contracts
        have earlier := makes_some answers makes fuel inner
        show 1 ≤ count (bag (next :: others))
        rw [count_bag, List.map_cons, List.sum_cons]
        omega

/-- **Then three members do not go to two** by a rewrite of the whole or by a step of a single member. -/
theorem not_elsewhere {rewrite : RewriteRule} (answers : Local base)
    (makes : ∀ {fuel source target},
      ContractsAt base (toy .hashBag [rewrite, through .hashBag]) fuel rewrite source target →
        count target = 1) {first second : Pattern}
    (one : Formed (toy .hashBag [rewrite, through .hashBag]) [] (.base "P") first)
    (two : Formed (toy .hashBag [rewrite, through .hashBag]) [] (.base "P") second)
    (three : count first = 3) (pair : count second = 2) :
    ¬ AtParts base (toy .hashBag [rewrite, through .hashBag]) (composition .hashBag) .hashBag (some "0") []
      (fun _ _ => False) first second := by
  rintro (⟨member, next, others, single, start, ⟨source, target, _, ⟨fuel, step⟩, there⟩, done⟩ |
    ⟨other, listed, apart, part, others, next, which, start, ⟨fuel, source, target, _, contracts, there⟩, done⟩)
  all_goals
    have next_formed : Formed (toy .hashBag [rewrite, through .hashBag]) [] (.base "P") next :=
      (formed_list carrier).mp (done.formed.mpr two) next List.mem_cons_self
    have after : count target = count next := count_eq there (there.formed.mpr next_formed)
    have last := count_eq done (done.formed.mpr two)
  · have begins := count_eq start one
    have some := makes_some answers makes fuel step
    have alone : count member = 1 := by
      unfold count
      rw [members_single rfl single]
      rfl
    change count first = count (bag (member :: others)) at begins
    change count (bag (next :: others)) = count second at last
    rw [count_bag, List.map_cons, List.sum_cons] at begins last
    omega
  · simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · rcases which with rfl | which
      · change count (bag [next]) = count second at last
        rw [count_bag, List.map_cons, List.sum_cons] at last
        have := makes contracts
        simp only [List.map_nil, List.sum_nil] at last
        omega
      · exact which
    · exact apart through_congruence

/-- **But a part of two members does.** -/
theorem at_a_part {rewrite : RewriteRule} (answers : Local base) {next : Pattern}
    (contracts : ContractsAt base (toy .hashBag [rewrite, through .hashBag]) 0 rewrite (bag [a, b]) next)
    (formed : Formed (toy .hashBag [rewrite, through .hashBag]) [] (.base "P") (bag [next, d])) :
    StepIn base (toy .hashBag [rewrite, through .hashBag]) [] (.base "P") (bag [a, b, d]) (bag [next, d]) :=
  contracts_beside carrier (by decide) answers ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, through_congruence⟩
    (part := [a, b]) (others := [d]) (next := next) List.mem_cons_self (formed_of_check (by decide +kernel)) formed
    (.refl _) ⟨0, _, _, .refl _, contracts, .refl _⟩ (.refl _)

end Count

/-! ## The members are listed -/

section Bags

variable {base : BasePremiseEvaluator}

/-- `{a | b} ~> c`. -/
def lists : RewriteRule := takes .hashBag [a, b] none c

/-- **A rewrite that lists two members has to be tried at the parts with two members.** -/
theorem two_members (answers : Local base) :
    StepIn base (toy .hashBag [lists, through .hashBag]) [] (.base "P") (bag [a, b, d]) (bag [c, d]) ∧
    ¬ AtParts base (toy .hashBag [lists, through .hashBag]) (composition .hashBag) .hashBag (some "0") []
      (fun _ _ => False) (bag [a, b, d]) (bag [c, d]) ∧
    reach (composition .hashBag) .hashBag (some "0") lists = .exactly 2 := by
  refine ⟨at_a_part answers ⟨[], _, .collection (by decide)
    (.cons 0 (by simp) (.apply .nil rfl) (.cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl) rfl), .nil _,
      by decide +kernel⟩ (formed_of_check (by decide +kernel)),
    not_elsewhere answers ?_ (formed_of_check (by decide +kernel)) (formed_of_check (by decide +kernel))
      (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  rintro fuel source target ⟨initial, final, _, _, rfl⟩
  simp [lists, takes, applyRuleBindings, count, membersOf]

/-- `0 ~> c`. -/
def begins : RewriteRule where
  name := "R"
  typeContext := []
  premises := []
  left := .apply "0" []
  right := c

/-- **A rewrite of the unit has to be tried at the part without members**, also beside a term that is not written as a
collection. -/
theorem no_members (answers : Local base) :
    reach (composition .hashBag) .hashBag (some "0") begins = .exactly 0 ∧
    StepIn base (toy .hashBag [begins, through .hashBag]) [] (.base "P") (bag [a, b]) (bag [c, a, b]) ∧
    StepIn base (toy .hashBag [begins, through .hashBag]) [] (.base "P") a (bag [c, a]) := by
  have unit : ContractsIn base (toy .hashBag [begins, through .hashBag]) [] (.base "P") begins (bag []) c :=
    ⟨0, _, _, equal_empty carrier rfl, ⟨[], _, .apply .nil rfl, .nil _, by decide +kernel⟩, .refl _⟩
  have context : ∃ rewrite ∈ (toy .hashBag [begins, through .hashBag]).rewrites,
      Congruence (composition .hashBag) .hashBag rewrite :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, through_congruence⟩
  have single : Formed (toy .hashBag [begins, through .hashBag]) [] (.base "P") a := formed_of_check (by decide +kernel)
  exact ⟨by decide +kernel, contracts_beside carrier (by decide) answers context (part := []) (others := [a, b])
      List.mem_cons_self (formed_of_check (by decide +kernel)) (formed_of_check (by decide +kernel)) (.refl _) unit
      (.refl _),
    contracts_beside carrier (by decide) answers context (part := []) (others := [a]) List.mem_cons_self single
      (formed_of_check (by decide +kernel)) (.symm _ _ (equal_alone carrier single)) unit (.refl _)⟩

/-! ## The rest is dropped -/

/-- `{a | ...rest} ~> c`. -/
def drops : RewriteRule := takes .hashBag [a] (some "rest") c

/-- **A rewrite that drops the rest has to be tried at every part.** -/
theorem dropped_rest (answers : Local base) :
    StepIn base (toy .hashBag [drops, through .hashBag]) [] (.base "P") (bag [a, b, d]) (bag [c, d]) ∧
    ¬ AtParts base (toy .hashBag [drops, through .hashBag]) (composition .hashBag) .hashBag (some "0") []
      (fun _ _ => False) (bag [a, b, d]) (bag [c, d]) ∧
    reach (composition .hashBag) .hashBag (some "0") drops = .every := by
  refine ⟨at_a_part answers ⟨[("rest", bag [b])], _, .collection (by decide)
    (.cons 0 (by simp) (.apply .nil rfl) .nilRest rfl), .nil _, by decide +kernel⟩
      (formed_of_check (by decide +kernel)),
    not_elsewhere answers ?_ (formed_of_check (by decide +kernel)) (formed_of_check (by decide +kernel))
      (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  rintro fuel source target ⟨initial, final, _, _, rfl⟩
  simp [drops, takes, applyRuleBindings, count, membersOf]

/-! ## The rest is used inside another term -/

/-- `{a | ...rest} ~> f({...rest})`. -/
def puts : RewriteRule := takes .hashBag [a] (some "rest") (f (.collection .hashBag [] (some "rest")))

/-- **A rewrite that uses the rest inside another term has to be tried at every part.** -/
theorem rest_inside (answers : Local base) :
    StepIn base (toy .hashBag [puts, through .hashBag]) [] (.base "P") (bag [a, b, d]) (bag [f (bag [b]), d]) ∧
    ¬ AtParts base (toy .hashBag [puts, through .hashBag]) (composition .hashBag) .hashBag (some "0") []
      (fun _ _ => False) (bag [a, b, d]) (bag [f (bag [b]), d]) ∧
    reach (composition .hashBag) .hashBag (some "0") puts = .every := by
  refine ⟨at_a_part answers ⟨[("rest", bag [b])], _, .collection (by decide)
    (.cons 0 (by simp) (.apply .nil rfl) .nilRest rfl), .nil _, by decide +kernel⟩
      (formed_of_check (by decide +kernel)),
    not_elsewhere answers ?_ (formed_of_check (by decide +kernel)) (formed_of_check (by decide +kernel))
      (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  rintro fuel source target ⟨initial, final, _, _, rfl⟩
  simp [puts, takes, applyRuleBindings, count, membersOf]

/-! ## A member is an unknown -/

/-- `{x | a} ~> c`. -/
def matches_any : RewriteRule := takes .hashBag [.fvar "x", a] none c

/-- **A rewrite that lists an unknown and has no rest has to be tried at every part**: the unknown stands for any number
of members. -/
theorem unknown_member (answers : Local base) :
    StepIn base (toy .hashBag [matches_any, through .hashBag]) [] (.base "P") (bag [a, b, d]) (bag [c, d]) ∧
    ¬ AtParts base (toy .hashBag [matches_any, through .hashBag]) (composition .hashBag) .hashBag (some "0") []
      (fun _ _ => False) (bag [a, b, d]) (bag [c, d]) ∧
    reach (composition .hashBag) .hashBag (some "0") matches_any = .every := by
  refine ⟨at_a_part answers ⟨[("x", b)], _, .collection (by decide)
    (.cons 1 (by simp) .fvar (.cons 0 (by simp) (.apply .nil rfl) .nilNoRest rfl) rfl), .nil _, by decide +kernel⟩
      (formed_of_check (by decide +kernel)),
    not_elsewhere answers ?_ (formed_of_check (by decide +kernel)) (formed_of_check (by decide +kernel))
      (by decide +kernel) (by decide +kernel), by decide +kernel⟩
  rintro fuel source target ⟨initial, final, _, _, rfl⟩
  simp [matches_any, takes, applyRuleBindings, count, membersOf]

/-! ## A condition names the rest -/

/-- `if q({...rest}) then {a | ...rest} ~> {c | ...rest}`. -/
def asks : RewriteRule :=
  { takes .hashBag [a] (some "rest") (.collection .hashBag [c] (some "rest")) with
    premises := [.relationQuery "q" [.fvar "rest"]] }

/-- `q` holds for `{b}` alone. -/
def holds : RelationEnv where
  tuples relation arguments := if relation = "q" ∧ arguments = [bag [b]] then [[bag [b]]] else []

/-- It takes `a` beside `b` alone. -/
theorem asks_iff {fuel : ℕ} {source target : Pattern}
    (contracts : ContractsAt (engineBasePremises holds) (toy .hashBag [asks, through .hashBag]) fuel asks source
      target) :
    ∃ members tail, source = .collection .hashBag members tail ∧ [a, b].Perm members := by
  obtain ⟨initial, final, matched, premises, _⟩ := contracts
  cases matched with
  | collection _ found =>
    obtain ⟨taken, others, parts, part, known⟩ := bag_split (by simp [Pattern.freeFvarNames]) found
    refine ⟨_, _, rfl, ?_⟩
    cases premises with
    | cons first _ =>
      cases first with
      | relationQuery answered =>
        have value : applyBindings initial (.fvar "rest") = bag others := by simp [applyBindings, known]
        simp only [engineBasePremises, Mettapedia.OSLF.MeTTaIL.Engine.premiseStepWithEnv, relationQueryStep,
          Mettapedia.OSLF.MeTTaIL.Engine.builtinRelationTuples, List.map_cons, List.map_nil, value,
          List.mem_flatMap] at answered
        obtain ⟨tuple, listed, _⟩ := answered
        by_cases same : others = [b]
        · subst same
          cases part with
          | cons index bound here later merged =>
            generalize remain : taken.eraseIdx index = left at later
            cases later
            have only : taken = [taken[index]] := by
              have order := List.getElem_cons_eraseIdx_perm bound
              rw [remain] at order
              exact List.perm_singleton.mp order.symm
            generalize taken[index] = member at here only
            cases here with
            | apply arguments lengths =>
              cases arguments
              rw [only] at parts
              exact parts
        · simp [holds, same] at listed

/-- **A rewrite whose condition names the rest has to be tried at every part**: the condition can hold for some of the
others and not for all. -/
theorem rest_in_a_condition :
    StepIn (engineBasePremises holds) (toy .hashBag [asks, through .hashBag]) [] (.base "P") (bag [a, b, d])
      (bag [bag [c, b], d]) ∧
    ¬ AtParts (engineBasePremises holds) (toy .hashBag [asks, through .hashBag]) (composition .hashBag) .hashBag
      (some "0") [] (fun _ _ => False) (bag [a, b, d]) (bag [bag [c, b], d]) ∧
    reach (composition .hashBag) .hashBag (some "0") asks = .every := by
  have answers := local_engine holds
  refine ⟨at_a_part answers ⟨[("rest", bag [b])], [("rest", bag [b])], .collection (by decide)
    (.cons 0 (by simp) (.apply .nil rfl) .nilRest rfl), .cons (.relationQuery (by decide +kernel)) (.nil _),
      by decide +kernel⟩ (formed_of_check (by decide +kernel)), ?_, by decide +kernel⟩
  have two : ∀ (fuel : ℕ) {source target : Pattern}, StepAt (engineBasePremises holds)
      (toy .hashBag [asks, through .hashBag]) fuel source target →
        Formed (toy .hashBag [asks, through .hashBag]) [] (.base "P") source → 2 ≤ count source := by
    intro fuel
    induction fuel with
    | zero => intro _ _ step; cases step
    | succ fuel earlier =>
      intro source target step formed
      obtain ⟨other, listed, contracts⟩ := stepAt_iff.mp step
      simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · obtain ⟨members, tail, rfl, parts⟩ := asks_iff contracts
        obtain ⟨rfl, _⟩ := (formed_iff carrier).mp formed
        change 2 ≤ count (bag members)
        rw [count_bag, ← (parts.map count).sum_eq]
        decide +kernel
      · obtain ⟨members, tail, member, next, others, rfl, parts, inner, _⟩ :=
          through_congruence.inverts (by decide) answers contracts
        obtain ⟨rfl, each⟩ := (formed_iff carrier).mp formed
        have some := earlier inner (each member (parts.mem_iff.mp List.mem_cons_self))
        change 2 ≤ count (bag members)
        rw [count_bag, ← (parts.map count).sum_eq, List.map_cons, List.sum_cons]
        omega
  have one : Formed (toy .hashBag [asks, through .hashBag]) [] (.base "P") (bag [a, b, d]) :=
    formed_of_check (by decide +kernel)
  rintro (⟨member, _, others, single, start, ⟨source, _, here, ⟨fuel, step⟩, _⟩, _⟩ |
    ⟨other, listed, apart, part, others, next, which, start, ⟨fuel, source, _, here, contracts, _⟩, _⟩)
  · have formed := (formed_list carrier).mp (start.formed.mp one) member List.mem_cons_self
    have alone : count member = 1 := by
      unfold count
      rw [members_single rfl single]
      rfl
    have some := two fuel step (here.formed.mp formed)
    rw [← count_eq here formed, alone] at some
    omega
  · simp only [toy, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · rcases which with rfl | which
      · rw [List.append_nil] at start
        have formed := start.formed.mp one
        obtain ⟨members, tail, rfl, parts⟩ := asks_iff contracts
        obtain ⟨rfl, _⟩ := (formed_iff carrier).mp (here.formed.mp formed)
        have begins := (count_eq start one).trans (count_eq here formed)
        change count (bag [a, b, d]) = count (bag members) at begins
        rw [count_bag members, ← (parts.map count).sum_eq] at begins
        exact absurd begins (by decide +kernel)
      · exact which
    · exact apart through_congruence

end Bags

/-! ## Sets -/

section Sets

variable {base : BasePremiseEvaluator}

abbrev set (terms : List Pattern) : Pattern := .collection .hashSet terms none

/-- `{a | ...rest} ~> {c | ...rest}`, for sets. -/
def turns : RewriteRule := takes .hashSet [a] (some "rest") (.collection .hashSet [c] (some "rest"))

/-- **In a set what is taken may stay**, and both results are made by the rewrite of the whole set: `{a | b}` is also
`{a | a | b}`. -/
theorem set_keeps : reach (composition .hashSet) .hashSet (some "0") turns = .none ∧
    ContractsIn base (toy .hashSet [turns, through .hashSet]) [] (.base "P") turns (set [a, b]) (set [c, b]) ∧
    ContractsIn base (toy .hashSet [turns, through .hashSet]) [] (.base "P") turns (set [a, b]) (set [c, a, b]) := by
  have formed : ∀ term ∈ [a, b], Formed (toy .hashSet [turns, through .hashSet]) [] (.base "P") term :=
    (formed_list carrier).mp (formed_of_check (term := set [a, b]) (by decide +kernel))
  refine ⟨by decide +kernel, ⟨0, _, _, .refl _, ⟨[("rest", set [b])], _, .collection (by decide)
      (.cons 0 (by simp) (.apply .nil rfl) .nilRest rfl), .nil _, by decide +kernel⟩, .refl _⟩,
    ⟨0, set [a, a, b], _, .symm _ _ (equal_twice carrier formed), ⟨[("rest", set [a, b])], _, .collection (by decide)
      (.cons 0 (by simp) (.apply .nil rfl) .nilRest rfl), .nil _, by decide +kernel⟩, .refl _⟩⟩

end Sets

/-! ## Vectors -/

section Vectors

variable {base : BasePremiseEvaluator}

abbrev vector (terms : List Pattern) : Pattern := .collection .vec terms none

/-- `[a | ...rest] ~> [c | ...rest]`, for vectors. -/
def starts : RewriteRule := takes .vec [a] (some "rest") (.collection .vec [c] (some "rest"))

/-- `if S ~> T then [x | S | ...rest] ~> [x | T | ...rest]`: the others stand on both sides. -/
def between : RewriteRule where
  name := "Between"
  typeContext := [("x", .base "P"), ("S", .base "P"), ("T", .base "P"), ("rest", .collection .vec (.base "P"))]
  premises := [.congruence (.fvar "S") (.fvar "T")]
  left := .collection .vec [.fvar "x", .fvar "S"] (some "rest")
  right := .collection .vec [.fvar "x", .fvar "T"] (some "rest")

/-- **In a vector a rewrite that hands on its rest does not take the whole**: it takes the part `[a]` of `[b | a]` to
`[c]`, so the definition has a step from `[b | a]` to `[b | c]`, but the rewrite takes `[b | a]` nowhere. -/
theorem vector_sides :
    (∃ makes rest, HandsOn (composition .vec) .vec starts [a] makes rest) ∧
    StepIn base (toy .vec [starts, between]) [] (.base "P") (vector [b, a]) (vector [b, c]) ∧
    ¬ ∃ next, ContractsIn base (toy .vec [starts, between]) [] (.base "P") starts (vector [b, a]) next := by
  refine ⟨⟨[c], "rest", rfl, rfl, by simp [Pattern.freeFvarNames], by simp [starts, takes]⟩, ?_, ?_⟩
  · -- The part `[a]` is one member of `[b | [a]]`.
    have one : ∀ term ∈ [b] ++ [a] ++ [], Formed (toy .vec [starts, between]) [] (.base "P") term :=
      (formed_list carrier).mp (formed_of_check (term := vector [b, a]) (by decide +kernel))
    have two : ∀ term ∈ [b] ++ [c] ++ [], Formed (toy .vec [starts, between]) [] (.base "P") term :=
      (formed_list carrier).mp (formed_of_check (term := vector [b, c]) (by decide +kernel))
    refine ⟨vector [b, vector [a]], vector [b, vector [c]],
      .symm _ _ (equal_flat carrier (before := [b]) (after := []) one),
      ⟨2, stepAt_iff.mpr ⟨between, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩⟩,
      equal_flat carrier (before := [b]) (after := []) two⟩
    refine ⟨[("rest", vector []), ("S", vector [a]), ("x", b)],
      [("T", vector [c]), ("rest", vector []), ("S", vector [a]), ("x", b)], ?_, ?_, by decide +kernel⟩
    · exact .vectorRest (.cons .fvar (.cons .fvar .nil rfl) rfl) (by decide +kernel)
    · refine .cons (.congruence (candidate := vector [c]) (premiseBindings := [("T", vector [c])]) ?_ ?_
        (by decide +kernel)) (.nil _)
      · have here : ContractsAt base (toy .vec [starts, between]) 0 starts (vector [a]) (vector [c]) :=
          ⟨[("rest", vector [])], _, .vectorRest (prefixBindings := []) (.cons (.apply .nil rfl) .nil rfl)
            (by decide +kernel), .nil _, by decide +kernel⟩
        rw [show applyBindings [("rest", vector []), ("S", vector [a]), ("x", b)] (.fvar "S") = vector [a] by
          simp [applyBindings]]
        exact stepAt_iff.mpr ⟨starts, List.mem_cons_self, here⟩
      · exact matchPattern_iff_matchRel.mpr .fvar
  · rintro ⟨_, _, source, _, here, ⟨_, _, matched, _, _⟩, _⟩
    have formed : Formed (toy .vec [starts, between]) [] (.base "P") (vector [b, a]) :=
      formed_of_check (by decide +kernel)
    have same := partners_of_equal only here formed.2.2.1
    cases matched with
    | collection unordered _ => exact absurd rfl unordered
    | @vectorRest _ _ _ _ terms tail arguments _ =>
      obtain ⟨rfl, _⟩ := (formed_iff (rule := composition .vec) carrier).mp (here.formed.mp formed)
      -- The source begins with `a`, and the vector with `b`.
      cases terms with
      | nil => cases arguments
      | cons term terms =>
        change MatchArgsRel [a] [term] _ at arguments
        cases arguments with
        | cons first _ _ =>
          cases first with
          | apply arguments _ =>
            cases arguments
            change SameMembers _ .vec [b, a] (membersOf .vec (some "0") (vector (a :: terms))) at same
            rw [membersOf_collection] at same
            cases same with
            | cons heads _ => exact absurd (heads.2 rfl) (by decide)

end Vectors

/-! ## Process calculi -/

/-- The constructors of a definition for collections that flatten, with their kinds and units. -/
def flattening (language : LanguageDef.Source) : List (GrammarRule × CollType × Option String) :=
  language.terms.filterMap fun rule =>
    match rule.params, rule.algebra? with
    | [.simple _ (.collection kind (.base sort))], some ⟨true, unit⟩ =>
        if sort == rule.category then some (rule, kind, unit) else none
    | _, _ => none

/-- The definition has such a constructor, and no rewrite has to be tried at a part of its collections. -/
def noParts (language : LanguageDef.Source) : Bool :=
  !(flattening language).isEmpty && (flattening language).all fun (rule, kind, unit) =>
    language.rewrites.all fun rewrite => reach rule kind unit rewrite == .none

open Mettapedia.GSLT.Corpus in
/-- **In these process calculi no part has to be asked for**: each rewrite takes something out of the parallel
composition and hands on the rest, or it begins with another constructor. -/
theorem calculi_need_no_parts :
    ∀ language ∈ [rho, rholang, pi, ccs, ccsRep, ccsRec, ambientComm, ambientNu], noParts language = true := by
  decide +kernel

end Mettapedia.GSLT.LanguageDef.CollectionParts.Controls
