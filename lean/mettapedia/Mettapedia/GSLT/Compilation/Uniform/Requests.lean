module

public import Mettapedia.GSLT.Compilation.Uniform.Instantiation

/-!
# What a query asks, as a row

A query asks its relation with its arguments instantiated at the names bound before it (`Match.applyBindings`): a
name bound by nothing yet stands for itself, a collection rest bound by nothing yet stays an open tail, the elements of
a collection rest bound before are spliced in after the collection's own elements, binders are kept, and an explicit
substitution is carried out. A name in `rests` is a vector rest whose unknown holds its list; every other rest is read
through the value of its name. As a row pattern (`requestRow?`), a collection whose rest is such a name bound before is
the row of its elements closed by a fresh list, which a goal reads off the rest by unwrapping it (`spliceGoal`), for
vectors, bags and sets alike; one whose rest is bound by nothing yet carries the rest's name as an open tail
(`openRow`). Splicing needs no relation of its own: the rest's elements come after the others, so the rest's list
closes the row of the elements, as in an instantiation (`Instantiation.buildRow`). An explicit substitution is the
fresh unknown a goal of instantiation computes from the rows of its body and its value, as an instantiation's is.

* `requestRow_sound`: when the goals hold, the row is the instance of the pattern;
* `requestRow_complete`: every instance at bindings that settle the bound rests is a row whose goals hold, changed
  only at the row's own fresh lists;
* `requestRow_scope`, `requestRow_moded`: what the row and its goals mention, and in which order its goals are bound.

Controls: `Controls.spliced_lowers`, `Controls.opened_lowers`, `Controls.vectorSpliced_lowers`,
`Controls.vectorOpened_lowers`, `Controls.lambda_lowers`, `Controls.vectorRest_refused`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.Requests

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.PatternCode (collectionCode)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines (unknowns)
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (labelCode symTerm appTerm encode encodeList optionRow)
open DemandTransformation (Goal Clause goalHolds goalUnknowns goalInputs Derives InputsBound)
open OrderedMatching (names namesList)
open OrderedRows (Holds)
open MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList)
open CollectionMatching (collectionTerm listUnknown listUnknown_ne listUnknown_injective untouched_name holds_congr
  goals_agree InScope AgreeOutside)
open Instantiation (BuildClauses)
open ScopeClauses (instantiateRelation instantiate_iff)
open UnificationClauses (triple)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar)

/-- The row of a bag or a set with a list, its rest an open tail: the rest's name itself. -/
def openRow (kind : CollType) (rest : String) (list : Tm) : Tm :=
  appTerm (symTerm 6) (appTerm (symTerm (collectionCode kind)) (appTerm list (toTerm (optionRow (some rest)))))

theorem inst_openRow (θ : ℕ → Expr) (kind : CollType) (rest : String) (list : Tm) :
    inst θ (openRow kind rest list) =
      .app (.sym 6) (.app (.sym (collectionCode kind)) (.app (inst θ list) (optionRow (some rest)))) := by
  simp [openRow, inst_toTerm]

/-- The goal reading the list of a bag or a set rest bound before into a fresh list. -/
def spliceGoal (avoid : List String) (next : ℕ) (kind : CollType) (rest : String) : Goal :=
  .ask CollectionMatching.unwrapRelation (.var (labelCode rest))
    (appTerm (symTerm (collectionCode kind)) (.var (listUnknown avoid next)))

mutual
  /-- **A pattern as a query asks it**, at the names bound before: a vector rest in `rests` closes the row of its
  vector's elements by its list; a collection whose rest is another name bound before is the row of its elements closed
  by that rest's list, which a goal reads off the rest into a fresh list; one whose rest nothing has bound yet carries
  that rest as an open tail; a binder keeps its body's request, and an explicit substitution is instantiated by a goal.
  A bag or set whose rest is a vector rest in `rests` is not asked. With the goals and the next fresh list. -/
  def requestRow? (rests avoid bound : List String) : ℕ → Pattern → Option (Tm × List Goal × ℕ)
    | next, .fvar name =>
        some (if name ∈ rests then OrderedRows.vectorTerm (.var (labelCode name)) else .var (labelCode name), [], next)
    | next, .bvar index => some (appTerm (symTerm 0) (RootRewritesOnTheStep.numeralTerm index), [], next)
    | next, .apply label arguments => (requestRows? rests avoid bound next arguments (symTerm 0)).map fun found =>
        (appTerm (symTerm 2) (appTerm (symTerm (labelCode label)) found.1), found.2.1, found.2.2)
    | next, .collection .vec elements none =>
        (requestRows? rests avoid bound next elements (symTerm 0)).map fun found =>
          (OrderedRows.vectorTerm found.1, found.2.1, found.2.2)
    | next, .collection .vec elements (some rest) =>
        if rest ∈ rests then (requestRows? rests avoid bound next elements (.var (labelCode rest))).map fun found =>
          (OrderedRows.vectorTerm found.1, found.2.1, found.2.2)
        else if rest ∈ bound then
          (requestRows? rests avoid bound (next + 1) elements (.var (listUnknown avoid next))).map fun found =>
            (collectionTerm .vec found.1, spliceGoal avoid next .vec rest :: found.2.1, found.2.2)
        else (requestRows? rests avoid bound next elements (symTerm 0)).map fun found =>
          (openRow .vec rest found.1, found.2.1, found.2.2)
    | next, .collection .hashBag elements none =>
        (requestRows? rests avoid bound next elements (symTerm 0)).map fun found =>
          (collectionTerm .hashBag found.1, found.2.1, found.2.2)
    | next, .collection .hashBag elements (some rest) =>
        if rest ∈ bound then
          if rest ∈ rests then none
          else (requestRows? rests avoid bound (next + 1) elements (.var (listUnknown avoid next))).map fun found =>
            (collectionTerm .hashBag found.1, spliceGoal avoid next .hashBag rest :: found.2.1, found.2.2)
        else (requestRows? rests avoid bound next elements (symTerm 0)).map fun found =>
          (openRow .hashBag rest found.1, found.2.1, found.2.2)
    | next, .collection .hashSet elements none =>
        (requestRows? rests avoid bound next elements (symTerm 0)).map fun found =>
          (collectionTerm .hashSet found.1, found.2.1, found.2.2)
    | next, .collection .hashSet elements (some rest) =>
        if rest ∈ bound then
          if rest ∈ rests then none
          else (requestRows? rests avoid bound (next + 1) elements (.var (listUnknown avoid next))).map fun found =>
            (collectionTerm .hashSet found.1, spliceGoal avoid next .hashSet rest :: found.2.1, found.2.2)
        else (requestRows? rests avoid bound next elements (symTerm 0)).map fun found =>
          (openRow .hashSet rest found.1, found.2.1, found.2.2)
    | next, .lambda binder body => (requestRow? rests avoid bound next body).map fun found =>
        (appTerm (symTerm 3) (appTerm (toTerm (optionRow binder)) found.1), found.2.1, found.2.2)
    | next, .multiLambda arity binders body => (requestRow? rests avoid bound next body).map fun found =>
        (appTerm (symTerm 4) (appTerm (RootRewritesOnTheStep.numeralTerm arity)
          (appTerm (toTerm (RootRewritesOnTheStep.namesRow binders)) found.1)), found.2.1, found.2.2)
    | next, .subst body value => (requestRow? rests avoid bound next body).bind fun bodyFound =>
        (requestRow? rests avoid bound bodyFound.2.2 value).map fun valueFound =>
          (.var (listUnknown avoid valueFound.2.2), bodyFound.2.1 ++ valueFound.2.1 ++
            [.ask instantiateRelation (triple (symTerm 0) valueFound.1 bodyFound.1)
              (.var (listUnknown avoid valueFound.2.2))], valueFound.2.2 + 1)

  /-- Patterns as a query asks them, as one list closed by a tail. -/
  def requestRows? (rests avoid bound : List String) : ℕ → List Pattern → Tm → Option (Tm × List Goal × ℕ)
    | next, [], close => some (close, [], next)
    | next, pattern :: patterns, close => (requestRow? rests avoid bound next pattern).bind fun head =>
        (requestRows? rests avoid bound head.2.2 patterns close).map fun tail =>
          (appTerm head.1 tail.1, head.2.1 ++ tail.2.1, tail.2.2)
end

/-! ## What a request mentions -/

section RequestScope

variable {rests avoid bound : List String}

mutual
  /-- **A request mentions its pattern's names and its own fresh lists.** -/
  theorem requestRow_scope : ∀ (p : Pattern) {next next' : ℕ} {t : Tm} {goals : List Goal},
      requestRow? rests avoid bound next p = some (t, goals, next') →
      next ≤ next' ∧ ∀ u ∈ unknowns t ++ goals.flatMap goalUnknowns, InScope avoid (names p) next next' u
    | .fvar name, _, _, _, _, lowered => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        refine ⟨le_rfl, fun u inside => .inl ⟨name, by simp [names], ?_⟩⟩
        split at inside <;> simpa using inside
    | .bvar _, _, _, _, _, lowered => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨le_rfl, fun u inside => by simp at inside⟩
    | .apply _ arguments, _, _, _, _, lowered => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨ordered, scope⟩ := requestRows_scope arguments found
        refine ⟨ordered, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          List.nil_append] at inside
        rcases scope u inside with inClose | within
        · simp at inClose
        · simpa only [names] using within
    | .collection .vec elements none, _, _, _, _, lowered => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨ordered, scope⟩ := requestRows_scope elements found
        refine ⟨ordered, fun u inside => ?_⟩
        rw [CollectionMatching.unknowns_vectorTerm] at inside
        rcases scope u inside with inClose | within
        · simp at inClose
        · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
    | .collection .vec elements (some rest), next, _, _, _, lowered => by
        simp only [requestRow?] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨ordered, scope⟩ := requestRows_scope elements found
          refine ⟨ordered, fun u inside => ?_⟩
          rw [CollectionMatching.unknowns_vectorTerm] at inside
          rcases scope u inside with inClose | within
          · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
            exact .inl ⟨rest, by simp [names], inClose⟩
          · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
        · split at lowered
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨ordered, scope⟩ := requestRows_scope elements found
            have widened : ∀ v, InScope avoid (namesList elements) (next + 1) last v →
                InScope avoid (names (.collection .vec elements (some rest))) next last v := fun v within =>
              within.widen (fun name member => by simp [names, member]) (Nat.le_succ next) le_rfl
            have fresh : InScope avoid (names (.collection .vec elements (some rest))) next last
                (listUnknown avoid next) := .inr ⟨next, le_rfl, by omega, rfl⟩
            refine ⟨le_trans (Nat.le_succ next) ordered, fun u inside => ?_⟩
            simp only [CollectionMatching.unknowns_collectionTerm, List.flatMap_cons, spliceGoal, goalUnknowns,
              DemandTransformation.unknowns_unknown, RootRewritesOnTheStep.unknowns_appTerm,
              RootRewritesOnTheStep.unknowns_symTerm, List.nil_append, List.mem_append, List.mem_singleton] at inside
            rcases inside with inList | (rfl | rfl) | inGoals
            · rcases scope u (List.mem_append_left _ inList) with inClose | within
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact fresh
              · exact widened u within
            · exact .inl ⟨rest, by simp [names], rfl⟩
            · exact fresh
            · rcases scope u (List.mem_append_right _ inGoals) with inClose | within
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact fresh
              · exact widened u within
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨ordered, scope⟩ := requestRows_scope elements found
            refine ⟨ordered, fun u inside => ?_⟩
            simp only [openRow, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
              Instantiation.unknowns_toTerm, List.nil_append, List.append_nil] at inside
            rcases scope u inside with inClose | within
            · simp at inClose
            · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
    | .collection .hashBag elements none, _, _, _, _, lowered => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨ordered, scope⟩ := requestRows_scope elements found
        refine ⟨ordered, fun u inside => ?_⟩
        rw [CollectionMatching.unknowns_collectionTerm] at inside
        rcases scope u inside with inClose | within
        · simp at inClose
        · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
    | .collection .hashBag elements (some rest), next, _, _, _, lowered => by
        simp only [requestRow?] at lowered
        split at lowered
        · split at lowered
          · cases lowered
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨ordered, scope⟩ := requestRows_scope elements found
            have widened : ∀ v, InScope avoid (namesList elements) (next + 1) last v →
                InScope avoid (names (.collection .hashBag elements (some rest))) next last v := fun v within =>
              within.widen (fun name member => by simp [names, member]) (Nat.le_succ next) le_rfl
            have fresh : InScope avoid (names (.collection .hashBag elements (some rest))) next last
                (listUnknown avoid next) := .inr ⟨next, le_rfl, by omega, rfl⟩
            refine ⟨le_trans (Nat.le_succ next) ordered, fun u inside => ?_⟩
            simp only [CollectionMatching.unknowns_collectionTerm, List.flatMap_cons, spliceGoal, goalUnknowns,
              DemandTransformation.unknowns_unknown, RootRewritesOnTheStep.unknowns_appTerm,
              RootRewritesOnTheStep.unknowns_symTerm, List.nil_append, List.mem_append, List.mem_singleton] at inside
            rcases inside with inList | (rfl | rfl) | inGoals
            · rcases scope u (List.mem_append_left _ inList) with inClose | within
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact fresh
              · exact widened u within
            · exact .inl ⟨rest, by simp [names], rfl⟩
            · exact fresh
            · rcases scope u (List.mem_append_right _ inGoals) with inClose | within
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact fresh
              · exact widened u within
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨ordered, scope⟩ := requestRows_scope elements found
          refine ⟨ordered, fun u inside => ?_⟩
          simp only [openRow, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
            Instantiation.unknowns_toTerm, List.nil_append, List.append_nil] at inside
          rcases scope u inside with inClose | within
          · simp at inClose
          · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
    | .collection .hashSet elements none, _, _, _, _, lowered => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨ordered, scope⟩ := requestRows_scope elements found
        refine ⟨ordered, fun u inside => ?_⟩
        rw [CollectionMatching.unknowns_collectionTerm] at inside
        rcases scope u inside with inClose | within
        · simp at inClose
        · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
    | .collection .hashSet elements (some rest), next, _, _, _, lowered => by
        simp only [requestRow?] at lowered
        split at lowered
        · split at lowered
          · cases lowered
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨ordered, scope⟩ := requestRows_scope elements found
            have widened : ∀ v, InScope avoid (namesList elements) (next + 1) last v →
                InScope avoid (names (.collection .hashSet elements (some rest))) next last v := fun v within =>
              within.widen (fun name member => by simp [names, member]) (Nat.le_succ next) le_rfl
            have fresh : InScope avoid (names (.collection .hashSet elements (some rest))) next last
                (listUnknown avoid next) := .inr ⟨next, le_rfl, by omega, rfl⟩
            refine ⟨le_trans (Nat.le_succ next) ordered, fun u inside => ?_⟩
            simp only [CollectionMatching.unknowns_collectionTerm, List.flatMap_cons, spliceGoal, goalUnknowns,
              DemandTransformation.unknowns_unknown, RootRewritesOnTheStep.unknowns_appTerm,
              RootRewritesOnTheStep.unknowns_symTerm, List.nil_append, List.mem_append, List.mem_singleton] at inside
            rcases inside with inList | (rfl | rfl) | inGoals
            · rcases scope u (List.mem_append_left _ inList) with inClose | within
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact fresh
              · exact widened u within
            · exact .inl ⟨rest, by simp [names], rfl⟩
            · exact fresh
            · rcases scope u (List.mem_append_right _ inGoals) with inClose | within
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact fresh
              · exact widened u within
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨ordered, scope⟩ := requestRows_scope elements found
          refine ⟨ordered, fun u inside => ?_⟩
          simp only [openRow, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
            Instantiation.unknowns_toTerm, List.nil_append, List.append_nil] at inside
          rcases scope u inside with inClose | within
          · simp at inClose
          · exact within.widen (fun name member => by simp [names, member]) le_rfl le_rfl
    | .lambda _ body, _, _, _, _, lowered => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨ordered, within⟩ := requestRow_scope body found
        refine ⟨ordered, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          Instantiation.unknowns_toTerm, List.nil_append] at inside
        exact (within u inside).widen (fun name member => by simpa [names] using member) le_rfl le_rfl
    | .multiLambda _ _ body, _, _, _, _, lowered => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨ordered, within⟩ := requestRow_scope body found
        refine ⟨ordered, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          Instantiation.unknowns_toTerm, RootRewritesOnTheStep.unknowns_numeralTerm, List.nil_append] at inside
        exact (within u inside).widen (fun name member => by simpa [names] using member) le_rfl le_rfl
    | .subst body value, next, _, _, _, lowered => by
        simp only [requestRow?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, middle⟩, bodyFound, ⟨valueRow, valueGoals, last⟩, valueFound, rfl, rfl, rfl⟩ :=
          lowered
        dsimp only at valueFound ⊢
        obtain ⟨bodyOrdered, bodyScoped⟩ := requestRow_scope body bodyFound
        obtain ⟨valueOrdered, valueScoped⟩ := requestRow_scope value valueFound
        refine ⟨by omega, fun u inside => ?_⟩
        have bodySide : ∀ v, InScope avoid (names body) next middle v →
            InScope avoid (names (.subst body value)) next (last + 1) v := fun v within =>
          within.widen (fun name member => by simp [names, member]) le_rfl (by omega)
        have valueSide : ∀ v, InScope avoid (names value) middle last v →
            InScope avoid (names (.subst body value)) next (last + 1) v := fun v within =>
          within.widen (fun name member => by simp [names, member]) bodyOrdered (by omega)
        have fresh : InScope avoid (names (.subst body value)) next (last + 1) (listUnknown avoid last) :=
          .inr ⟨last, by omega, by omega, rfl⟩
        simp only [DemandTransformation.unknowns_unknown, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          goalUnknowns, triple, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | (inBodyGoals | inValueGoals) | ((inValue | inBody) | rfl)
        · exact fresh
        · exact bodySide u (bodyScoped u (List.mem_append_right _ inBodyGoals))
        · exact valueSide u (valueScoped u (List.mem_append_right _ inValueGoals))
        · exact valueSide u (valueScoped u (List.mem_append_left _ inValue))
        · exact bodySide u (bodyScoped u (List.mem_append_left _ inBody))
        · exact fresh

  theorem requestRows_scope : ∀ (patterns : List Pattern) {next next' : ℕ} {close list : Tm} {goals : List Goal},
      requestRows? rests avoid bound next patterns close = some (list, goals, next') →
      next ≤ next' ∧ ∀ u ∈ unknowns list ++ goals.flatMap goalUnknowns,
        u ∈ unknowns close ∨ InScope avoid (namesList patterns) next next' u
    | [], _, _, _, _, _, lowered => by
        simp only [requestRows?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨le_rfl, fun u inside => .inl (by simpa using inside)⟩
    | pattern :: patterns, next, _, _, _, _, lowered => by
        simp only [requestRows?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨head, headGoals, middle⟩, headFound, ⟨tail, tailGoals, last⟩, tailFound, rfl, rfl, rfl⟩ := lowered
        obtain ⟨headOrdered, headScoped⟩ := requestRow_scope pattern headFound
        obtain ⟨tailOrdered, tailScoped⟩ := requestRows_scope patterns tailFound
        refine ⟨le_trans headOrdered tailOrdered, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, List.flatMap_append, List.mem_append] at inside
        have headSide : ∀ v, InScope avoid (names pattern) next middle v →
            InScope avoid (namesList (pattern :: patterns)) next last v := fun v within =>
          within.widen (fun name member => by simp [namesList, member]) le_rfl tailOrdered
        have tailSide : ∀ v, InScope avoid (namesList patterns) middle last v →
            InScope avoid (namesList (pattern :: patterns)) next last v := fun v within =>
          within.widen (fun name member => by simp [namesList, member]) headOrdered le_rfl
        rcases inside with (inHead | inTail) | inHeadGoals | inTailGoals
        · exact .inr (headSide u (headScoped u (List.mem_append_left _ inHead)))
        · rcases tailScoped u (List.mem_append_left _ inTail) with inClose | within
          · exact .inl inClose
          · exact .inr (tailSide u within)
        · exact .inr (headSide u (headScoped u (List.mem_append_right _ inHeadGoals)))
        · rcases tailScoped u (List.mem_append_right _ inTailGoals) with inClose | within
          · exact .inl inClose
          · exact .inr (tailSide u within)
end

end RequestScope

/-! ## The goals of a request in order -/

section RequestModes

variable {rests avoid bound : List String}

mutual
  /-- **A request's goals are bound in order from the names bound before**, and its row mentions those names, what
  its goals bind, and names bound by nothing yet. -/
  theorem requestRow_moded : ∀ (p : Pattern) {next next' : ℕ} {t : Tm} {goals : List Goal},
      requestRow? rests avoid bound next p = some (t, goals, next') → ∀ {before : List ℕ},
      (∀ name ∈ bound, labelCode name ∈ before) → (∀ name ∈ names p, name ∉ bound → labelCode name ∈ before) →
      InputsBound before goals ∧ ∀ u ∈ unknowns t,
        u ∈ before ++ goals.flatMap goalUnknowns ∨ ∃ name ∈ names p, name ∉ bound ∧ u = labelCode name
    | .fvar name, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        refine ⟨.nil before, fun u inside => ?_⟩
        have isName : u = labelCode name := by split at inside <;> simpa using inside
        subst isName
        by_cases inBound : name ∈ bound
        · exact .inl (List.mem_append_left _ (boundIn name inBound))
        · exact .inr ⟨name, by simp [names], inBound, rfl⟩
    | .bvar _, _, _, _, _, lowered, before, _, _ => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨.nil before, fun u inside => by simp at inside⟩
    | .apply _ arguments, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨flows, row⟩ := requestRows_moded arguments found boundIn
            (fun name inside => literal name (by simp [names, inside]))
        refine ⟨flows, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          List.nil_append] at inside
        rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
        · simp at inClose
        · exact .inl bound'
        · exact .inr ⟨name, by simpa [names] using member, outside, rfl⟩
    | .collection .vec elements none, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
            (fun name inside => literal name (by simp [names, inside]))
        refine ⟨flows, fun u inside => ?_⟩
        rw [CollectionMatching.unknowns_vectorTerm] at inside
        rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
        · simp at inClose
        · exact .inl bound'
        · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
    | .collection .vec elements (some rest), next, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
            (fun name inside => literal name (by simp [names, inside]))
          refine ⟨flows, fun u inside => ?_⟩
          rw [CollectionMatching.unknowns_vectorTerm] at inside
          rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
          · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
            subst inClose
            by_cases inBound : rest ∈ bound
            · exact .inl (List.mem_append_left _ (boundIn rest inBound))
            · exact .inr ⟨rest, by simp [names], inBound, rfl⟩
          · exact .inl bound'
          · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
        · rename_i notRest
          split at lowered
          · rename_i inBound
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨flows, row⟩ := requestRows_moded elements found
              (before := before ++ goalUnknowns (spliceGoal avoid next .vec rest))
              (fun name inside => List.mem_append_left _ (boundIn name inside))
              (fun name inside outside => List.mem_append_left _ (literal name (by simp [names, inside]) outside))
            refine ⟨.cons (fun x inside => ?_) flows, fun u inside => ?_⟩
            · simp only [spliceGoal, goalInputs, DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
              rw [inside]
              exact boundIn rest inBound
            · rw [CollectionMatching.unknowns_collectionTerm] at inside
              rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact .inl (List.mem_append_right _ (by simp [spliceGoal, goalUnknowns]))
              · refine .inl ?_
                simp only [List.flatMap_cons, List.mem_append] at bound' ⊢
                tauto
              · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
              (fun name inside => literal name (by simp [names, inside]))
            refine ⟨flows, fun u inside => ?_⟩
            simp only [openRow, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
              Instantiation.unknowns_toTerm, List.nil_append, List.append_nil] at inside
            rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
            · simp at inClose
            · exact .inl bound'
            · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
    | .collection .hashBag elements none, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
            (fun name inside => literal name (by simp [names, inside]))
        refine ⟨flows, fun u inside => ?_⟩
        rw [CollectionMatching.unknowns_collectionTerm] at inside
        rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
        · simp at inClose
        · exact .inl bound'
        · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
    | .collection .hashBag elements (some rest), next, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?] at lowered
        split at lowered
        · rename_i inBound
          split at lowered
          · cases lowered
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨flows, row⟩ := requestRows_moded elements found
              (before := before ++ goalUnknowns (spliceGoal avoid next .hashBag rest))
              (fun name inside => List.mem_append_left _ (boundIn name inside))
              (fun name inside outside => List.mem_append_left _ (literal name (by simp [names, inside]) outside))
            refine ⟨.cons (fun x inside => ?_) flows, fun u inside => ?_⟩
            · simp only [spliceGoal, goalInputs, DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
              rw [inside]
              exact boundIn rest inBound
            · rw [CollectionMatching.unknowns_collectionTerm] at inside
              rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact .inl (List.mem_append_right _ (by simp [spliceGoal, goalUnknowns]))
              · refine .inl ?_
                simp only [List.flatMap_cons, List.mem_append] at bound' ⊢
                tauto
              · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
            (fun name inside => literal name (by simp [names, inside]))
          refine ⟨flows, fun u inside => ?_⟩
          simp only [openRow, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
            Instantiation.unknowns_toTerm, List.nil_append, List.append_nil] at inside
          rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
          · simp at inClose
          · exact .inl bound'
          · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
    | .collection .hashSet elements none, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
            (fun name inside => literal name (by simp [names, inside]))
        refine ⟨flows, fun u inside => ?_⟩
        rw [CollectionMatching.unknowns_collectionTerm] at inside
        rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
        · simp at inClose
        · exact .inl bound'
        · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
    | .collection .hashSet elements (some rest), next, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?] at lowered
        split at lowered
        · rename_i inBound
          split at lowered
          · cases lowered
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨flows, row⟩ := requestRows_moded elements found
              (before := before ++ goalUnknowns (spliceGoal avoid next .hashSet rest))
              (fun name inside => List.mem_append_left _ (boundIn name inside))
              (fun name inside outside => List.mem_append_left _ (literal name (by simp [names, inside]) outside))
            refine ⟨.cons (fun x inside => ?_) flows, fun u inside => ?_⟩
            · simp only [spliceGoal, goalInputs, DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
              rw [inside]
              exact boundIn rest inBound
            · rw [CollectionMatching.unknowns_collectionTerm] at inside
              rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
              · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inClose
                subst inClose
                exact .inl (List.mem_append_right _ (by simp [spliceGoal, goalUnknowns]))
              · refine .inl ?_
                simp only [List.flatMap_cons, List.mem_append] at bound' ⊢
                tauto
              · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨flows, row⟩ := requestRows_moded elements found boundIn
            (fun name inside => literal name (by simp [names, inside]))
          refine ⟨flows, fun u inside => ?_⟩
          simp only [openRow, RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
            Instantiation.unknowns_toTerm, List.nil_append, List.append_nil] at inside
          rcases row u inside with inClose | bound' | ⟨name, member, outside, rfl⟩
          · simp at inClose
          · exact .inl bound'
          · exact .inr ⟨name, by simp [names, member], outside, rfl⟩
    | .lambda _ body, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨flows, row⟩ := requestRow_moded body found boundIn
          (fun name inside => literal name (by simpa [names] using inside))
        refine ⟨flows, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          Instantiation.unknowns_toTerm, List.nil_append] at inside
        rcases row u inside with bound' | ⟨name, member, outside, rfl⟩
        · exact .inl bound'
        · exact .inr ⟨name, by simpa [names] using member, outside, rfl⟩
    | .multiLambda _ _ body, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨flows, row⟩ := requestRow_moded body found boundIn
          (fun name inside => literal name (by simpa [names] using inside))
        refine ⟨flows, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, RootRewritesOnTheStep.unknowns_symTerm,
          Instantiation.unknowns_toTerm, RootRewritesOnTheStep.unknowns_numeralTerm, List.nil_append] at inside
        rcases row u inside with bound' | ⟨name, member, outside, rfl⟩
        · exact .inl bound'
        · exact .inr ⟨name, by simpa [names] using member, outside, rfl⟩
    | .subst body value, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRow?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, middle⟩, bodyFound, ⟨valueRow, valueGoals, last⟩, valueFound, rfl, rfl, rfl⟩ :=
          lowered
        dsimp only at valueFound ⊢
        obtain ⟨bodyFlows, bodyRowIn⟩ := requestRow_moded body bodyFound boundIn
          (fun name inside => literal name (by simp [names, inside]))
        obtain ⟨valueFlows, valueRowIn⟩ := requestRow_moded value valueFound
          (before := before ++ bodyGoals.flatMap goalUnknowns)
          (fun name inside => List.mem_append_left _ (boundIn name inside))
          (fun name inside outside => List.mem_append_left _ (literal name (by simp [names, inside]) outside))
        have bodyIn : ∀ u ∈ unknowns bodyRow, u ∈ before ++ (bodyGoals ++ valueGoals).flatMap goalUnknowns :=
          fun u inside => by
            rcases bodyRowIn u inside with bound' | ⟨name, member, outside, rfl⟩
            · simp only [List.flatMap_append, List.mem_append] at bound' ⊢
              tauto
            · exact List.mem_append_left _ (literal name (by simp [names, member]) outside)
        have valueIn : ∀ u ∈ unknowns valueRow, u ∈ before ++ (bodyGoals ++ valueGoals).flatMap goalUnknowns :=
          fun u inside => by
            rcases valueRowIn u inside with bound' | ⟨name, member, outside, rfl⟩
            · simp only [List.flatMap_append, List.mem_append] at bound' ⊢
              tauto
            · exact List.mem_append_left _ (literal name (by simp [names, member]) outside)
        refine ⟨(bodyFlows.append valueFlows).append (.cons (fun x inside => ?_) (.nil _)), fun u inside => ?_⟩
        · simp only [goalInputs, triple, RootRewritesOnTheStep.unknowns_appTerm,
            RootRewritesOnTheStep.unknowns_symTerm, List.nil_append, List.mem_append] at inside
          rcases inside with inValue | inBody
          · exact valueIn x inValue
          · exact bodyIn x inBody
        · simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
          subst inside
          refine .inl (List.mem_append_right _ ?_)
          simp [goalUnknowns]

  theorem requestRows_moded : ∀ (patterns : List Pattern) {next next' : ℕ} {close list : Tm} {goals : List Goal},
      requestRows? rests avoid bound next patterns close = some (list, goals, next') → ∀ {before : List ℕ},
      (∀ name ∈ bound, labelCode name ∈ before) →
      (∀ name ∈ namesList patterns, name ∉ bound → labelCode name ∈ before) →
      InputsBound before goals ∧ ∀ u ∈ unknowns list, u ∈ unknowns close ∨
        u ∈ before ++ goals.flatMap goalUnknowns ∨ ∃ name ∈ namesList patterns, name ∉ bound ∧ u = labelCode name
    | [], _, _, _, _, _, lowered, before, _, _ => by
        simp only [requestRows?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨.nil before, fun u inside => .inl inside⟩
    | pattern :: patterns, _, _, _, _, _, lowered, before, boundIn, literal => by
        simp only [requestRows?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨head, headGoals, middle⟩, headFound, ⟨tail, tailGoals, last⟩, tailFound, rfl, rfl, rfl⟩ := lowered
        obtain ⟨headFlows, headRow⟩ := requestRow_moded pattern headFound boundIn
          (fun name inside => literal name (by simp [namesList, inside]))
        obtain ⟨tailFlows, tailRow⟩ := requestRows_moded patterns tailFound
          (before := before ++ headGoals.flatMap goalUnknowns)
          (fun name inside => List.mem_append_left _ (boundIn name inside))
          (fun name inside outside => List.mem_append_left _ (literal name (by simp [namesList, inside]) outside))
        refine ⟨headFlows.append tailFlows, fun u inside => ?_⟩
        simp only [RootRewritesOnTheStep.unknowns_appTerm, List.mem_append] at inside
        rcases inside with inHead | inTail
        · rcases headRow u inHead with bound' | ⟨name, member, outside, rfl⟩
          · refine .inr (.inl ?_)
            simp only [List.flatMap_append, List.mem_append] at bound' ⊢
            tauto
          · exact .inr (.inr ⟨name, by simp [namesList, member], outside, rfl⟩)
        · rcases tailRow u inTail with inClose | bound' | ⟨name, member, outside, rfl⟩
          · exact .inl inClose
          · refine .inr (.inl ?_)
            simp only [List.flatMap_append, List.mem_append] at bound' ⊢
            tauto
          · exact .inr (.inr ⟨name, by simp [namesList, member], outside, rfl⟩)
end

end RequestModes

/-! ## A request is the instance of its pattern -/

section RequestRows

variable {R : Relations} {program : List Clause} {rests avoid bound : List String}

mutual
  /-- **A request whose goals hold is the instance of its pattern**, at bindings that leave the bag and set rests
  bound by nothing yet unbound. -/
  theorem requestRow_sound (build : BuildClauses program) : ∀ (p : Pattern) {next next' : ℕ} {t : Tm}
      {goals : List Goal}, requestRow? rests avoid bound next p = some (t, goals, next') →
      ∀ {θ : ℕ → Expr} {witness : Bindings}, (∀ name ∈ names p, Holds rests θ witness name) →
      (∀ pair ∈ bagRests p, pair.1 ∉ bound → witness.find? (·.1 == pair.1) = none) →
      (∀ rest ∈ vectorRests p, rest ∉ rests → rest ∉ bound → witness.find? (·.1 == rest) = none) →
      (∀ g ∈ goals, goalHolds R (Derives R program) θ g) → inst θ t = encode (applyBindings witness p)
    | .fvar name, _, _, _, _, lowered, θ, witness, holds, _, _, _ => by
        have held := holds name (by simp [names])
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        unfold OrderedRows.Holds at held
        split at held
        · rename_i inRests
          obtain ⟨tail, value, listed⟩ := held
          rw [ite_eq_left inRests, OrderedRows.inst_vectorTerm (list := .var (labelCode name)) (items := tail) listed]
          exact congrArg encode value.symm
        · rename_i outside
          rw [ite_eq_right outside]
          exact held
    | .bvar _, _, _, _, _, lowered, _, _, _, _, _, _ => by
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        simp [applyBindings, encode]
    | .apply _ arguments, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        have listed := requestRows_sound build arguments found (by simpa only [names] using holds)
          (by simpa only [bagRests] using opened)
          (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := []) (by simp [encodeList])
        simp [applyBindings, encode, listed]
    | .collection .vec elements none, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        rw [OrderedRows.inst_vectorTerm (requestRows_sound build elements found
          (by simpa only [names, Option.toList_none, List.append_nil] using holds)
          (by simpa only [bagRests] using opened)
          (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := []) (by simp [encodeList]))]
        simp [applyBindings]
    | .collection .vec elements (some rest), _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?] at lowered
        split at lowered
        · rename_i inRests
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          have held := holds rest (by simp [names])
          simp only [OrderedRows.Holds, ite_eq_left inRests] at held
          obtain ⟨tail, value, closed⟩ := held
          rw [OrderedRows.inst_vectorTerm (requestRows_sound build elements found
            (fun name member => holds name (by simp [names, member])) (by simpa only [bagRests] using opened)
            (fun r inside => vOpened r (by simp [vectorRests, inside]))
            goals (tail := tail) closed)]
          simp only [lookupOrFvar, applyBindings] at value
          cases foundRest : witness.find? (·.1 == rest) with
          | none => simp [foundRest] at value
          | some entry =>
            obtain ⟨_, restValue⟩ := entry
            simp only [foundRest] at value
            subst value
            simp [applyBindings, foundRest]
        · rename_i notRest
          split at lowered
          · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have unwrapped := goals _ List.mem_cons_self
            simp only [spliceGoal, goalHolds, DemandTransformation.inst_unknown, RootRewritesOnTheStep.inst_appTerm,
              RootRewritesOnTheStep.inst_symTerm] at unwrapped
            have restRow := CollectionMatching.unwrap_sound build.onlyUnwraps unwrapped
            have restHolds := holds rest (by simp [names])
            simp only [OrderedRows.Holds, ite_eq_right notRest] at restHolds
            obtain ⟨items, restValue, listIs⟩ := PatternRows.encode_closed_inv (restHolds.symm.trans restRow).symm
            have listed := requestRows_sound build elements found
              (fun name member => holds name (by simp [names, member]))
              (fun pair member => opened pair (by simp [bagRests, member]))
              (fun r inside => vOpened r (by simp [vectorRests, inside]))
              (fun g inside => goals g (List.mem_cons_of_mem _ inside)) (tail := items)
              (by rw [DemandTransformation.inst_unknown]; exact listIs)
            rw [CollectionMatching.inst_collectionTerm, listed,
              MatchesAndInstances.applyBindings_collection_rest
                (CollectionMatching.find_of_lookup_collection restValue), CollectionMatching.encode_collection]
          · rename_i outside
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have listed := requestRows_sound build elements found
              (fun name member => holds name (by simp [names, member]))
              (fun pair member => opened pair (by simp [bagRests, member]))
              (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := [])
              (by simp [encodeList])
            rw [List.append_nil] at listed
            have absent := vOpened rest (by simp [vectorRests]) notRest outside
            simp [inst_openRow, listed, applyBindings, encode, absent]
    | .collection .hashBag elements none, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        have listed := requestRows_sound build elements found
          (fun name member => holds name (by simpa [names] using member))
          (fun pair member => opened pair (by simpa [bagRests] using member))
          (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := [])
          (by simp [encodeList])
        rw [List.append_nil] at listed
        rw [CollectionMatching.inst_collectionTerm, listed]
        simp [applyBindings, encode, optionRow]
    | .collection .hashBag elements (some rest), next, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?] at lowered
        split at lowered
        · split at lowered
          · cases lowered
          · rename_i notRest
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have unwrapped := goals _ List.mem_cons_self
            simp only [spliceGoal, goalHolds, DemandTransformation.inst_unknown, RootRewritesOnTheStep.inst_appTerm,
              RootRewritesOnTheStep.inst_symTerm] at unwrapped
            have restRow := CollectionMatching.unwrap_sound build.onlyUnwraps unwrapped
            have restHolds := holds rest (by simp [names])
            simp only [OrderedRows.Holds, ite_eq_right notRest] at restHolds
            obtain ⟨items, restValue, listIs⟩ := PatternRows.encode_closed_inv (restHolds.symm.trans restRow).symm
            have listed := requestRows_sound build elements found
              (fun name member => holds name (by simp [names, member]))
              (fun pair member => opened pair (by simp [bagRests, member]))
              (fun r inside => vOpened r (by simp [vectorRests, inside]))
              (fun g inside => goals g (List.mem_cons_of_mem _ inside)) (tail := items)
              (by rw [DemandTransformation.inst_unknown]; exact listIs)
            rw [CollectionMatching.inst_collectionTerm, listed,
              MatchesAndInstances.applyBindings_collection_rest
                (CollectionMatching.find_of_lookup_collection restValue), CollectionMatching.encode_collection]
        · rename_i outside
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          have listed := requestRows_sound build elements found
            (fun name member => holds name (by simp [names, member]))
            (fun pair member => opened pair (by simp [bagRests, member]))
            (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := [])
            (by simp [encodeList])
          rw [List.append_nil] at listed
          have absent := opened (rest, .hashBag) (by simp [bagRests]) outside
          simp [inst_openRow, listed, applyBindings, encode, absent]
    | .collection .hashSet elements none, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        have listed := requestRows_sound build elements found
          (fun name member => holds name (by simpa [names] using member))
          (fun pair member => opened pair (by simpa [bagRests] using member))
          (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := [])
          (by simp [encodeList])
        rw [List.append_nil] at listed
        rw [CollectionMatching.inst_collectionTerm, listed]
        simp [applyBindings, encode, optionRow]
    | .collection .hashSet elements (some rest), next, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?] at lowered
        split at lowered
        · split at lowered
          · cases lowered
          · rename_i notRest
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have unwrapped := goals _ List.mem_cons_self
            simp only [spliceGoal, goalHolds, DemandTransformation.inst_unknown, RootRewritesOnTheStep.inst_appTerm,
              RootRewritesOnTheStep.inst_symTerm] at unwrapped
            have restRow := CollectionMatching.unwrap_sound build.onlyUnwraps unwrapped
            have restHolds := holds rest (by simp [names])
            simp only [OrderedRows.Holds, ite_eq_right notRest] at restHolds
            obtain ⟨items, restValue, listIs⟩ := PatternRows.encode_closed_inv (restHolds.symm.trans restRow).symm
            have listed := requestRows_sound build elements found
              (fun name member => holds name (by simp [names, member]))
              (fun pair member => opened pair (by simp [bagRests, member]))
              (fun r inside => vOpened r (by simp [vectorRests, inside]))
              (fun g inside => goals g (List.mem_cons_of_mem _ inside)) (tail := items)
              (by rw [DemandTransformation.inst_unknown]; exact listIs)
            rw [CollectionMatching.inst_collectionTerm, listed,
              MatchesAndInstances.applyBindings_collection_rest
                (CollectionMatching.find_of_lookup_collection restValue), CollectionMatching.encode_collection]
        · rename_i outside
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          have listed := requestRows_sound build elements found
            (fun name member => holds name (by simp [names, member]))
            (fun pair member => opened pair (by simp [bagRests, member]))
            (fun r inside => vOpened r (by simp [vectorRests, inside])) goals (tail := [])
            (by simp [encodeList])
          rw [List.append_nil] at listed
          have absent := opened (rest, .hashSet) (by simp [bagRests]) outside
          simp [inst_openRow, listed, applyBindings, encode, absent]
    | .lambda binder body, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        have bodyIs := requestRow_sound build body found
          (fun name inside => holds name (by simpa [names] using inside))
          (fun pair inside => opened pair (by simpa [bagRests] using inside))
          (fun r inside => vOpened r (by simpa [vectorRests] using inside)) goals
        simp [applyBindings, encode, inst_toTerm, bodyIs]
    | .multiLambda arity binders body, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        have bodyIs := requestRow_sound build body found
          (fun name inside => holds name (by simpa [names] using inside))
          (fun pair inside => opened pair (by simpa [bagRests] using inside))
          (fun r inside => vOpened r (by simpa [vectorRests] using inside)) goals
        simp [applyBindings, encode, inst_toTerm, bodyIs]
    | .subst body value, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals => by
        simp only [requestRow?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, middle⟩, bodyFound, ⟨valueRow, valueGoals, last⟩, valueFound, rfl, rfl, rfl⟩ :=
          lowered
        have bodyIs := requestRow_sound build body bodyFound
          (fun name inside => holds name (by simp [names, inside]))
          (fun pair inside => opened pair (by simp [bagRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun g inside => goals g (List.mem_append_left _ (List.mem_append_left _ inside)))
        have valueIs := requestRow_sound build value valueFound
          (fun name inside => holds name (by simp [names, inside]))
          (fun pair inside => opened pair (by simp [bagRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun g inside => goals g (List.mem_append_left _ (List.mem_append_right _ inside)))
        have asked := goals _ (List.mem_append_right _ List.mem_cons_self)
        simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, bodyIs, valueIs] at asked
        rw [DemandTransformation.inst_unknown, (instantiate_iff build.scope 0 _ _).mp asked]
        simp [applyBindings, instantiateBVar]

  theorem requestRows_sound (build : BuildClauses program) : ∀ (patterns : List Pattern) {next next' : ℕ}
      {close list : Tm} {goals : List Goal},
      requestRows? rests avoid bound next patterns close = some (list, goals, next') →
      ∀ {θ : ℕ → Expr} {witness : Bindings}, (∀ name ∈ namesList patterns, Holds rests θ witness name) →
      (∀ pair ∈ bagRestsList patterns, pair.1 ∉ bound → witness.find? (·.1 == pair.1) = none) →
      (∀ rest ∈ vectorRestsList patterns, rest ∉ rests → rest ∉ bound → witness.find? (·.1 == rest) = none) →
      (∀ g ∈ goals, goalHolds R (Derives R program) θ g) → ∀ {tail : List Pattern}, inst θ close = encodeList tail →
      inst θ list = encodeList (patterns.map (applyBindings witness) ++ tail)
    | [], _, _, _, _, _, lowered, θ, _, _, _, _, _, tail, closed => by
        simp only [requestRows?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        simpa using closed
    | pattern :: patterns, _, _, _, _, _, lowered, θ, witness, holds, opened, vOpened, goals, tail, closed => by
        simp only [requestRows?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨head, headGoals, middle⟩, headFound, ⟨tailRow, tailGoals, last⟩, tailFound, rfl, rfl, rfl⟩ := lowered
        simp only [RootRewritesOnTheStep.inst_appTerm, List.map_cons, List.cons_append, encodeList]
        rw [requestRow_sound build pattern headFound (fun name inside => holds name (by simp [namesList, inside]))
            (fun pair inside => opened pair (by simp [bagRestsList, inside]))
            (fun r inside => vOpened r (by simp [vectorRestsList, inside]))
            (fun g inside => goals g (List.mem_append_left _ inside)),
          requestRows_sound build patterns tailFound (fun name inside => holds name (by simp [namesList, inside]))
            (fun pair inside => opened pair (by simp [bagRestsList, inside]))
            (fun r inside => vOpened r (by simp [vectorRestsList, inside]))
            (fun g inside => goals g (List.mem_append_right _ inside)) closed]
end

mutual
  /-- **Every instance of a pattern at bindings that settle its bound rests is a request whose goals hold**, changed
  only at the request's own fresh lists. -/
  theorem requestRow_complete (build : BuildClauses program) : ∀ (p : Pattern) {next next' : ℕ} {t : Tm}
      {goals : List Goal}, requestRow? rests avoid bound next p = some (t, goals, next') →
      (∀ name ∈ names p, name ∈ avoid) → ∀ {witness : Bindings},
      (∀ pair ∈ bagRests p, pair.1 ∈ bound →
        ∃ tail, witness.find? (·.1 == pair.1) = some (pair.1, .collection pair.2 tail none)) →
      (∀ pair ∈ bagRests p, pair.1 ∉ bound → witness.find? (·.1 == pair.1) = none) →
      (∀ rest ∈ vectorRests p, rest ∉ rests → rest ∈ bound →
        ∃ tail, witness.find? (·.1 == rest) = some (rest, .collection .vec tail none)) →
      (∀ rest ∈ vectorRests p, rest ∉ rests → rest ∉ bound → witness.find? (·.1 == rest) = none) →
      ∀ {θ : ℕ → Expr}, (∀ name ∈ names p, Holds rests θ witness name) →
      ∃ θ', AgreeOutside avoid next next' θ θ' ∧ inst θ' t = encode (applyBindings witness p) ∧
        ∀ g ∈ goals, goalHolds R (Derives R program) θ' g
    | .fvar name, _, _, _, _, lowered, _, witness, _, opened, _, vOpened, θ, holds => by
        have rowIs := requestRow_sound (R := R) build (.fvar name) lowered holds opened vOpened
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨θ, AgreeOutside.refl θ, rowIs fun _ inside => absurd inside List.not_mem_nil,
          fun _ inside => absurd inside List.not_mem_nil⟩
    | .bvar index, _, _, _, _, lowered, _, witness, _, opened, _, vOpened, θ, holds => by
        have rowIs := requestRow_sound (R := R) build (.bvar index) lowered holds opened vOpened
        simp only [requestRow?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨θ, AgreeOutside.refl θ, rowIs fun _ inside => absurd inside List.not_mem_nil,
          fun _ inside => absurd inside List.not_mem_nil⟩
    | .apply _ arguments, _, _, _, _, lowered, named, witness, settled, opened, vSettled, vOpened, θ, holds => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build arguments found
          (by simpa only [names] using named) (by simpa only [bagRests] using settled)
          (by simpa only [bagRests] using opened)
          (fun r inside => vSettled r (by simp [vectorRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside])) (by simpa only [names] using holds) (tail := [])
          (by simp [encodeList]) (fun u inside => by simp at inside)
        exact ⟨θ', agree, by simp [applyBindings, encode, listed], goalsHold⟩
    | .collection .vec elements none, _, _, _, _, lowered, named, witness, settled, opened,
        vSettled, vOpened, θ, holds => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
          (fun name inside => named name (by simpa [names] using inside))
          (by simpa only [bagRests] using settled) (by simpa only [bagRests] using opened)
          (fun r inside => vSettled r (by simp [vectorRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun name inside => holds name (by simpa [names] using inside)) (tail := [])
          (by simp [encodeList]) (fun u inside => by simp at inside)
        refine ⟨θ', agree, ?_, goalsHold⟩
        rw [OrderedRows.inst_vectorTerm listed]
        simp [applyBindings]
    | .collection .vec elements (some rest), next, _, _, _, lowered, named, witness, settled, opened,
        vSettled, vOpened, θ, holds => by
        simp only [requestRow?] at lowered
        split at lowered
        · rename_i inRests
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          have held := holds rest (by simp [names])
          simp only [OrderedRows.Holds, ite_eq_left inRests] at held
          obtain ⟨tail, value, closed⟩ := held
          obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
            (fun name inside => named name (by simp [names, inside]))
            (by simpa only [bagRests] using settled) (by simpa only [bagRests] using opened)
            (fun r inside => vSettled r (by simp [vectorRests, inside]))
            (fun r inside => vOpened r (by simp [vectorRests, inside]))
            (fun name inside => holds name (by simp [names, inside])) (tail := tail)
            (by rw [DemandTransformation.inst_unknown]; exact closed)
            (fun u inside => by
              simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
              subst inside
              exact untouched_name (named rest (by simp [names])) _ _)
          refine ⟨θ', agree, ?_, goalsHold⟩
          rw [OrderedRows.inst_vectorTerm listed]
          simp only [lookupOrFvar, applyBindings] at value
          cases foundRest : witness.find? (·.1 == rest) with
          | none => simp [foundRest] at value
          | some entry =>
            obtain ⟨_, restValue⟩ := entry
            simp only [foundRest] at value
            subst value
            simp [applyBindings, foundRest]
        · rename_i notRest
          split at lowered
          · rename_i inBound
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, elementGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have restNamed := named rest (by simp [names])
            obtain ⟨items, restFound⟩ := vSettled rest (by simp [vectorRests]) notRest inBound
            have ordered := (requestRows_scope elements found).1
            obtain ⟨θ₁, θ₁Is⟩ : ∃ θ₁ : ℕ → Expr, θ₁ = Function.update θ (listUnknown avoid next) (encodeList items) :=
              ⟨_, rfl⟩
            have freshList : ∀ k, next + 1 ≤ k → listUnknown avoid next ≠ listUnknown avoid k := fun k low same => by
              have := listUnknown_injective avoid same
              omega
            obtain ⟨θ₂, agree₂, listed, goalsHold⟩ := requestRows_complete build elements found
              (fun name inside => named name (by simp [names, inside]))
              (fun pair inside => settled pair (by simp [bagRests, inside]))
              (fun pair inside => opened pair (by simp [bagRests, inside]))
              (fun r inside => vSettled r (by simp [vectorRests, inside]))
              (fun r inside => vOpened r (by simp [vectorRests, inside])) (θ := θ₁)
              (fun name inside => holds_congr (by
                rw [θ₁Is]
                exact Function.update_of_ne (listUnknown_ne (named name (by simp [names, inside])) next).symm _ _)
                (holds name (by simp [names, inside]))) (tail := items) (by simp [θ₁Is])
              (fun u inside => by
                simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
                subst inside
                exact fun k low _ => freshList k low)
            have listRow : θ₂ (listUnknown avoid next) = encodeList items := by
              rw [agree₂ _ fun k low _ => freshList k low, θ₁Is, Function.update_self]
            have restRow : θ₂ (labelCode rest) = encode (.collection .vec items none) := by
              rw [agree₂ _ (untouched_name restNamed _ _), θ₁Is,
                Function.update_of_ne (listUnknown_ne restNamed next).symm]
              have held := holds rest (by simp [names])
              simp only [OrderedRows.Holds, ite_eq_right notRest] at held
              rw [held]
              simp [lookupOrFvar, applyBindings, restFound]
            refine ⟨θ₂, fun u untouched => ?_, ?_, fun g inside => ?_⟩
            · rw [agree₂ u fun k low high => untouched k (by omega) high, θ₁Is]
              exact Function.update_of_ne (untouched next le_rfl (lt_of_lt_of_le (Nat.lt_succ_self next) ordered)) _ _
            · rw [CollectionMatching.inst_collectionTerm, listed, MatchesAndInstances.applyBindings_collection_rest
                restFound, CollectionMatching.encode_collection]
            · rcases List.mem_cons.mp inside with rfl | inElements
              · simp only [spliceGoal, goalHolds, DemandTransformation.inst_unknown,
                  RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm, restRow, listRow,
                  CollectionMatching.encode_collection]
                exact CollectionMatching.unwrap_complete build.unwraps (encodeList items)
              · exact goalsHold g inElements
          · rename_i outside
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
              (fun name inside => named name (by simp [names, inside]))
              (fun pair inside => settled pair (by simp [bagRests, inside]))
              (fun pair inside => opened pair (by simp [bagRests, inside]))
              (fun r inside => vSettled r (by simp [vectorRests, inside]))
              (fun r inside => vOpened r (by simp [vectorRests, inside]))
              (fun name inside => holds name (by simp [names, inside])) (tail := [])
              (by simp [encodeList]) (fun u inside => by simp at inside)
            refine ⟨θ', agree, ?_, goalsHold⟩
            rw [List.append_nil] at listed
            have absent := vOpened rest (by simp [vectorRests]) notRest outside
            simp [inst_openRow, listed, applyBindings, encode, absent]
    | .collection .hashBag elements none, _, _, _, _, lowered, named, witness, settled, opened,
        vSettled, vOpened, θ, holds => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
          (fun name inside => named name (by simpa [names] using inside))
          (fun pair inside => settled pair (by simpa [bagRests] using inside))
          (fun pair inside => opened pair (by simpa [bagRests] using inside))
          (fun r inside => vSettled r (by simp [vectorRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun name inside => holds name (by simpa [names] using inside)) (tail := [])
          (by simp [encodeList]) (fun u inside => by simp at inside)
        refine ⟨θ', agree, ?_, goalsHold⟩
        rw [List.append_nil] at listed
        rw [CollectionMatching.inst_collectionTerm, listed]
        simp [applyBindings, encode, optionRow]
    | .collection .hashBag elements (some rest), next, _, _, _, lowered, named, witness, settled, opened, vSettled,
        vOpened, θ, holds => by
        simp only [requestRow?] at lowered
        split at lowered
        · rename_i inBound
          split at lowered
          · cases lowered
          · rename_i notRest
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, elementGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have restNamed := named rest (by simp [names])
            obtain ⟨items, restFound⟩ := settled (rest, .hashBag) (by simp [bagRests]) inBound
            have ordered := (requestRows_scope elements found).1
            obtain ⟨θ₁, θ₁Is⟩ : ∃ θ₁ : ℕ → Expr, θ₁ = Function.update θ (listUnknown avoid next) (encodeList items) :=
              ⟨_, rfl⟩
            have freshList : ∀ k, next + 1 ≤ k → listUnknown avoid next ≠ listUnknown avoid k := fun k low same => by
              have := listUnknown_injective avoid same
              omega
            obtain ⟨θ₂, agree₂, listed, goalsHold⟩ := requestRows_complete build elements found
              (fun name inside => named name (by simp [names, inside]))
              (fun pair inside => settled pair (by simp [bagRests, inside]))
              (fun pair inside => opened pair (by simp [bagRests, inside]))
              (fun r inside => vSettled r (by simp [vectorRests, inside]))
              (fun r inside => vOpened r (by simp [vectorRests, inside])) (θ := θ₁)
              (fun name inside => holds_congr (by
                rw [θ₁Is]
                exact Function.update_of_ne (listUnknown_ne (named name (by simp [names, inside])) next).symm _ _)
                (holds name (by simp [names, inside]))) (tail := items) (by simp [θ₁Is])
              (fun u inside => by
                simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
                subst inside
                exact fun k low _ => freshList k low)
            have listRow : θ₂ (listUnknown avoid next) = encodeList items := by
              rw [agree₂ _ fun k low _ => freshList k low, θ₁Is, Function.update_self]
            have restRow : θ₂ (labelCode rest) = encode (.collection .hashBag items none) := by
              rw [agree₂ _ (untouched_name restNamed _ _), θ₁Is,
                Function.update_of_ne (listUnknown_ne restNamed next).symm]
              have held := holds rest (by simp [names])
              simp only [OrderedRows.Holds, ite_eq_right notRest] at held
              rw [held]
              simp [lookupOrFvar, applyBindings, restFound]
            refine ⟨θ₂, fun u untouched => ?_, ?_, fun g inside => ?_⟩
            · rw [agree₂ u fun k low high => untouched k (by omega) high, θ₁Is]
              exact Function.update_of_ne (untouched next le_rfl (lt_of_lt_of_le (Nat.lt_succ_self next) ordered)) _ _
            · rw [CollectionMatching.inst_collectionTerm, listed, MatchesAndInstances.applyBindings_collection_rest
                restFound, CollectionMatching.encode_collection]
            · rcases List.mem_cons.mp inside with rfl | inElements
              · simp only [spliceGoal, goalHolds, DemandTransformation.inst_unknown,
                  RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm, restRow, listRow,
                  CollectionMatching.encode_collection]
                exact CollectionMatching.unwrap_complete build.unwraps (encodeList items)
              · exact goalsHold g inElements
        · rename_i outside
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
            (fun name inside => named name (by simp [names, inside]))
            (fun pair inside => settled pair (by simp [bagRests, inside]))
            (fun pair inside => opened pair (by simp [bagRests, inside]))
            (fun r inside => vSettled r (by simp [vectorRests, inside]))
            (fun r inside => vOpened r (by simp [vectorRests, inside]))
            (fun name inside => holds name (by simp [names, inside])) (tail := [])
            (by simp [encodeList]) (fun u inside => by simp at inside)
          refine ⟨θ', agree, ?_, goalsHold⟩
          rw [List.append_nil] at listed
          have absent := opened (rest, .hashBag) (by simp [bagRests]) outside
          simp [inst_openRow, listed, applyBindings, encode, absent]
    | .collection .hashSet elements none, _, _, _, _, lowered, named, witness, settled, opened,
        vSettled, vOpened, θ, holds => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
          (fun name inside => named name (by simpa [names] using inside))
          (fun pair inside => settled pair (by simpa [bagRests] using inside))
          (fun pair inside => opened pair (by simpa [bagRests] using inside))
          (fun r inside => vSettled r (by simp [vectorRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun name inside => holds name (by simpa [names] using inside)) (tail := [])
          (by simp [encodeList]) (fun u inside => by simp at inside)
        refine ⟨θ', agree, ?_, goalsHold⟩
        rw [List.append_nil] at listed
        rw [CollectionMatching.inst_collectionTerm, listed]
        simp [applyBindings, encode, optionRow]
    | .collection .hashSet elements (some rest), next, _, _, _, lowered, named, witness, settled, opened, vSettled,
        vOpened, θ, holds => by
        simp only [requestRow?] at lowered
        split at lowered
        · rename_i inBound
          split at lowered
          · cases lowered
          · rename_i notRest
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
            obtain ⟨⟨list, elementGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
            have restNamed := named rest (by simp [names])
            obtain ⟨items, restFound⟩ := settled (rest, .hashSet) (by simp [bagRests]) inBound
            have ordered := (requestRows_scope elements found).1
            obtain ⟨θ₁, θ₁Is⟩ : ∃ θ₁ : ℕ → Expr, θ₁ = Function.update θ (listUnknown avoid next) (encodeList items) :=
              ⟨_, rfl⟩
            have freshList : ∀ k, next + 1 ≤ k → listUnknown avoid next ≠ listUnknown avoid k := fun k low same => by
              have := listUnknown_injective avoid same
              omega
            obtain ⟨θ₂, agree₂, listed, goalsHold⟩ := requestRows_complete build elements found
              (fun name inside => named name (by simp [names, inside]))
              (fun pair inside => settled pair (by simp [bagRests, inside]))
              (fun pair inside => opened pair (by simp [bagRests, inside]))
              (fun r inside => vSettled r (by simp [vectorRests, inside]))
              (fun r inside => vOpened r (by simp [vectorRests, inside])) (θ := θ₁)
              (fun name inside => holds_congr (by
                rw [θ₁Is]
                exact Function.update_of_ne (listUnknown_ne (named name (by simp [names, inside])) next).symm _ _)
                (holds name (by simp [names, inside]))) (tail := items) (by simp [θ₁Is])
              (fun u inside => by
                simp only [DemandTransformation.unknowns_unknown, List.mem_singleton] at inside
                subst inside
                exact fun k low _ => freshList k low)
            have listRow : θ₂ (listUnknown avoid next) = encodeList items := by
              rw [agree₂ _ fun k low _ => freshList k low, θ₁Is, Function.update_self]
            have restRow : θ₂ (labelCode rest) = encode (.collection .hashSet items none) := by
              rw [agree₂ _ (untouched_name restNamed _ _), θ₁Is,
                Function.update_of_ne (listUnknown_ne restNamed next).symm]
              have held := holds rest (by simp [names])
              simp only [OrderedRows.Holds, ite_eq_right notRest] at held
              rw [held]
              simp [lookupOrFvar, applyBindings, restFound]
            refine ⟨θ₂, fun u untouched => ?_, ?_, fun g inside => ?_⟩
            · rw [agree₂ u fun k low high => untouched k (by omega) high, θ₁Is]
              exact Function.update_of_ne (untouched next le_rfl (lt_of_lt_of_le (Nat.lt_succ_self next) ordered)) _ _
            · rw [CollectionMatching.inst_collectionTerm, listed, MatchesAndInstances.applyBindings_collection_rest
                restFound, CollectionMatching.encode_collection]
            · rcases List.mem_cons.mp inside with rfl | inElements
              · simp only [spliceGoal, goalHolds, DemandTransformation.inst_unknown,
                  RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm, restRow, listRow,
                  CollectionMatching.encode_collection]
                exact CollectionMatching.unwrap_complete build.unwraps (encodeList items)
              · exact goalsHold g inElements
        · rename_i outside
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, listGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
          obtain ⟨θ', agree, listed, goalsHold⟩ := requestRows_complete build elements found
            (fun name inside => named name (by simp [names, inside]))
            (fun pair inside => settled pair (by simp [bagRests, inside]))
            (fun pair inside => opened pair (by simp [bagRests, inside]))
            (fun r inside => vSettled r (by simp [vectorRests, inside]))
            (fun r inside => vOpened r (by simp [vectorRests, inside]))
            (fun name inside => holds name (by simp [names, inside])) (tail := [])
            (by simp [encodeList]) (fun u inside => by simp at inside)
          refine ⟨θ', agree, ?_, goalsHold⟩
          rw [List.append_nil] at listed
          have absent := opened (rest, .hashSet) (by simp [bagRests]) outside
          simp [inst_openRow, listed, applyBindings, encode, absent]
    | .lambda binder body, _, _, _, _, lowered, named, witness, settled, opened, vSettled, vOpened, θ, holds => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨θ', agree, bodyIs, goalsHold⟩ := requestRow_complete build body found
          (fun name inside => named name (by simpa [names] using inside))
          (fun pair inside => settled pair (by simpa [bagRests] using inside))
          (fun pair inside => opened pair (by simpa [bagRests] using inside))
          (fun r inside => vSettled r (by simpa [vectorRests] using inside))
          (fun r inside => vOpened r (by simpa [vectorRests] using inside))
          (fun name inside => holds name (by simpa [names] using inside))
        exact ⟨θ', agree, by simp [applyBindings, encode, inst_toTerm, bodyIs], goalsHold⟩
    | .multiLambda arity binders body, _, _, _, _, lowered, named, witness, settled, opened, vSettled, vOpened, θ,
        holds => by
        simp only [requestRow?, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, rfl, rfl, rfl⟩ := lowered
        obtain ⟨θ', agree, bodyIs, goalsHold⟩ := requestRow_complete build body found
          (fun name inside => named name (by simpa [names] using inside))
          (fun pair inside => settled pair (by simpa [bagRests] using inside))
          (fun pair inside => opened pair (by simpa [bagRests] using inside))
          (fun r inside => vSettled r (by simpa [vectorRests] using inside))
          (fun r inside => vOpened r (by simpa [vectorRests] using inside))
          (fun name inside => holds name (by simpa [names] using inside))
        exact ⟨θ', agree, by simp [applyBindings, encode, inst_toTerm, bodyIs], goalsHold⟩
    | .subst body value, next, _, _, _, lowered, named, witness, settled, opened, vSettled, vOpened, θ, holds => by
        simp only [requestRow?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, middle⟩, bodyFound, ⟨valueRow, valueGoals, last⟩, valueFound, rfl, rfl, rfl⟩ :=
          lowered
        dsimp only at valueFound ⊢
        obtain ⟨bodyOrdered, bodyScope⟩ := requestRow_scope body bodyFound
        obtain ⟨valueOrdered, valueScope⟩ := requestRow_scope value valueFound
        have bodyNamed : ∀ name ∈ names body, name ∈ avoid :=
          fun name inside => named name (by simp [names, inside])
        have valueNamed : ∀ name ∈ names value, name ∈ avoid :=
          fun name inside => named name (by simp [names, inside])
        obtain ⟨θ₁, agree₁, bodyIs, bodyHolds⟩ := requestRow_complete build body bodyFound bodyNamed
          (fun pair inside => settled pair (by simp [bagRests, inside]))
          (fun pair inside => opened pair (by simp [bagRests, inside]))
          (fun r inside => vSettled r (by simp [vectorRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun name inside => holds name (by simp [names, inside]))
        have onValueNames : ∀ name ∈ names value, θ₁ (labelCode name) = θ (labelCode name) :=
          fun name inside => agree₁ _ (untouched_name (valueNamed name inside) _ _)
        obtain ⟨θ₂, agree₂, valueIs, valueHolds⟩ := requestRow_complete build value valueFound valueNamed
          (fun pair inside => settled pair (by simp [bagRests, inside]))
          (fun pair inside => opened pair (by simp [bagRests, inside]))
          (fun r inside => vSettled r (by simp [vectorRests, inside]))
          (fun r inside => vOpened r (by simp [vectorRests, inside]))
          (fun name inside => holds_congr (onValueNames name inside) (holds name (by simp [names, inside])))
        have bodyStays : ∀ u ∈ unknowns bodyRow ++ bodyGoals.flatMap goalUnknowns, θ₂ u = θ₁ u :=
          fun u inside => agree₂ u ((bodyScope u inside).untouched bodyNamed (.inl le_rfl))
        have bodyIs₂ : inst θ₂ bodyRow = encode (applyBindings witness body) := by
          rw [DemandTransformation.inst_agree bodyRow fun u inside => bodyStays u (List.mem_append_left _ inside),
            bodyIs]
        have bodyFresh : ∀ u ∈ unknowns bodyRow ++ bodyGoals.flatMap goalUnknowns, u ≠ listUnknown avoid last :=
          fun u inside => InScope.untouched (c := last) (d := last + 1) (bodyScope u inside) bodyNamed
            (.inl valueOrdered) last le_rfl (by omega)
        have valueFresh : ∀ u ∈ unknowns valueRow ++ valueGoals.flatMap goalUnknowns, u ≠ listUnknown avoid last :=
          fun u inside => InScope.untouched (c := last) (d := last + 1) (valueScope u inside) valueNamed
            (.inl le_rfl) last le_rfl (by omega)
        refine ⟨Function.update θ₂ (listUnknown avoid last) (encode (applyBindings witness (.subst body value))),
          fun u untouched => ?_, ?_, fun g inside => ?_⟩
        · rw [Function.update_of_ne (untouched last (by omega) (by omega))]
          exact (agree₁.trans agree₂ bodyOrdered valueOrdered) u fun k low high => untouched k low (by omega)
        · simp
        · simp only [List.mem_append, List.mem_singleton] at inside
          rcases inside with (inBody | inValue) | rfl
          · exact goals_agree (fun u inU => (Function.update_of_ne (bodyFresh u (List.mem_append_right _ inU)) _ _).trans
              (bodyStays u (List.mem_append_right _ inU))) bodyHolds g inBody
          · exact goals_agree (fun u inU => Function.update_of_ne (valueFresh u (List.mem_append_right _ inU)) _ _)
              valueHolds g inValue
          · simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
              DemandTransformation.inst_unknown, Function.update_self]
            rw [DemandTransformation.inst_agree valueRow fun u inU =>
                Function.update_of_ne (valueFresh u (List.mem_append_left _ inU)) _ _, valueIs,
              DemandTransformation.inst_agree bodyRow fun u inU =>
                Function.update_of_ne (bodyFresh u (List.mem_append_left _ inU)) _ _, bodyIs₂]
            exact (instantiate_iff build.scope 0 _ _).mpr (by simp [applyBindings, instantiateBVar])

  theorem requestRows_complete (build : BuildClauses program) : ∀ (patterns : List Pattern) {next next' : ℕ}
      {close list : Tm} {goals : List Goal},
      requestRows? rests avoid bound next patterns close = some (list, goals, next') →
      (∀ name ∈ namesList patterns, name ∈ avoid) → ∀ {witness : Bindings},
      (∀ pair ∈ bagRestsList patterns, pair.1 ∈ bound →
        ∃ tail, witness.find? (·.1 == pair.1) = some (pair.1, .collection pair.2 tail none)) →
      (∀ pair ∈ bagRestsList patterns, pair.1 ∉ bound → witness.find? (·.1 == pair.1) = none) →
      (∀ rest ∈ vectorRestsList patterns, rest ∉ rests → rest ∈ bound →
        ∃ tail, witness.find? (·.1 == rest) = some (rest, .collection .vec tail none)) →
      (∀ rest ∈ vectorRestsList patterns, rest ∉ rests → rest ∉ bound → witness.find? (·.1 == rest) = none) →
      ∀ {θ : ℕ → Expr}, (∀ name ∈ namesList patterns, Holds rests θ witness name) →
      ∀ {tail : List Pattern}, inst θ close = encodeList tail →
      (∀ u ∈ unknowns close, CollectionMatching.Untouched avoid next next' u) →
      ∃ θ', AgreeOutside avoid next next' θ θ' ∧
        inst θ' list = encodeList (patterns.map (applyBindings witness) ++ tail) ∧
        ∀ g ∈ goals, goalHolds R (Derives R program) θ' g
    | [], _, _, _, _, _, lowered, _, _, _, _, _, _, θ, _, tail, closed, _ => by
        simp only [requestRows?, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨rfl, rfl, rfl⟩ := lowered
        exact ⟨θ, AgreeOutside.refl θ, by simpa using closed, fun _ inside => absurd inside List.not_mem_nil⟩
    | pattern :: patterns, next, _, close, _, _, lowered, named, witness, settled, opened, vSettled, vOpened, θ, holds,
        tail, closed,
        closeUntouched => by
        simp only [requestRows?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨head, headGoals, middle⟩, headFound, ⟨tailRow, tailGoals, last⟩, tailFound, rfl, rfl, rfl⟩ := lowered
        dsimp only at tailFound closeUntouched ⊢
        obtain ⟨headOrdered, headScope⟩ := requestRow_scope pattern headFound
        obtain ⟨tailOrdered, -⟩ := requestRows_scope patterns tailFound
        have headNamed : ∀ name ∈ names pattern, name ∈ avoid :=
          fun name inside => named name (by simp [namesList, inside])
        have tailNamed : ∀ name ∈ namesList patterns, name ∈ avoid :=
          fun name inside => named name (by simp [namesList, inside])
        obtain ⟨θ₁, agree₁, headIs, headHolds⟩ := requestRow_complete build pattern headFound headNamed
          (fun pair inside => settled pair (by simp [bagRestsList, inside]))
          (fun pair inside => opened pair (by simp [bagRestsList, inside]))
          (fun r inside => vSettled r (by simp [vectorRestsList, inside]))
          (fun r inside => vOpened r (by simp [vectorRestsList, inside]))
          fun name inside => holds name (by simp [namesList, inside])
        have onTailNames : ∀ name ∈ namesList patterns, θ₁ (labelCode name) = θ (labelCode name) :=
          fun name inside => agree₁ _ (untouched_name (tailNamed name inside) _ _)
        obtain ⟨θ₂, agree₂, tailIs, tailHolds⟩ := requestRows_complete build patterns tailFound tailNamed
          (fun pair inside => settled pair (by simp [bagRestsList, inside]))
          (fun pair inside => opened pair (by simp [bagRestsList, inside]))
          (fun r inside => vSettled r (by simp [vectorRestsList, inside]))
          (fun r inside => vOpened r (by simp [vectorRestsList, inside]))
          (fun name inside => holds_congr (onTailNames name inside) (holds name (by simp [namesList, inside])))
          (tail := tail)
          (by rw [← closed]; exact DemandTransformation.inst_agree close fun u inside =>
            agree₁ u fun k low high => closeUntouched u inside k low (by omega))
          (fun u inside k low high => closeUntouched u inside k (by omega) high)
        have headStays : ∀ u ∈ unknowns head ++ headGoals.flatMap goalUnknowns, θ₂ u = θ₁ u := fun u inside =>
          agree₂ u ((headScope u inside).untouched headNamed (.inl le_rfl))
        refine ⟨θ₂, agree₁.trans agree₂ headOrdered tailOrdered, ?_, fun g inside => ?_⟩
        · simp only [RootRewritesOnTheStep.inst_appTerm, List.map_cons, List.cons_append, encodeList, tailIs]
          rw [DemandTransformation.inst_agree head fun u inside => headStays u (List.mem_append_left _ inside),
            headIs]
        · rcases List.mem_append.mp inside with inHead | inTail
          · exact goals_agree (fun u inU => headStays u (List.mem_append_right _ inU)) headHolds g inHead
          · exact tailHolds g inTail
end

end RequestRows

/-! ## Controls -/

namespace Controls

/-- **Positive**: a bag whose rest is bound before is spliced: its elements, closed by a fresh list that a goal reads
off the rest. -/
theorem spliced_lowers : requestRow? [] ["p", "m"] ["m"] 0 (.collection .hashBag [.fvar "p"] (some "m")) =
    some (collectionTerm .hashBag (appTerm (.var (labelCode "p")) (.var (listUnknown ["p", "m"] 0))),
      [spliceGoal ["p", "m"] 0 .hashBag "m"], 1) := rfl

/-- **Positive**: a bag whose rest nothing has bound yet keeps the rest as an open tail. -/
theorem opened_lowers : requestRow? [] ["p", "m"] [] 0 (.collection .hashBag [.fvar "p"] (some "m")) =
    some (openRow .hashBag "m" (appTerm (.var (labelCode "p")) (symTerm 0)), [], 0) := rfl

/-- **Positive**: a vector whose rest is bound before, not as a list, is spliced as a bag is. -/
theorem vectorSpliced_lowers : requestRow? [] ["p", "m"] ["m"] 0 (.collection .vec [.fvar "p"] (some "m")) =
    some (collectionTerm .vec (appTerm (.var (labelCode "p")) (.var (listUnknown ["p", "m"] 0))),
      [spliceGoal ["p", "m"] 0 .vec "m"], 1) := rfl

/-- **Positive**: a vector whose rest nothing has bound yet keeps the rest as an open tail. -/
theorem vectorOpened_lowers : requestRow? [] ["p", "m"] [] 0 (.collection .vec [.fvar "p"] (some "m")) =
    some (openRow .vec "m" (appTerm (.var (labelCode "p")) (symTerm 0)), [], 0) := rfl

/-- **Positive**: a binder is asked with its body's request under it. -/
theorem lambda_lowers : requestRow? [] ["x"] ["x"] 0 (.lambda none (.fvar "x")) =
    some (appTerm (symTerm 3) (appTerm (toTerm (optionRow none)) (.var (labelCode "x"))), [], 0) := rfl

/-- **Negative**: a bag whose rest is a vector rest is not asked. -/
theorem vectorRest_refused : requestRow? ["m"] ["m"] ["m"] 0 (.collection .hashBag [] (some "m")) = none := rfl

end Controls

end Mettapedia.GSLT.Compilation.Uniform.Requests

#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.requestRow_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.requestRow_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.requestRow_scope
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.requestRow_moded
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.Controls.spliced_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.Controls.opened_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.Controls.vectorRest_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.Controls.vectorSpliced_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.Controls.vectorOpened_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.Requests.Controls.lambda_lowers
