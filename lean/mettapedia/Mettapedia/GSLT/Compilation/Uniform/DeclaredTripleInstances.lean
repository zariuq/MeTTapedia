module

public import Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples

/-!
# The instances of a triple under a binding declaration

The clause of a triple under a binding declaration (`DeclaredTriples.declaredTriple`) holds the instance of each
occurrence of a metavariable on its produced side under a name of its own, as the renaming of the metavariable's
value; its converse clause (`DeclaredTriples.declaredConverse`) reads each metavariable's value back as a preimage
under the renaming of each of its occurrences. At a match, the rewritten produced side read by the capture convention,
with each occurrence's name bound to its instance (`occurrenceInstances`), is the declared reduct at the match
(`declaredReduct?_occurrenceInstances`): the produced side instantiated at the contextual values of the match, at its
support. A match covers the produced side (`coverRight_of_match`).

So the clauses derive exactly the instances of the triple. An instance of the clause whose goals hold relates a term
the matched side matches to the declared reduct at the match (`declaredTriple_sound`), and at data every such pair is
an instance of the clause whose goals hold (`declaredTriple_complete`). The converse clause relates the same pairs
taken back (`declaredConverse_sound`, `declaredConverse_complete`). The produced side holds no explicit substitution,
so its instantiation lowering asks no instantiation (`buildRow_not_instantiate`) and the converse clause chooses no
value.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel BindingsExtends)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (declaredReduct? support reach_le_support)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureSitesOf CoverRight)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (restNames restNamesList)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines (unknowns)
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (labelCode encode encode_injective)
open OrderedMatching (names namesList isData Settled)
open OrderedRows (Holds Captured exists_witness)
open MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList BagSettled)
open DemandTransformation (Goal Clause goalHolds goalUnknowns Derives)
open CollectionMatching (untouched_name holds_congr goals_agree)
open Instantiation (buildRow buildRows)
open RenamingClauses (Renaming RenamingProgram)
open ScopeClauses (instantiateRelation)
open DeclaredTriples

/-! ## What a pattern holds -/

mutual
  /-- The metavariables of a pattern are its names. -/
  theorem freeFvarNames_eq_names : ∀ pattern : Pattern, pattern.freeFvarNames = names pattern
    | .bvar _ => rfl
    | .fvar _ => rfl
    | .apply _ arguments => by
        simp only [Pattern.freeFvarNames, names, freeFvarNamesList_eq_namesList arguments]
    | .lambda _ body => by simp only [Pattern.freeFvarNames, names, freeFvarNames_eq_names body]
    | .multiLambda _ _ body => by simp only [Pattern.freeFvarNames, names, freeFvarNames_eq_names body]
    | .subst body replacement => by
        simp only [Pattern.freeFvarNames, names, freeFvarNames_eq_names body,
          freeFvarNames_eq_names replacement]
    | .collection _ elements _ => by
        simp only [Pattern.freeFvarNames, names, freeFvarNamesList_eq_namesList elements]

  theorem freeFvarNamesList_eq_namesList : ∀ patterns : List Pattern,
      Pattern.freeFvarNamesList patterns = namesList patterns
    | [] => rfl
    | pattern :: patterns => by
        simp only [Pattern.freeFvarNamesList, namesList, freeFvarNames_eq_names pattern,
          freeFvarNamesList_eq_namesList patterns]
end

mutual
  /-- **A pattern without collection rests has no vector rest and no bag or set rest.** -/
  theorem rests_eq_nil : ∀ {pattern : Pattern}, restNames pattern = [] →
      vectorRests pattern = [] ∧ bagRests pattern = []
    | .bvar _, _ => by simp [vectorRests, bagRests]
    | .fvar _, _ => by simp [vectorRests, bagRests]
    | .apply _ arguments, rests => by
        simp only [restNames] at rests
        simpa only [vectorRests, bagRests] using restsList_eq_nil rests
    | .lambda _ body, rests => by
        simp only [restNames] at rests
        simpa only [vectorRests, bagRests] using rests_eq_nil rests
    | .multiLambda _ _ body, rests => by
        simp only [restNames] at rests
        simpa only [vectorRests, bagRests] using rests_eq_nil rests
    | .subst body replacement, rests => by
        simp only [restNames, List.append_eq_nil_iff] at rests
        obtain ⟨bodyVectors, bodyBags⟩ := rests_eq_nil rests.1
        obtain ⟨replacementVectors, replacementBags⟩ := rests_eq_nil rests.2
        simp only [vectorRests, bagRests, bodyVectors, bodyBags, replacementVectors, replacementBags,
          List.append_nil, and_self]
    | .collection kind elements rest, rests => by
        simp only [restNames, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at rests
        obtain ⟨elementRests, rfl⟩ := rests
        obtain ⟨vectors, bags⟩ := restsList_eq_nil elementRests
        cases kind <;> simp [vectorRests, bagRests, vectors, bags]

  theorem restsList_eq_nil : ∀ {patterns : List Pattern}, restNamesList patterns = [] →
      vectorRestsList patterns = [] ∧ bagRestsList patterns = []
    | [], _ => by simp [vectorRestsList, bagRestsList]
    | _ :: _, rests => by
        simp only [restNamesList, List.append_eq_nil_iff] at rests
        obtain ⟨headVectors, headBags⟩ := rests_eq_nil rests.1
        obtain ⟨tailVectors, tailBags⟩ := restsList_eq_nil rests.2
        simp only [vectorRestsList, bagRestsList, headVectors, headBags, tailVectors, tailBags, List.append_nil,
          and_self]
end

mutual
  /-- The rewritten side holds an explicit substitution where the side does. -/
  theorem rewriteOccurrences_noExplicitSubst (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        noExplicitSubst (rewriteOccurrences avoid bound path depth next pattern).1 = noExplicitSubst pattern
    | _, _, _, .bvar _ => rfl
    | path, depth, next, .fvar name => by
        by_cases inside : name ∈ bound <;> simp [rewriteOccurrences, inside, noExplicitSubst]
    | path, depth, next, .apply _ arguments => by
        simpa only [rewriteOccurrences, noExplicitSubst] using
          rewriteOccurrencesList_noExplicitSubst avoid bound path depth next 0 arguments
    | path, depth, next, .lambda _ body => by
        simpa only [rewriteOccurrences, noExplicitSubst] using
          rewriteOccurrences_noExplicitSubst avoid bound (path ++ [0]) (depth + 1) next body
    | path, depth, next, .multiLambda arity _ body => by
        simpa only [rewriteOccurrences, noExplicitSubst] using
          rewriteOccurrences_noExplicitSubst avoid bound (path ++ [0]) (depth + arity) next body
    | path, depth, next, .subst body replacement => by simp only [rewriteOccurrences, noExplicitSubst]
    | path, depth, next, .collection _ elements _ => by
        simpa only [rewriteOccurrences, noExplicitSubst] using
          rewriteOccurrencesList_noExplicitSubst avoid bound path depth next 0 elements

  theorem rewriteOccurrencesList_noExplicitSubst (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        allNoExplicitSubst (rewriteOccurrencesList avoid bound path depth next index patterns).1 =
          allNoExplicitSubst patterns
    | _, _, _, _, [] => rfl
    | path, depth, next, index, pattern :: patterns => by
        simp only [rewriteOccurrencesList, allNoExplicitSubst,
          rewriteOccurrences_noExplicitSubst avoid bound (path ++ [index]) depth next pattern,
          rewriteOccurrencesList_noExplicitSubst avoid bound path depth _ (index + 1) patterns]
end

/-! ## An instantiation without explicit substitutions -/

/-- Unwrapping a rest and lifting its list ask no instantiation, so neither do they before goals that ask none. -/
theorem unwrap_not_instantiate {rest list : Tm} {lift later : List Goal}
    (lifts : ∀ {x y : Tm}, Goal.ask instantiateRelation x y ∉ lift)
    (asksNone : ∀ {x y : Tm}, Goal.ask instantiateRelation x y ∉ later) {x y : Tm} :
    Goal.ask instantiateRelation x y ∉ Goal.ask CollectionMatching.unwrapRelation rest list :: lift ++ later := by
  intro member
  rcases List.mem_append.mp member with inFirst | inLater
  · rcases List.mem_cons.mp inFirst with same | inLift
    · exact absurd (Goal.ask.inj same).1 (by decide)
    · exact lifts inLift
  · exact asksNone inLater

section Lowering

variable {rests avoid : List String} {sites : Pattern}

mutual
  /-- **An instantiation lowering of a pattern without explicit substitutions asks no instantiation.** -/
  theorem buildRow_not_instantiate : ∀ (p : Pattern) {depth next next' : ℕ} {t : Tm} {goals : List Goal},
      noExplicitSubst p = true → buildRow rests avoid sites depth next p = some (t, goals, next') →
      ∀ {x y : Tm}, Goal.ask instantiateRelation x y ∉ goals
    | .fvar _, _, _, _, _, _, _, lowered, _, _ => by
        simp only [buildRow, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨-, rfl, -⟩ := lowered
        exact Instantiation.lifted_not_instantiate Instantiation.moveOf_ne_instantiate
    | .bvar _, _, _, _, _, _, _, lowered, _, _ => by
        simp only [buildRow, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨-, rfl, -⟩ := lowered
        exact List.not_mem_nil
    | .apply _ arguments, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, argumentGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_not_instantiate arguments (by simpa only [noExplicitSubst] using plain) found
    | .lambda _ body, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRow_not_instantiate body (by simpa only [noExplicitSubst] using plain) found
    | .multiLambda _ _ body, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨bodyRow, bodyGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRow_not_instantiate body (by simpa only [noExplicitSubst] using plain) found
    | .subst _ _, _, _, _, _, _, plain, _, _, _ => by simp [noExplicitSubst] at plain
    | .collection .vec elements none, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_not_instantiate elements (by simpa only [noExplicitSubst] using plain) found
    | .collection .vec elements (some _), _, _, _, _, _, plain, lowered, _, _ => by
        simp only [noExplicitSubst] at plain
        simp only [buildRow] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
          intro member
          rcases List.mem_append.mp member with inLift | inElements
          · exact Instantiation.lifted_not_instantiate Instantiation.moveOf_ne_instantiate inLift
          · exact buildRows_not_instantiate elements plain found inElements
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
          exact unwrap_not_instantiate (Instantiation.lifted_not_instantiate Instantiation.moveOf_ne_instantiate)
            (buildRows_not_instantiate elements plain found)
    | .collection .hashBag elements none, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_not_instantiate elements (by simpa only [noExplicitSubst] using plain) found
    | .collection .hashBag elements (some _), _, _, _, _, _, plain, lowered, _, _ => by
        simp only [noExplicitSubst] at plain
        simp only [buildRow] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
          exact unwrap_not_instantiate (Instantiation.lifted_not_instantiate Instantiation.moveOf_ne_instantiate)
            (buildRows_not_instantiate elements plain found)
        · cases lowered
    | .collection .hashSet elements none, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [buildRow, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
        exact buildRows_not_instantiate elements (by simpa only [noExplicitSubst] using plain) found
    | .collection .hashSet elements (some _), _, _, _, _, _, plain, lowered, _, _ => by
        simp only [noExplicitSubst] at plain
        simp only [buildRow] at lowered
        split at lowered
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at lowered
          obtain ⟨⟨list, elementGoals, last⟩, found, -, rfl, -⟩ := lowered
          exact unwrap_not_instantiate (Instantiation.lifted_not_instantiate Instantiation.moveOf_ne_instantiate)
            (buildRows_not_instantiate elements plain found)
        · cases lowered

  theorem buildRows_not_instantiate : ∀ (patterns : List Pattern) {depth next next' : ℕ} {close t : Tm}
      {goals : List Goal}, allNoExplicitSubst patterns = true →
      buildRows rests avoid sites depth next patterns close = some (t, goals, next') →
      ∀ {x y : Tm}, Goal.ask instantiateRelation x y ∉ goals
    | [], _, _, _, _, _, _, _, lowered, _, _ => by
        simp only [buildRows, Option.some.injEq, Prod.mk.injEq] at lowered
        obtain ⟨-, rfl, -⟩ := lowered
        exact List.not_mem_nil
    | pattern :: patterns, _, _, _, _, _, _, plain, lowered, _, _ => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [buildRows, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at lowered
        obtain ⟨⟨head, headGoals, middle⟩, headFound, ⟨tail, tailGoals, last⟩, tailFound, -, rfl, -⟩ :=
          lowered
        intro member
        rcases List.mem_append.mp member with inHead | inTail
        · exact buildRow_not_instantiate pattern plain.1 headFound inHead
        · exact buildRows_not_instantiate patterns plain.2 tailFound inTail
end

end Lowering

/-! ## Rows without rests -/

/-- Without rests, a name holds the row of its value. -/
theorem holds_nil {θ : ℕ → Expr} {witness : Bindings} {name : String} :
    Holds [] θ witness name ↔ θ (labelCode name) = encode (lookupOrFvar witness name) := by
  simp [Holds]

/-- Without rests, a name captures the row of a term. -/
theorem captured_nil {θ : ℕ → Expr} {name : String} :
    Captured [] θ name ↔ ∃ value, θ (labelCode name) = encode value := by
  simp [Captured]

theorem lookupOrFvar_append_of_none {first second : Bindings} {name : String}
    (absent : first.find? (·.1 == name) = none) :
    lookupOrFvar (first ++ second) name = lookupOrFvar second name := by
  simp only [lookupOrFvar, applyBindings, find?_append_of_none absent]

theorem lookupOrFvar_append_of_some {first second : Bindings} {name key : String} {value : Pattern}
    (found : first.find? (·.1 == name) = some (key, value)) :
    lookupOrFvar (first ++ second) name = value := by
  simp only [lookupOrFvar, applyBindings, find?_append_of_some found]

/-- Bindings before others that bind none of their names keep what those bind. -/
theorem extends_append {first second : Bindings}
    (absent : ∀ x v, (x, v) ∈ second → first.find? (·.1 == x) = none) :
    BindingsExtends second (first ++ second) := fun x v found => by
  rw [find?_append_of_none (absent x v (List.mem_of_find?_eq_some found)), found]

/-! ## The instances of the occurrences -/

/-- **The instances of the occurrences of a produced side at a match**: the name of each occurrence bound to the
renaming of its metavariable's value. -/
def occurrenceInstances (initial : Bindings) (renamed : List (RenamedOccurrence × Renaming)) : Bindings :=
  renamed.map fun entry => (entry.1.fresh, renameAmbientBVarsAt entry.2.apply 0 (lookupOrFvar initial entry.1.name))

/-- Where the occurrences have distinct names, each name is bound to its occurrence's instance. -/
theorem find?_occurrenceInstances (initial : Bindings) :
    ∀ {renamed : List (RenamedOccurrence × Renaming)}, (renamed.map (·.1.fresh)).Nodup →
      ∀ {entry : RenamedOccurrence × Renaming}, entry ∈ renamed →
        (occurrenceInstances initial renamed).find? (·.1 == entry.1.fresh) =
          some (entry.1.fresh, renameAmbientBVarsAt entry.2.apply 0 (lookupOrFvar initial entry.1.name))
  | [], _, _, member => absurd member List.not_mem_nil
  | first :: others, distinct, entry, member => by
      rw [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp member with rfl | later
      · simp [occurrenceInstances]
      · have different : first.1.fresh ≠ entry.1.fresh := fun same =>
          distinct.1 (same ▸ List.mem_map_of_mem later)
        have rest := find?_occurrenceInstances initial distinct.2 later
        simp only [occurrenceInstances, List.map_cons, List.find?_cons] at rest ⊢
        rw [beq_false_of_ne different, rest]

section Renamed

variable {rule : RewriteRule} {spec : RuleBindingSpec} {renamed : List (RenamedOccurrence × Renaming)}

theorem mem_produced_of_renamed (renamedFound : renamedOccurrences? rule spec = some renamed)
    {entry : RenamedOccurrence × Renaming} (member : entry ∈ renamed) :
    entry.1 ∈ (producedOccurrences rule).2.1 := by
  rw [← (renamedOccurrences?_spec renamedFound).1]
  exact List.mem_map_of_mem member

theorem exists_renamed (renamedFound : renamedOccurrences? rule spec = some renamed)
    {occurrence : RenamedOccurrence} (member : occurrence ∈ (producedOccurrences rule).2.1) :
    ∃ entry ∈ renamed, entry.1 = occurrence := by
  rw [← (renamedOccurrences?_spec renamedFound).1] at member
  exact List.mem_map.mp member

theorem nodup_renamed (renamedFound : renamedOccurrences? rule spec = some renamed) :
    (renamed.map (·.1.fresh)).Nodup := by
  have distinct := rewriteOccurrences_nodup (sideNames rule) (names rule.left) [] 0 0 rule.right
  change ((producedOccurrences rule).2.1.map RenamedOccurrence.fresh).Nodup at distinct
  rw [← (renamedOccurrences?_spec renamedFound).1, List.map_map] at distinct
  exact distinct

/-- The instances of the occurrences bind no name of the sides. -/
theorem find?_occurrenceInstances_of_side (renamedFound : renamedOccurrences? rule spec = some renamed)
    (initial : Bindings) {name : String} (side : name ∈ sideNames rule) :
    (occurrenceInstances initial renamed).find? (·.1 == name) = none := by
  rw [List.find?_eq_none]
  intro entry inside same
  obtain ⟨occurrence, member, rfl⟩ := List.mem_map.mp inside
  have named : occurrence.1.fresh = name := by simpa using same
  exact rewriteOccurrences_fresh_not_mem (sideNames rule) (names rule.left) [] 0 0 rule.right
    (mem_produced_of_renamed renamedFound member) (named ▸ side)

/-- The instances of the occurrences keep what a match binds. -/
theorem extends_occurrenceInstances (renamedFound : renamedOccurrences? rule spec = some renamed) {s : Pattern}
    {initial : Bindings} (matched : MatchRel rule.left s initial) :
    BindingsExtends initial (occurrenceInstances initial renamed ++ initial) :=
  extends_append fun x v inside => find?_occurrenceInstances_of_side renamedFound initial
    (List.mem_append_left _ ((MatchesAndInstances.match_functional rule.left matched).2 x v inside))

theorem mem_declaredNames_of_left {name : String} (inside : name ∈ names rule.left) : name ∈ declaredNames rule := by
  simp [declaredNames, sideNames, inside]

theorem mem_declaredNames_of_occurrence {occurrence : RenamedOccurrence}
    (member : occurrence ∈ (producedOccurrences rule).2.1) : occurrence.fresh ∈ declaredNames rule :=
  List.mem_append_right _ (List.mem_map_of_mem member)

theorem mem_declaredNames_of_produced (reads : declaredReads rule spec = true) {name : String}
    (inside : name ∈ names (producedOccurrences rule).1) : name ∈ declaredNames rule := by
  obtain ⟨occurrence, member, rfl⟩ := produced_names reads inside
  exact mem_declaredNames_of_occurrence member

/-- The rewritten side holds no explicit substitution. -/
theorem produced_plain (reads : declaredReads rule spec = true) :
    noExplicitSubst (producedOccurrences rule).1 = true := by
  obtain ⟨-, -, -, -, rightPlain, -⟩ := declaredReads_parts reads
  exact (rewriteOccurrences_noExplicitSubst _ _ _ _ _ _).trans rightPlain

/-- The rewritten side splices no rest. -/
theorem produced_settled (reads : declaredReads rule spec = true) (witness : Bindings) :
    Settled witness (vectorRests (producedOccurrences rule).1) ∧
      BagSettled witness (bagRests (producedOccurrences rule).1) := by
  obtain ⟨-, -, rightRests, -⟩ := declaredReads_parts reads
  obtain ⟨vectors, bags⟩ := rests_eq_nil (pattern := (producedOccurrences rule).1)
    ((rewriteOccurrences_restNames _ _ _ _ _ _).trans rightRests)
  rw [vectors, bags]
  exact ⟨fun _ inside => absurd inside List.not_mem_nil, fun _ inside => absurd inside List.not_mem_nil⟩

/-- **At a match, the declared reduct is the rewritten side read by the capture convention**, each occurrence's name
bound to its instance. -/
theorem declaredReduct?_occurrenceInstances (reads : declaredReads rule spec = true)
    (renamedFound : renamedOccurrences? rule spec = some renamed) {s : Pattern} {initial : Bindings}
    (matched : MatchRel rule.left s initial) :
    declaredReduct? rule spec (captureSitesOf rule.left []) (support (captureSitesOf rule.left []) initial) initial =
      some (applyBindingsScoped (captureSitesOf rule.left []) (occurrenceInstances initial renamed ++ initial) 0
        (producedOccurrences rule).1) := by
  obtain ⟨-, -, rightRests, -, rightPlain, -, -, rightNames, -⟩ := declaredReads_parts reads
  obtain ⟨covered, -, -⟩ := MatchesAndInstances.match_binds rule.left matched
  obtain ⟨-, renamings⟩ := renamedOccurrences?_spec renamedFound
  unfold declaredReduct? Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.reduct?
    Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.instantiateAt?
  refine instantiateWith?_rewrite (rule := rule) (spec := spec) (fun index => ?_) [] 0 0 rule.right rightPlain
    rightRests (fun name inside => ?_) fun occurrence member => ?_
  · refine EquationSorts.captureDepth_eq_none _ 0 _ fun inside => ?_
    rw [freeFvarNames_eq_names] at inside
    simp only [captureSitesOf, List.foldl_nil, names, namesList, List.append_nil] at inside
    exact CollectionMatching.freshName_not_mem (sideNames rule) index (List.mem_append_left _ inside)
  · rw [freeFvarNames_eq_names] at inside
    exact rightNames name inside
  · obtain ⟨entry, entryIn, rfl⟩ := exists_renamed renamedFound member
    obtain ⟨value, found⟩ := covered entry.1.name
      (rewriteOccurrences_occurrences _ _ _ _ _ _ _ (mem_produced_of_renamed renamedFound entryIn)).1
    refine ⟨_, find?_occurrenceInstances initial (nodup_renamed renamedFound) entryIn, ?_⟩
    rw [occurrenceRenaming?_value (renamings entry entryIn) found
      (reach_le_support (sites := captureSitesOf rule.left []) (List.mem_of_find?_eq_some found))]
    simp [lookupOrFvar, applyBindings, found]

mutual
  /-- **The occurrences of a pattern are occurrences of its names**, and an occurrence as a collection's rest one of a
  rest name. -/
  theorem spineOccurrences_names (capture : String → Nat) (site : RulePatternSite) :
      ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
        ∀ entry ∈ spineOccurrences capture site path depth pattern,
          entry.occurrence.name ∈ pattern.freeFvarNames ∧
            ∀ kind, entry.restKind = some kind → entry.occurrence.name ∈ restNames pattern
    | _, _, .bvar _, _, inside => absurd inside List.not_mem_nil
    | _, _, .fvar name, entry, inside => by
        simp only [spineOccurrences, List.mem_singleton] at inside
        subst inside
        exact ⟨List.mem_singleton_self name, fun _ restKind => by cases restKind⟩
    | path, depth, .apply _ arguments, entry, inside =>
        spineOccurrencesList_names capture site path depth 0 arguments entry inside
    | path, depth, .lambda _ body, entry, inside =>
        spineOccurrences_names capture site (path ++ [0]) (depth + 1) body entry inside
    | path, depth, .multiLambda arity _ body, entry, inside =>
        spineOccurrences_names capture site (path ++ [0]) (depth + arity) body entry inside
    | path, depth, .subst body replacement, entry, inside => by
        simp only [spineOccurrences, List.mem_append] at inside
        rcases inside with inBody | inReplacement
        · obtain ⟨named, rests⟩ := spineOccurrences_names capture site (path ++ [0]) (depth + 1) body entry inBody
          exact ⟨List.mem_append_left _ named, fun kind restKind => List.mem_append_left _ (rests kind restKind)⟩
        · obtain ⟨named, rests⟩ := spineOccurrences_names capture site (path ++ [1]) depth replacement entry
            inReplacement
          exact ⟨List.mem_append_right _ named, fun kind restKind => List.mem_append_right _ (rests kind restKind)⟩
    | path, depth, .collection kind elements rest, entry, inside => by
        simp only [spineOccurrences, List.mem_append, List.mem_map] at inside
        rcases inside with inElements | ⟨name, inRest, rfl⟩
        · obtain ⟨named, rests⟩ := spineOccurrencesList_names capture site path depth 0 elements entry inElements
          exact ⟨List.mem_append_left _ named, fun kind restKind => List.mem_append_left _ (rests kind restKind)⟩
        · exact ⟨List.mem_append_right _ inRest, fun _ _ => List.mem_append_right _ inRest⟩

  theorem spineOccurrencesList_names (capture : String → Nat) (site : RulePatternSite) :
      ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
        ∀ entry ∈ spineOccurrencesList capture site path depth start patterns,
          entry.occurrence.name ∈ Pattern.freeFvarNamesList patterns ∧
            ∀ kind, entry.restKind = some kind → entry.occurrence.name ∈ restNamesList patterns
    | _, _, _, [], _, inside => absurd inside List.not_mem_nil
    | path, depth, start, pattern :: patterns, entry, inside => by
        simp only [spineOccurrencesList, List.mem_append] at inside
        rcases inside with here | later
        · obtain ⟨named, rests⟩ := spineOccurrences_names capture site (path ++ [start]) depth pattern entry here
          exact ⟨List.mem_append_left _ named, fun kind restKind => List.mem_append_left _ (rests kind restKind)⟩
        · obtain ⟨named, rests⟩ := spineOccurrencesList_names capture site path depth (start + 1) patterns entry later
          exact ⟨List.mem_append_right _ named, fun kind restKind => List.mem_append_right _ (rests kind restKind)⟩
end

/-- **The rewritten side keeps its captures**: every name it holds is a fresh name, which no binding site of the
matched side captures, so the capture convention reads it as the scope-correct applier does. -/
theorem produced_keeps (reads : declaredReads rule spec = true) :
    Instantiation.keepsCapturesAt (captureSitesOf rule.left []) 0 (producedOccurrences rule).1 = true := by
  unfold Instantiation.keepsCapturesAt
  rw [List.all_eq_true]
  intro entry inside
  have named := (spineOccurrences_names (fun _ => 0) .right [] 0 _ entry inside).1
  rw [freeFvarNames_eq_names] at named
  obtain ⟨occurrence, member, same⟩ := produced_names reads named
  have absent : entry.occurrence.name ∉ (captureSitesOf rule.left []).freeFvarNames := by
    rw [freeFvarNames_eq_names, ← same]
    simp only [captureSitesOf, List.foldl_nil, names, namesList, List.append_nil]
    exact fun inLeft => rewriteOccurrences_fresh_not_mem _ _ _ _ _ _ member (List.mem_append_left _ inLeft)
  rw [EquationSorts.captureDepth_eq_none _ 0 _ absent]
  rfl

/-- **A match covers the produced side of a rule its clauses under a declaration read**: the produced side holds only
names the matched side binds, and no rest. -/
theorem coverRight_of_match (reads : declaredReads rule spec = true) {s : Pattern} {initial : Bindings}
    (matched : MatchRel rule.left s initial) : CoverRight rule initial := by
  obtain ⟨-, -, rightRests, -, -, -, -, rightNames, -⟩ := declaredReads_parts reads
  obtain ⟨covered, -, -⟩ := MatchesAndInstances.match_binds rule.left matched
  intro entry inside
  obtain ⟨named, rests⟩ := spineOccurrences_names _ .right [] 0 rule.right entry inside
  rw [freeFvarNames_eq_names] at named
  obtain ⟨value, found⟩ := covered _ (rightNames _ named)
  refine ⟨value, by simp [Bindings.lookup, found], fun kind restKind => ?_⟩
  have restNamed := rests kind restKind
  rw [rightRests] at restNamed
  exact absurd restNamed List.not_mem_nil

/-- **The names of the rewritten side hold the instances of the occurrences** at an instantiation that gives each
occurrence's name the row of its instance. -/
theorem holds_produced (reads : declaredReads rule spec = true)
    (renamedFound : renamedOccurrences? rule spec = some renamed) {initial : Bindings} {θ : ℕ → Expr}
    (rows : ∀ entry ∈ renamed, θ (labelCode entry.1.fresh) =
      encode (renameAmbientBVarsAt entry.2.apply 0 (lookupOrFvar initial entry.1.name))) :
    ∀ name ∈ names (producedOccurrences rule).1,
      Holds [] θ (occurrenceInstances initial renamed ++ initial) name := by
  intro name inside
  obtain ⟨occurrence, member, rfl⟩ := produced_names reads inside
  obtain ⟨entry, entryIn, rfl⟩ := exists_renamed renamedFound member
  rw [holds_nil,
    lookupOrFvar_append_of_some (find?_occurrenceInstances initial (nodup_renamed renamedFound) entryIn)]
  exact rows entry entryIn

/-- **The rows of an occurrence** at an instantiation that gives each name of a triple under a declaration its row
under the instances of the occurrences at a match: its metavariable's value, and its instance. -/
theorem occurrence_rows (renamedFound : renamedOccurrences? rule spec = some renamed) {initial : Bindings}
    {θ : ℕ → Expr} (rows : ∀ name ∈ declaredNames rule,
      θ (labelCode name) = encode (lookupOrFvar (occurrenceInstances initial renamed ++ initial) name))
    {entry : RenamedOccurrence × Renaming} (member : entry ∈ renamed) :
    θ (labelCode entry.1.name) = encode (lookupOrFvar initial entry.1.name) ∧
      θ (labelCode entry.1.fresh) =
        encode (renameAmbientBVarsAt entry.2.apply 0 (lookupOrFvar initial entry.1.name)) := by
  have occurrence := mem_produced_of_renamed renamedFound member
  have inLeft := (rewriteOccurrences_occurrences _ _ _ _ _ _ _ occurrence).1
  refine ⟨?_, ?_⟩
  · rw [rows _ (mem_declaredNames_of_left inLeft), lookupOrFvar_append_of_none
      (find?_occurrenceInstances_of_side renamedFound initial (List.mem_append_left _ inLeft))]
  · rw [rows _ (mem_declaredNames_of_occurrence occurrence),
      lookupOrFvar_append_of_some (find?_occurrenceInstances initial (nodup_renamed renamedFound) member)]

end Renamed

/-! ## The goals of renamings -/

section Clauses

variable {R : Relations} {program : List Clause}

/-- **A renaming goal holds exactly at the renaming of its metavariable's value.** -/
theorem renamingGoal_holds (renames : RenamingProgram program) {θ : ℕ → Expr}
    {entry : RenamedOccurrence × Renaming} {value : Pattern} (valued : θ (labelCode entry.1.name) = encode value) :
    goalHolds R (Derives R program) θ (renamingGoal entry) ↔
      θ (labelCode entry.1.fresh) = encode (renameAmbientBVarsAt entry.2.apply 0 value) := by
  simp only [renamingGoal, goalHolds, UnificationClauses.triple, RootRewritesOnTheStep.inst_appTerm,
    RootRewritesOnTheStep.inst_symTerm, inst_toTerm, DemandTransformation.inst_unknown, valued]
  exact RenamingClauses.rename_iff renames 0 entry.2 value _

/-- **A preimage goal holds exactly at the values its renaming sends to its occurrence's instance.** -/
theorem preimageGoal_holds (renames : RenamingProgram program) {θ : ℕ → Expr}
    {entry : RenamedOccurrence × Renaming} {image : Pattern} (imaged : θ (labelCode entry.1.fresh) = encode image) :
    goalHolds R (Derives R program) θ (preimageGoal entry) ↔
      ∃ value, θ (labelCode entry.1.name) = encode value ∧ renameAmbientBVarsAt entry.2.apply 0 value = image := by
  simp only [preimageGoal, goalHolds, UnificationClauses.triple, RootRewritesOnTheStep.inst_appTerm,
    RootRewritesOnTheStep.inst_symTerm, inst_toTerm, DemandTransformation.inst_unknown, imaged]
  exact RenamingClauses.preimage_iff renames 0 entry.2 image _

/-! ## The clauses derive exactly the instances -/

/-- **An instance of the clause of a triple under a binding declaration whose goals hold is an instance of the
triple**: its input is a term the matched side matches, and its output the produced side instantiated under the
declaration at the match. -/
theorem declaredTriple_sound (collections : CollectionMatching.CollectionProgram program)
    (build : Instantiation.BuildClauses program) (renames : RenamingClauses.RenamingProgram program)
    {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec} (reads : declaredReads rule spec = true)
    {c : Clause} (lowered : declaredTriple relation rule spec = some c) {θ : ℕ → Expr} {s : Pattern}
    (input : inst θ c.input = encode s) (goals : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g) :
    ∃ t, inst θ c.output = encode t ∧ ∃ initial, MatchRel rule.left s initial ∧
      declaredReduct? rule spec (captureSitesOf rule.left []) (support (captureSitesOf rule.left []) initial) initial =
        some t := by
  simp only [declaredTriple, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨renamed, renamedFound, ⟨inputRow, matchGoals, next⟩, inputLowered, ⟨outputRow, buildGoals, last⟩,
    outputLowered, rfl⟩ := lowered
  dsimp only at input goals outputLowered ⊢
  obtain ⟨captured, matching⟩ := CollectionMatching.matchRow_sound collections.sound rule.left inputLowered input
    fun g inside => goals g (List.mem_append_left _ inside)
  obtain ⟨witness, holds⟩ := exists_witness (names rule.left) captured
  obtain ⟨initial, matched, valued, covered⟩ := matching witness holds
  have rows : ∀ entry ∈ renamed, θ (labelCode entry.1.fresh) =
      encode (renameAmbientBVarsAt entry.2.apply 0 (lookupOrFvar initial entry.1.name)) := by
    intro entry member
    have inLeft := (rewriteOccurrences_occurrences _ _ _ _ _ _ _ (mem_produced_of_renamed renamedFound member)).1
    refine (renamingGoal_holds renames ?_).mp
      (goals _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem member))))
    rw [OrderedMatching.lookup_of_valued valued covered inLeft]
    exact holds_nil.mp (holds _ inLeft)
  exact ⟨_, Instantiation.buildRow_sound_of_keeps build (produced_keeps reads) outputLowered
    (holds_produced reads renamedFound rows)
    fun g inside => goals g (List.mem_append_right _ (List.mem_append_right _ inside)),
    initial, matched, declaredReduct?_occurrenceInstances reads renamedFound matched⟩

/-- **At data, an instance of a triple under a binding declaration is an instance of its clause whose goals
hold.** -/
theorem declaredTriple_complete (collections : CollectionMatching.CollectionProgram program)
    (build : Instantiation.BuildClauses program) (renames : RenamingClauses.RenamingProgram program)
    {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec} (reads : declaredReads rule spec = true)
    {c : Clause} (lowered : declaredTriple relation rule spec = some c) {s : Pattern} (data : isData s = true)
    {initial : Bindings} (matched : MatchRel rule.left s initial) {t : Pattern}
    (reduct : declaredReduct? rule spec (captureSitesOf rule.left [])
      (support (captureSitesOf rule.left []) initial) initial = some t) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode s ∧ inst θ c.output = encode t ∧
      ∀ g ∈ c.body, goalHolds R (Derives R program) θ g := by
  simp only [declaredTriple, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨renamed, renamedFound, ⟨inputRow, matchGoals, next⟩, inputLowered, ⟨outputRow, buildGoals, last⟩,
    outputLowered, rfl⟩ := lowered
  dsimp only at outputLowered ⊢
  rw [declaredReduct?_occurrenceInstances reads renamedFound matched, Option.some.injEq] at reduct
  subst reduct
  have leftNamed : ∀ name ∈ names rule.left, name ∈ declaredNames rule :=
    fun _ inside => mem_declaredNames_of_left inside
  have producedNamed : ∀ name ∈ names (producedOccurrences rule).1, name ∈ declaredNames rule :=
    fun _ inside => mem_declaredNames_of_produced reads inside
  have agree := DemandRules.holds_valuesOf (rests := []) (witness := occurrenceInstances initial renamed ++ initial)
    fun _ inside => absurd inside List.not_mem_nil
  obtain ⟨θ₁, agree₁, inputIs, matchHold⟩ := CollectionMatching.matchRow_complete (R := R) collections.included
    rule.left inputLowered leftNamed matched data (extends_occurrenceInstances renamedFound matched)
    fun name _ => agree name
  obtain ⟨θ₂, agree₂, outputIs, buildHold⟩ := Instantiation.buildRow_complete_of_keeps (R := R) build
    (produced_keeps reads) outputLowered producedNamed (produced_settled reads _).1 (produced_settled reads _).2
    fun name inside => holds_congr (agree₁ _ (untouched_name (producedNamed name inside) _ _)) (agree name)
  obtain ⟨-, matchScope⟩ := CollectionMatching.matchRow_scope rule.left inputLowered
  have matchStays : ∀ u ∈ unknowns inputRow ++ matchGoals.flatMap goalUnknowns, θ₂ u = θ₁ u := fun u inside =>
    agree₂ u ((matchScope u inside).untouched leftNamed (.inl le_rfl))
  have nameRow : ∀ name ∈ declaredNames rule,
      θ₂ (labelCode name) = encode (lookupOrFvar (occurrenceInstances initial renamed ++ initial) name) :=
    fun name inside => (agree₂ _ (untouched_name inside _ _)).trans
      ((agree₁ _ (untouched_name inside _ _)).trans (holds_nil.mp (agree name)))
  refine ⟨θ₂, ?_, outputIs, fun g inside => ?_⟩
  · rw [← inputIs]
    exact DemandTransformation.inst_agree inputRow fun u inU => matchStays u (List.mem_append_left _ inU)
  · rcases List.mem_append.mp inside with inMatch | inRest
    · exact goals_agree (fun u inU => matchStays u (List.mem_append_right _ inU)) matchHold g inMatch
    · rcases List.mem_append.mp inRest with inRenaming | inBuild
      · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inRenaming
        obtain ⟨nameIs, freshIs⟩ := occurrence_rows renamedFound nameRow member
        exact (renamingGoal_holds renames nameIs).mpr freshIs
      · exact buildHold g inBuild

/-- **An instance of the converse clause of a triple under a binding declaration whose goals hold is an instance of
the triple taken back**: its output is a term the matched side matches, at which the produced side instantiated under
the declaration is its input. -/
theorem declaredConverse_sound (collections : CollectionMatching.CollectionProgram program)
    (build : Instantiation.BuildClauses program) (converses : Instantiation.ConverseClauses program)
    (renames : RenamingClauses.RenamingProgram program)
    {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec} (reads : declaredReads rule spec = true)
    {c : Clause} (lowered : declaredConverse relation rule spec = some c) {θ : ℕ → Expr} {t : Pattern}
    (input : inst θ c.input = encode t) (goals : ∀ g ∈ c.body, goalHolds R (Derives R program) θ g) :
    ∃ s, inst θ c.output = encode s ∧ ∃ initial, MatchRel rule.left s initial ∧
      declaredReduct? rule spec (captureSitesOf rule.left []) (support (captureSitesOf rule.left []) initial) initial =
        some t := by
  obtain ⟨-, -, rightRests, -, -, -, leftNames, -⟩ := declaredReads_parts reads
  simp only [declaredConverse, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨renamed, renamedFound, ⟨inputRow, buildGoals, next⟩, inputLowered, inverse, inverseFound,
    ⟨outputRow, leftGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at input goals ⊢
  have buildHold := Instantiation.buildConverses_sound build converses inverseFound
    fun g inside => goals g (List.mem_append_left _ inside)
  have captured := Instantiation.buildRow_captures build _ inputLowered inverseFound input buildHold
    fun _ _ _ member => absurd member (buildRow_not_instantiate _ (produced_plain reads) inputLowered)
  have preimages : ∀ entry ∈ renamed, ∃ value, θ (labelCode entry.1.name) = encode value ∧
      θ (labelCode entry.1.fresh) = encode (renameAmbientBVarsAt entry.2.apply 0 value) := by
    intro entry member
    obtain ⟨image, imageIs⟩ := captured_nil.mp
      (captured _ (rewriteOccurrences_fresh_mem _ _ _ _ _ _ _ (mem_produced_of_renamed renamedFound member)))
    obtain ⟨value, valueIs, renamedIs⟩ := (preimageGoal_holds renames imageIs).mp
      (goals _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem member))))
    exact ⟨value, valueIs, by rw [imageIs, renamedIs]⟩
  have leftCaptured : ∀ name ∈ names rule.left, Captured [] θ name := by
    intro name inside
    obtain ⟨occurrence, member, rfl⟩ := rewriteOccurrences_covers (sideNames rule) (names rule.left) [] 0 0
      rule.right rightRests name (leftNames name inside) inside
    obtain ⟨entry, entryIn, rfl⟩ := exists_renamed renamedFound member
    obtain ⟨value, valueIs, -⟩ := preimages entry entryIn
    exact captured_nil.mpr ⟨value, valueIs⟩
  have leftHold := (CollectionMatching.invertGoals_hold collections
    (CollectionMatching.matchRow_matching rule.left outputLowered)).mp
      fun g inside => goals g (List.mem_append_right _ (List.mem_append_right _ inside))
  obtain ⟨s, outputIs⟩ := CollectionMatching.matchRow_decodes collections.sound rule.left outputLowered leftHold
    leftCaptured
  obtain ⟨-, matching⟩ := CollectionMatching.matchRow_sound collections.sound rule.left outputLowered outputIs
    leftHold
  obtain ⟨witness, holds⟩ := exists_witness (names rule.left) leftCaptured
  obtain ⟨initial, matched, valued, covered⟩ := matching witness holds
  have rows : ∀ entry ∈ renamed, θ (labelCode entry.1.fresh) =
      encode (renameAmbientBVarsAt entry.2.apply 0 (lookupOrFvar initial entry.1.name)) := by
    intro entry member
    have inLeft := (rewriteOccurrences_occurrences _ _ _ _ _ _ _ (mem_produced_of_renamed renamedFound member)).1
    obtain ⟨value, valueIs, freshIs⟩ := preimages entry member
    rw [OrderedMatching.lookup_of_valued valued covered inLeft,
      encode_injective ((holds_nil.mp (holds _ inLeft)).symm.trans valueIs)]
    exact freshIs
  have sourceIs := Instantiation.buildRow_sound_of_keeps build (produced_keeps reads) inputLowered
    (holds_produced reads renamedFound rows) buildHold
  refine ⟨s, outputIs, initial, matched, ?_⟩
  rw [declaredReduct?_occurrenceInstances reads renamedFound matched, encode_injective (input.symm.trans sourceIs)]

/-- **At data, an instance of a triple under a binding declaration taken back is an instance of its converse clause
whose goals hold.** -/
theorem declaredConverse_complete (collections : CollectionMatching.CollectionProgram program)
    (build : Instantiation.BuildClauses program) (converses : Instantiation.ConverseClauses program)
    (renames : RenamingClauses.RenamingProgram program)
    {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec} (reads : declaredReads rule spec = true)
    {c : Clause} (lowered : declaredConverse relation rule spec = some c) {s : Pattern} (data : isData s = true)
    {initial : Bindings} (matched : MatchRel rule.left s initial) {t : Pattern}
    (reduct : declaredReduct? rule spec (captureSitesOf rule.left [])
      (support (captureSitesOf rule.left []) initial) initial = some t) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode t ∧ inst θ c.output = encode s ∧
      ∀ g ∈ c.body, goalHolds R (Derives R program) θ g := by
  simp only [declaredConverse, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨renamed, renamedFound, ⟨inputRow, buildGoals, next⟩, inputLowered, inverse, inverseFound,
    ⟨outputRow, leftGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at outputLowered ⊢
  rw [declaredReduct?_occurrenceInstances reads renamedFound matched, Option.some.injEq] at reduct
  subst reduct
  have leftNamed : ∀ name ∈ names rule.left, name ∈ declaredNames rule :=
    fun _ inside => mem_declaredNames_of_left inside
  have producedNamed : ∀ name ∈ names (producedOccurrences rule).1, name ∈ declaredNames rule :=
    fun _ inside => mem_declaredNames_of_produced reads inside
  have agree := DemandRules.holds_valuesOf (rests := []) (witness := occurrenceInstances initial renamed ++ initial)
    fun _ inside => absurd inside List.not_mem_nil
  obtain ⟨θ₁, agree₁, inputIs, buildHold⟩ := Instantiation.buildRow_complete_of_keeps (R := R) build
    (produced_keeps reads) inputLowered producedNamed (produced_settled reads _).1 (produced_settled reads _).2
    fun name _ => agree name
  have inverseHold := Instantiation.buildConverses_complete build converses
    (Instantiation.buildRow_goals _ inputLowered) inverseFound buildHold fun _ member => by
      obtain ⟨depthRow, body, out, instantiated⟩ := Instantiation.datum_of_converses inverseFound member
      exact absurd instantiated (buildRow_not_instantiate _ (produced_plain reads) inputLowered)
  obtain ⟨θ₂, agree₂, outputIs, leftHold⟩ := CollectionMatching.matchRow_complete (R := R) collections.included
    rule.left outputLowered leftNamed matched data (extends_occurrenceInstances renamedFound matched)
    fun name inside => holds_congr (agree₁ _ (untouched_name (leftNamed name inside) _ _)) (agree name)
  obtain ⟨-, buildScope⟩ := Instantiation.buildRow_scope _ inputLowered
  have inputStays : ∀ u ∈ unknowns inputRow ++ buildGoals.flatMap goalUnknowns, θ₂ u = θ₁ u := fun u inside =>
    agree₂ u ((buildScope u inside).untouched producedNamed (.inl le_rfl))
  have nameRow : ∀ name ∈ declaredNames rule,
      θ₂ (labelCode name) = encode (lookupOrFvar (occurrenceInstances initial renamed ++ initial) name) :=
    fun name inside => (agree₂ _ (untouched_name inside _ _)).trans
      ((agree₁ _ (untouched_name inside _ _)).trans (holds_nil.mp (agree name)))
  refine ⟨θ₂, ?_, outputIs, fun g inside => ?_⟩
  · rw [← inputIs]
    exact DemandTransformation.inst_agree inputRow fun u inU => inputStays u (List.mem_append_left _ inU)
  · rcases List.mem_append.mp inside with inInverse | inRest
    · exact goals_agree (fun u inU => inputStays u (List.mem_append_right _
        (Instantiation.buildConverses_unknowns inverseFound u inU))) inverseHold g inInverse
    · rcases List.mem_append.mp inRest with inPreimage | inLeftGoals
      · obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inPreimage
        obtain ⟨nameIs, freshIs⟩ := occurrence_rows renamedFound nameRow member
        exact (preimageGoal_holds renames freshIs).mpr ⟨_, nameIs, rfl⟩
      · exact (CollectionMatching.invertGoals_hold collections
          (CollectionMatching.matchRow_matching rule.left outputLowered)).mpr leftHold g inLeftGoals

end Clauses

end Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances
