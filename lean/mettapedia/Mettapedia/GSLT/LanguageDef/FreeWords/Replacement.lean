module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Extensions

/-!
# Equations do not see words that they do not mention

A word, the label of a constructor, that no equation mentions can be replaced by something else throughout a chain of
equations. A `Replacement` says what is put in the place of a term that begins with such a word: something built from
its parts, in the same way whatever happens to its bound variables. `Replacement.act` replaces the outermost words of a
term and leaves what stands inside them as it is.

* **An instance of an equation stays an instance** (`Replacement.instance_act`), if the equation ignores the words
  (`Ignores`): it holds without conditions, neither its sides nor the arguments of its names have one of the words, and
  no side has a substitution. This holds in each way in which an equation is read: by plain substitution, with names
  that move across binders, and with declared bindings. One side may be just a name, and an equation may have rests of
  collections.
* **What is equal stays equal** (`Replacement.equal_act`), if the laws of collections stay laws, and if what is put in
  the place of a word respects what is equal (`Replacement.Respects`).

`FreeWords` draws from this that such words are free.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.FreeWords

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map lift)
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule exchangeBindings exchangeOccurrence)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (avoids avoidsList avoidsList_iff)

/-! ## The rests of collections -/

mutual
  /-- The rests of collections in a side of an equation, each with the kind of its collection. -/
  def rests : Pattern → List (String × CollType)
    | .bvar _ | .fvar _ => []
    | .apply _ parts => restsList parts
    | .lambda _ body | .multiLambda _ _ body => rests body
    | .subst body value => rests body ++ rests value
    | .collection kind elements rest => restsList elements ++ rest.toList.map fun name => (name, kind)

  def restsList : List Pattern → List (String × CollType)
    | [] => []
    | pattern :: patterns => rests pattern ++ restsList patterns
end

theorem mem_restsList {rest : String × CollType} : ∀ {patterns : List Pattern},
    rest ∈ restsList patterns ↔ ∃ pattern ∈ patterns, rest ∈ rests pattern
  | [] => by simp [restsList]
  | pattern :: patterns => by simp [restsList, mem_restsList (patterns := patterns)]

/-- The name of a rest is bound to a collection of its kind, with all its members. -/
def Listed (bindings : Bindings) (rest : String × CollType) : Prop :=
  ∃ elements, bindings.find? (·.1 == rest.1) = some (rest.1, .collection rest.2 elements none)

theorem Listed.single (name : String) (kind : CollType) (elements : List Pattern) :
    Listed [(name, .collection kind elements none)] (name, kind) := ⟨elements, by simp⟩

theorem Listed.left {first second merged : Bindings} (union : mergeBindings first second = some merged)
    {rest : String × CollType} (listed : Listed first rest) : Listed merged rest := by
  obtain ⟨elements, found⟩ := listed
  exact ⟨elements, mergeBindings_subsumed_left union found⟩

theorem Listed.right {first second merged : Bindings} (union : mergeBindings first second = some merged)
    {rest : String × CollType} (listed : Listed second rest) : Listed merged rest := by
  obtain ⟨elements, found⟩ := listed
  exact ⟨elements, mergeBindings_subsumed_right union found⟩

mutual
  /-- What has matched binds each rest to a collection. -/
  theorem rest_listed : ∀ {pattern term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
      ∀ rest ∈ rests pattern, Listed bindings rest
    | _, _, _, .fvar, _, inside => by simp [rests] at inside
    | _, _, _, .bvar, _, inside => by simp [rests] at inside
    | _, _, _, .apply arguments _, rest, inside => restArgs_listed arguments rest (by simpa [rests] using inside)
    | _, _, _, .lambda body, rest, inside => rest_listed body rest (by simpa [rests] using inside)
    | _, _, _, .multiLambda body, rest, inside => rest_listed body rest (by simpa [rests] using inside)
    | _, _, _, .collection _ elements, rest, inside => restBag_listed elements rest (by simpa only [rests] using inside)
    | _, _, _, .vector elements, rest, inside => restArgs_listed elements rest (by simpa [rests] using inside)
    | _, _, _, .vectorRest elements merged, rest, inside => by
        simp only [rests, Option.toList_some, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at inside
        rcases inside with inside | rfl
        · exact (restArgs_listed elements rest inside).left merged
        · exact (Listed.single ..).right merged
    | _, _, _, .subst body value merged, rest, inside => by
        simp only [rests, List.mem_append] at inside
        rcases inside with inside | inside
        · exact (rest_listed body rest inside).left merged
        · exact (rest_listed value rest inside).right merged

  theorem restArgs_listed : ∀ {patterns terms : List Pattern} {bindings : Bindings},
      MatchArgsRel patterns terms bindings → ∀ rest ∈ restsList patterns, Listed bindings rest
    | _, _, _, .nil, _, inside => by simp [restsList] at inside
    | _, _, _, .cons head tail merged, rest, inside => by
        simp only [restsList, List.mem_append] at inside
        rcases inside with inside | inside
        · exact (rest_listed head rest inside).left merged
        · exact (restArgs_listed tail rest inside).right merged

  theorem restBag_listed : ∀ {patterns : List Pattern} {last : Option String} {kind : CollType} {terms : List Pattern}
      {bindings : Bindings}, MatchBagRel patterns last kind terms bindings →
        ∀ rest ∈ restsList patterns ++ last.toList.map (fun name => (name, kind)), Listed bindings rest
    | _, _, _, _, _, .nilNoRest, _, inside => by simp [restsList] at inside
    | _, _, _, _, _, .nilRest, rest, inside => by
        simp only [restsList, List.nil_append, Option.toList_some, List.map_cons, List.map_nil,
          List.mem_singleton] at inside
        subst inside
        exact Listed.single ..
    | _, _, _, _, _, .cons _ _ head tail merged, rest, inside => by
        simp only [restsList, List.append_assoc, List.mem_append] at inside
        rcases inside with inside | inside
        · exact (rest_listed head rest inside).left merged
        · exact (restBag_listed tail rest (List.mem_append.mpr inside)).right merged
end

theorem plain_list {patterns : List Pattern} (plain : allNoExplicitSubst patterns = true) :
    ∀ pattern ∈ patterns, noExplicitSubst pattern = true :=
  fun _ listed => Substitution.allNoExplicitSubst_mem plain listed

/-! ## Equations that ignore some words -/

/-- The arguments of a declared occurrence do not mention the words. -/
def IgnoresUses (new : List String) (spec : RuleBindingSpec) : Prop :=
  ∀ row ∈ spec.occurrences, ∀ argument ∈ row.arguments, avoids new argument = true

theorem IgnoresUses.arguments {new : List String} {rule : RewriteRule} {spec : RuleBindingSpec}
    (uses : IgnoresUses new spec) {name : String} {site : RulePatternSite} {path : List ℕ} {arguments : List Pattern}
    (found : arguments? rule spec name site path = some arguments) :
    ∀ argument ∈ arguments, avoids new argument = true := by
  unfold arguments? at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨dependencies, _, _, _, found⟩ := found
  split at found
  · split at found
    · cases found
      intro _ none
      cases none
    · cases found
  · rename_i row only
    split at found
    · cases found
      have listed : row ∈ spec.occurrences := List.mem_of_mem_filter (only ▸ List.mem_cons_self)
      exact uses row listed
    · cases found
  · cases found

/-- **An equation that ignores the words `new`**: it holds without conditions, the words do not occur in its sides or
in the arguments of its names, and no side has a substitution. Both sides have the same rests of collections. -/
structure Ignores (new : List String) (equation : Equation) : Prop where
  unconditional : equation.premises = []
  left : avoids new equation.left = true
  right : avoids new equation.right = true
  plainLeft : noExplicitSubst equation.left = true
  plainRight : noExplicitSubst equation.right = true
  rests : ∀ rest, rest ∈ rests equation.left ↔ rest ∈ rests equation.right
  uses : ∀ spec, equation.bindings = some spec → IgnoresUses new spec

namespace Ignores

variable {new : List String} {equation : Equation}

theorem orientedLeft (ignores : Ignores new equation) (orientation : Orientation) :
    avoids new (orientedRule equation orientation).left = true ∧
      noExplicitSubst (orientedRule equation orientation).left = true := by
  cases orientation
  · exact ⟨ignores.left, ignores.plainLeft⟩
  · exact ⟨ignores.right, ignores.plainRight⟩

theorem orientedRight (ignores : Ignores new equation) (orientation : Orientation) :
    avoids new (orientedRule equation orientation).right = true ∧
      noExplicitSubst (orientedRule equation orientation).right = true := by
  cases orientation
  · exact ⟨ignores.right, ignores.plainRight⟩
  · exact ⟨ignores.left, ignores.plainLeft⟩

theorem orientedRests (ignores : Ignores new equation) (orientation : Orientation) {rest : String × CollType}
    (inside : rest ∈ FreeWords.rests (orientedRule equation orientation).right) :
    rest ∈ FreeWords.rests (orientedRule equation orientation).left := by
  cases orientation
  · exact (ignores.rests rest).mpr inside
  · exact (ignores.rests rest).mp inside

theorem orientedUses (ignores : Ignores new equation) {orientation : Orientation} {spec : RuleBindingSpec}
    (declared : (orientedRule equation orientation).bindings = some spec) : IgnoresUses new spec := by
  cases orientation with
  | forward => exact ignores.uses spec declared
  | reverse =>
    obtain ⟨original, bound, rfl⟩ := Option.map_eq_some_iff.mp declared
    intro row listed
    obtain ⟨old, before, rfl⟩ := List.mem_map.mp listed
    exact ignores.uses original bound old before

end Ignores

/-- What has no conditions binds no more names. -/
theorem premises_nil {base : BasePremiseEvaluator} {language : LanguageDef.Source} {fuel : ℕ} {initial final : Bindings}
    (evidence : PremisesAt base language fuel initial [] final) : final = initial := by
  cases evidence
  rfl

/-! ## Putting something in the place of words -/

/-- **What is put in the place of a term that begins with one of the words `new`**: something built from the parts of
the term, in the same way whatever happens to its bound variables. -/
structure Replacement where
  new : List String
  put : String → List Pattern → Pattern
  lifts : ∀ (cutoff shift : ℕ) (label : String) (parts : List Pattern),
    put label (parts.map (liftBVars cutoff shift)) = liftBVars cutoff shift (put label parts)
  substitutes : ∀ (assignment : ℕ → Pattern) (label : String) (parts : List Pattern),
    put label (parts.map (substitute assignment)) =
      substitute assignment (put label parts)
  scopes : ∀ {depth : ℕ} {label : String} {parts : List Pattern},
    (∀ part ∈ parts, part.isWellScopedAt depth = true) → (put label parts).isWellScopedAt depth = true

namespace Replacement

variable (R : Replacement)

mutual
  /-- The outermost words of a term are replaced. What stands inside them is left as it is, and so is a substitution
  that is written in the term. -/
  def act : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar name
    | .apply label parts => if label ∈ R.new then R.put label parts else .apply label (actList parts)
    | .lambda binder body => .lambda binder (act body)
    | .multiLambda arity binders body => .multiLambda arity binders (act body)
    | .subst body value => .subst body value
    | .collection kind elements rest => .collection kind (actList elements) rest

  def actList : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => act pattern :: actList patterns
end

@[simp] theorem actList_eq_map : ∀ patterns, R.actList patterns = patterns.map R.act
  | [] => rfl
  | pattern :: patterns => by simp only [actList, List.map_cons, actList_eq_map patterns]

theorem act_word {label : String} (inside : label ∈ R.new) (parts : List Pattern) :
    R.act (.apply label parts) = R.put label parts := by simp [act, inside]

theorem act_other {label : String} (outside : label ∉ R.new) (parts : List Pattern) :
    R.act (.apply label parts) = .apply label (parts.map R.act) := by simp [act, outside]

/-- What does not begin with a word anywhere stays. -/
theorem act_of_avoids (pattern : Pattern) : avoids R.new pattern = true → R.act pattern = pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _; rfl
  | hfvar _ => intro _; rfl
  | happly label parts each =>
    intro quiet
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    rw [R.act_other quiet.1]
    congr 1
    exact (List.map_congr_left fun part listed =>
      each part listed (avoidsList_iff.mp quiet.2 part listed)).trans (List.map_id' parts)
  | hlambda _ _ inner => intro quiet; simp only [act, inner (by simpa [avoids] using quiet)]
  | hmultiLambda _ _ _ inner => intro quiet; simp only [act, inner (by simpa [avoids] using quiet)]
  | hsubst _ _ _ _ => intro _; rfl
  | hcollection _ elements _ each =>
    intro quiet
    simp only [avoids] at quiet
    simp only [act, actList_eq_map]
    congr 1
    exact (List.map_congr_left fun part listed =>
      each part listed (avoidsList_iff.mp quiet part listed)).trans (List.map_id' elements)

theorem act_lift (pattern : Pattern) : ∀ cutoff shift : ℕ,
    R.act (liftBVars cutoff shift pattern) = liftBVars cutoff shift (R.act pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
    intro cutoff shift
    simp only [liftBVars, act]
    split <;> rfl
  | hfvar _ => intro _ _; rfl
  | happly label parts each =>
    intro cutoff shift
    simp only [liftBVars, liftBVarsList_eq_map]
    by_cases inside : label ∈ R.new
    · rw [R.act_word inside, R.act_word inside, R.lifts]
    · rw [R.act_other inside, R.act_other inside]
      simp only [liftBVars, liftBVarsList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun part listed => each part listed cutoff shift
  | hlambda _ _ inner => intro cutoff shift; simp only [liftBVars, act, inner]
  | hmultiLambda _ _ _ inner => intro cutoff shift; simp only [liftBVars, act, inner]
  | hsubst _ _ _ _ => intro _ _; rfl
  | hcollection _ elements _ each =>
    intro cutoff shift
    simp only [liftBVars, act, actList_eq_map, liftBVarsList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun part listed => each part listed cutoff shift

/-- A change of bound variables by terms without words commutes with the replacement. -/
theorem act_substitute (pattern : Pattern) : ∀ assignment : ℕ → Pattern,
    (∀ index, R.act (assignment index) = assignment index) →
      R.act (substitute assignment pattern) =
        substitute assignment (R.act pattern) := by
  have lifts : ∀ (arity : ℕ) (assignment : ℕ → Pattern),
      (∀ index, R.act (assignment index) = assignment index) →
        ∀ index, R.act (lift arity assignment index) =
          lift arity assignment index := by
    intro arity assignment quiet index
    simp only [lift]
    split
    · rfl
    · rw [R.act_lift, quiet]
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro assignment quiet; exact quiet index
  | hfvar _ => intro _ _; rfl
  | happly label parts each =>
    intro assignment quiet
    simp only [substitute, substituteList_eq_map]
    by_cases inside : label ∈ R.new
    · rw [R.act_word inside, R.act_word inside, R.substitutes]
    · rw [R.act_other inside, R.act_other inside]
      simp only [substitute, substituteList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun part listed => each part listed assignment quiet
  | hlambda _ _ inner =>
    intro assignment quiet
    simp only [substitute, act, inner _ (lifts 1 assignment quiet)]
  | hmultiLambda arity _ _ inner =>
    intro assignment quiet
    simp only [substitute, act, inner _ (lifts arity assignment quiet)]
  | hsubst _ _ _ _ => intro _ _; rfl
  | hcollection _ elements _ each =>
    intro assignment quiet
    simp only [substitute, act, actList_eq_map, substituteList_eq_map,
      List.map_map]
    congr 1
    exact List.map_congr_left fun part listed => each part listed assignment quiet

theorem act_scoped (pattern : Pattern) : ∀ {depth : ℕ}, pattern.isWellScopedAt depth = true →
    (R.act pattern).isWellScopedAt depth = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ inside; exact inside
  | hfvar _ => intro _ inside; exact inside
  | happly label parts each =>
    intro depth inside
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inside
    by_cases word : label ∈ R.new
    · rw [R.act_word word]
      exact R.scopes inside
    · rw [R.act_other word]
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff, List.mem_map]
      rintro _ ⟨part, listed, rfl⟩
      exact each part listed (inside part listed)
  | hlambda _ _ inner => intro depth inside; exact inner inside
  | hmultiLambda _ _ _ inner => intro depth inside; exact inner inside
  | hsubst _ _ _ _ => intro _ inside; exact inside
  | hcollection _ elements _ each =>
    intro depth inside
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff, act, actList_eq_map,
      List.mem_map] at inside ⊢
    rintro _ ⟨part, listed, rfl⟩
    exact each part listed (inside part listed)

/-! ### Matching, and what is matched -/

/-- The replacement in what names are bound to. -/
def actBindings (bindings : Bindings) : Bindings := bindings.map fun entry => (entry.1, R.act entry.2)

@[simp] theorem actBindings_nil : R.actBindings [] = [] := rfl

@[simp] theorem actBindings_cons (entry : String × Pattern) (bindings : Bindings) :
    R.actBindings (entry :: bindings) = (entry.1, R.act entry.2) :: R.actBindings bindings := rfl

theorem find_actBindings (bindings : Bindings) (name : String) :
    (R.actBindings bindings).find? (·.1 == name) =
      (bindings.find? (·.1 == name)).map fun entry => (entry.1, R.act entry.2) := by
  simp [actBindings, List.find?_map, Function.comp_def]

theorem merge_act : ∀ {right left result : Bindings}, mergeBindings left right = some result →
    mergeBindings (R.actBindings left) (R.actBindings right) = some (R.actBindings result)
  | [], left, result, merged => by
      simp only [mergeBindings, List.foldlM_nil] at merged
      obtain rfl : left = result := by simpa using merged
      simp [mergeBindings]
  | (name, value) :: right, left, result, merged => by
      unfold mergeBindings at merged ⊢
      rw [actBindings_cons, List.foldlM_cons]
      rw [List.foldlM_cons] at merged
      have lookup := R.find_actBindings left name
      cases found : left.find? (fun entry => entry.1 == name) with
      | none =>
        rw [found] at lookup
        simp only [Option.map_none] at lookup
        simp only [found] at merged
        simp only [lookup]
        have step := merge_act (left := (name, value) :: left) (by simpa [mergeBindings] using merged)
        simpa [mergeBindings] using step
      | some entry =>
        obtain ⟨other, before⟩ := entry
        rw [found] at lookup
        simp only [Option.map_some] at lookup
        simp only [found] at merged
        by_cases same : before = value
        · subst same
          simp only [beq_self_eq_true, ite_true] at merged
          simp only [lookup, beq_self_eq_true, ite_true]
          have step := merge_act (left := left) (by simpa [mergeBindings] using merged)
          simpa [mergeBindings] using step
        · simp [same] at merged

mutual
  /-- **A side that does not mention the words matches a term with the words replaced as it matched the term.** -/
  theorem match_act : ∀ {pattern term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
      avoids R.new pattern = true → noExplicitSubst pattern = true →
        MatchRel pattern (R.act term) (R.actBindings bindings)
    | _, _, _, .fvar, _, _ => .fvar
    | _, _, _, .bvar, _, _ => .bvar
    | _, _, _, .apply arguments lengths, quiet, plain => by
        simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
        rw [R.act_other quiet.1]
        exact .apply (matchArgs_act arguments quiet.2 (by simpa [noExplicitSubst] using plain)) (by simpa using lengths)
    | _, _, _, .lambda body, quiet, plain =>
        .lambda (match_act body (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain))
    | _, _, _, .multiLambda body, quiet, plain =>
        .multiLambda (match_act body (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain))
    | _, _, _, .collection notVector elements, quiet, plain => by
        simp only [act, actList_eq_map]
        exact .collection notVector
          (matchBag_act elements (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain))
    | _, _, _, .vector elements, quiet, plain => by
        simp only [act, actList_eq_map]
        exact .vector (matchArgs_act elements (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain))
    | _, _, _, @MatchRel.vectorRest patterns first rest result terms other elements merged, quiet, plain => by
        simp only [act, actList_eq_map]
        refine .vectorRest (prefixBindings := R.actBindings first) ?_ ?_
        · have moved := matchArgs_act elements (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
          simpa [List.map_take] using moved
        · have moved := R.merge_act merged
          simpa [act, List.map_drop] using moved
    | _, _, _, .subst _ _ _, _, plain => by simp [noExplicitSubst] at plain

  theorem matchArgs_act : ∀ {patterns terms : List Pattern} {bindings : Bindings},
      MatchArgsRel patterns terms bindings →
      avoidsList R.new patterns = true → allNoExplicitSubst patterns = true →
        MatchArgsRel patterns (terms.map R.act) (R.actBindings bindings)
    | _, _, _, .nil, _, _ => .nil
    | _, _, _, .cons head tail merged, quiet, plain => by
        simp only [avoidsList, Bool.and_eq_true] at quiet
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [List.map_cons]
        exact .cons (match_act head quiet.1 plain.1) (matchArgs_act tail quiet.2 plain.2) (R.merge_act merged)

  theorem matchBag_act : ∀ {patterns : List Pattern} {rest : Option String} {kind : CollType} {terms : List Pattern}
      {bindings : Bindings}, MatchBagRel patterns rest kind terms bindings → avoidsList R.new patterns = true →
        allNoExplicitSubst patterns = true →
          MatchBagRel patterns rest kind (terms.map R.act) (R.actBindings bindings)
    | _, _, _, _, _, .nilNoRest, _, _ => .nilNoRest
    | _, _, _, _, _, .nilRest, _, _ => by
        simp only [actBindings_cons, actBindings_nil, act, actList_eq_map]
        exact .nilRest
    | _, _, _, _, _, .cons index bound head tail merged, quiet, plain => by
        simp only [avoidsList, Bool.and_eq_true] at quiet
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        refine .cons index (by simpa using bound) ?_ ?_ (R.merge_act merged)
        · have moved := match_act head quiet.1 plain.1
          simpa using moved
        · have moved := matchBag_act tail quiet.2 plain.2
          simpa [List.eraseIdx_map] using moved
end

/-- What a side without the words becomes, with the words replaced in the bindings. The side has no substitution, and
its rests are bound to collections. -/
theorem apply_act (bindings : Bindings) (pattern : Pattern) : avoids R.new pattern = true →
    noExplicitSubst pattern = true → (∀ rest ∈ rests pattern, Listed bindings rest) →
      applyBindings (R.actBindings bindings) pattern = R.act (applyBindings bindings pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _ _; simp [applyBindings, act]
  | hfvar name =>
    intro _ _ _
    have lookup := R.find_actBindings bindings name
    cases found : bindings.find? (fun entry => entry.1 == name) with
    | none =>
      rw [found] at lookup
      simp [applyBindings, act, lookup, found]
    | some entry =>
      rw [found] at lookup
      simp [applyBindings, lookup, found]
  | happly label parts each =>
    intro quiet plain listing
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    simp only [noExplicitSubst] at plain
    simp only [applyBindings]
    rw [R.act_other quiet.1]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun part listed =>
      each part listed (avoidsList_iff.mp quiet.2 part listed) (plain_list plain part listed)
        fun rest inside => listing rest (by simpa [rests] using mem_restsList.mpr ⟨part, listed, inside⟩)
  | hlambda _ _ inner =>
    intro quiet plain listing
    simp only [applyBindings, act, inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
      (by simpa [rests] using listing)]
  | hmultiLambda _ _ _ inner =>
    intro quiet plain listing
    simp only [applyBindings, act, inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
      (by simpa [rests] using listing)]
  | hsubst _ _ _ _ => intro _ plain _; simp [noExplicitSubst] at plain
  | hcollection kind elements rest each =>
    intro quiet plain listing
    simp only [avoids] at quiet
    simp only [noExplicitSubst] at plain
    have parts : elements.map (applyBindings (R.actBindings bindings)) =
        (elements.map (applyBindings bindings)).map R.act := by
      rw [List.map_map]
      exact List.map_congr_left fun part listed =>
        each part listed (avoidsList_iff.mp quiet part listed) (plain_list plain part listed)
          fun other inside => listing other (by
            simp only [rests, List.mem_append]
            exact .inl (mem_restsList.mpr ⟨part, listed, inside⟩))
    cases rest with
    | none => simp [applyBindings, act, parts]
    | some name =>
      obtain ⟨items, found⟩ := listing (name, kind) (by simp [rests])
      have lookup := R.find_actBindings bindings name
      rw [found] at lookup
      simp only [Option.map_some, act, actList_eq_map] at lookup
      simp [applyBindings, act, lookup, found, parts]

/-- The same where values are lifted below the binders of the side that is made. -/
theorem applyScoped_act (matched : Pattern) (bindings : Bindings) (pattern : Pattern) : ∀ depth : ℕ,
    avoids R.new pattern = true → noExplicitSubst pattern = true → (∀ rest ∈ rests pattern, Listed bindings rest) →
      applyBindingsScoped matched (R.actBindings bindings) depth pattern =
        R.act (applyBindingsScoped matched bindings depth pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _ _ _; simp [applyBindingsScoped, act]
  | hfvar name =>
    intro depth _ _ _
    have lookup := R.find_actBindings bindings name
    cases found : bindings.find? (fun entry => entry.1 == name) with
    | none =>
      rw [found] at lookup
      simp [applyBindingsScoped, act, lookup, found]
    | some entry =>
      rw [found] at lookup
      cases captured : captureDepth name 0 matched <;>
        simp [applyBindingsScoped, lookup, found, captured, R.act_lift]
  | happly label parts each =>
    intro depth quiet plain listing
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    simp only [noExplicitSubst] at plain
    simp only [applyBindingsScoped_apply]
    rw [R.act_other quiet.1]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun part listed =>
      each part listed depth (avoidsList_iff.mp quiet.2 part listed) (plain_list plain part listed)
        fun rest inside => listing rest (by simpa [rests] using mem_restsList.mpr ⟨part, listed, inside⟩)
  | hlambda _ _ inner =>
    intro depth quiet plain listing
    simp only [applyBindingsScoped, act, inner (depth + 1) (by simpa [avoids] using quiet)
      (by simpa [noExplicitSubst] using plain) (by simpa [rests] using listing)]
  | hmultiLambda arity _ _ inner =>
    intro depth quiet plain listing
    simp only [applyBindingsScoped, act, inner (depth + arity) (by simpa [avoids] using quiet)
      (by simpa [noExplicitSubst] using plain) (by simpa [rests] using listing)]
  | hsubst _ _ _ _ => intro _ _ plain _; simp [noExplicitSubst] at plain
  | hcollection kind elements rest each =>
    intro depth quiet plain listing
    simp only [avoids] at quiet
    simp only [noExplicitSubst] at plain
    have parts : elements.map (applyBindingsScoped matched (R.actBindings bindings) depth) =
        (elements.map (applyBindingsScoped matched bindings depth)).map R.act := by
      rw [List.map_map]
      exact List.map_congr_left fun part listed =>
        each part listed depth (avoidsList_iff.mp quiet part listed) (plain_list plain part listed)
          fun other inside => listing other (by
            simp only [rests, List.mem_append]
            exact .inl (mem_restsList.mpr ⟨part, listed, inside⟩))
    cases rest with
    | none => simp [applyBindingsScoped, act, parts, restSplice]
    | some name =>
      obtain ⟨items, found⟩ := listing (name, kind) (by simp [rests])
      have lookup := R.find_actBindings bindings name
      rw [found] at lookup
      simp only [Option.map_some, act, actList_eq_map] at lookup
      cases captured : captureDepth name 0 matched <;>
        simp [applyBindingsScoped, act, parts, restSplice, lookup, found, captured, R.act_lift, Function.comp_def]

/-! ### Declared bindings -/

/-- The replacement in a captured value. -/
def actValue (value : ContextualValue) : ContextualValue := { value with body := R.act value.body }

/-- The replacement in an assignment. -/
def actAssignment (assignment : Assignment) : Assignment := assignment.map fun entry => (entry.1, R.actValue entry.2)

@[simp] theorem actAssignment_nil : R.actAssignment [] = [] := rfl

theorem instantiateValue_act {value : ContextualValue} {ambient depth : ℕ} {arguments : List Pattern} {result : Pattern}
    (quiet : ∀ argument ∈ arguments, avoids R.new argument = true)
    (made : instantiateValue? value ambient depth arguments = some result) :
    instantiateValue? (R.actValue value) ambient depth arguments = some (R.act result) := by
  obtain ⟨dependencies, scope, body⟩ := value
  have fixed : ∀ index, R.act (occurrenceAssignment dependencies.length depth arguments index) =
      occurrenceAssignment dependencies.length depth arguments index := by
    intro index
    simp only [occurrenceAssignment]
    split
    · by_cases inside : index < arguments.length
      · rw [List.getD_eq_getElem _ _ inside]
        exact R.act_of_avoids _ (quiet _ (List.getElem_mem inside))
      · rw [List.getD_eq_default _ _ (by omega)]
        rfl
    · rfl
  change instantiateValue? ⟨dependencies, scope, R.act body⟩ ambient depth arguments = _
  simp only [instantiateValue?] at made ⊢
  split at made
  · cases made
  rename_i here
  rw [ite_eq_right here]
  split at made
  · cases made
  rename_i lengths
  rw [ite_eq_right lengths]
  split at made
  · cases made
  rename_i whole
  have whole' : ¬ (!(R.act body).isWellScopedAt (dependencies.length + ambient)) = true := by
    simp only [Bool.not_eq_true', Bool.not_eq_false] at whole ⊢
    exact R.act_scoped _ whole
  rw [ite_eq_right whole']
  split at made
  · cases made
  rename_i all
  rw [ite_eq_right all]
  split at made
  · rename_i inside
    simp only [Option.some.injEq] at made
    subst made
    rw [← R.act_substitute _ _ fixed, ite_eq_left (R.act_scoped _ inside)]
  · cases made

theorem recoverValue_act {dependencies : List TypeExpr} {ambient depth : ℕ} {arguments : List Pattern} {target :
    Pattern}
    {value : ContextualValue} (quiet : ∀ argument ∈ arguments, avoids R.new argument = true)
    (recovered : recoverValue? dependencies ambient depth arguments target = some value) :
    recoverValue? dependencies ambient depth arguments (R.act target) = some (R.actValue value) := by
  have forward := R.instantiateValue_act quiet
    (recoverValue?_forward dependencies ambient depth arguments target value recovered)
  have fixed : ∀ (indices : List ℕ) (index : ℕ),
      R.act (recoveryAssignment depth dependencies.length ambient indices index) =
        recoveryAssignment depth dependencies.length ambient indices index := by
    intro indices index
    simp only [recoveryAssignment]
    split
    · split <;> rfl
    · rfl
  unfold recoverValue? at recovered ⊢
  split at recovered
  · cases recovered
  rename_i inside
  have inside' : ¬ (!(R.act target).isWellScopedAt (depth + ambient)) = true := by
    simp only [Bool.not_eq_true', Bool.not_eq_false] at inside ⊢
    exact R.act_scoped _ inside
  rw [ite_eq_right inside']
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at recovered ⊢
  obtain ⟨indices, spine, recovered⟩ := recovered
  refine ⟨indices, spine, ?_⟩
  split at recovered
  · cases recovered
  rename_i lengths
  rw [ite_eq_right lengths]
  split at recovered
  · cases recovered
    have built : R.actValue ⟨dependencies, ambient,
        substitute (recoveryAssignment depth dependencies.length ambient indices) target⟩ =
        ⟨dependencies, ambient, substitute (recoveryAssignment depth dependencies.length ambient indices)
          (R.act target)⟩ := by
      simp only [actValue, R.act_substitute _ _ (fixed indices)]
    rw [← built, forward]
    simp
  · cases recovered

theorem lookup_act (assignment : Assignment) (name : String) :
    lookup (R.actAssignment assignment) name = (lookup assignment name).map R.actValue := by
  simp [lookup, actAssignment, List.find?_map, Function.comp_def, Option.map_map]

theorem assign_act {assignment result : Assignment} {name : String} {value : ContextualValue}
    (assigned : assign assignment name value = some result) :
    assign (R.actAssignment assignment) name (R.actValue value) = some (R.actAssignment result) := by
  unfold assign at assigned ⊢
  rw [lookup_act]
  cases stored : lookup assignment name with
  | none =>
    simp only [stored, Option.some.injEq] at assigned
    subst assigned
    simp [actAssignment]
  | some prior =>
    simp only [stored] at assigned
    by_cases same : prior = value
    · subst same
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at assigned
      subst assigned
      simp
    · simp [same] at assigned

variable {rule : RewriteRule} {spec : RuleBindingSpec} (uses : IgnoresUses R.new spec)

include uses in
theorem capture_act {ambient depth : ℕ} {site : RulePatternSite} {path : List ℕ} {assignment result : Assignment}
    {name : String} {term : Pattern}
    (captured : capture? rule spec ambient depth site path assignment name term = some result) :
    capture? rule spec ambient depth site path (R.actAssignment assignment) name (R.act term) =
      some (R.actAssignment result) := by
  unfold capture? at captured ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at captured
  obtain ⟨dependencies, declared, arguments, supplied, value, recovered, assigned⟩ := captured
  simp only [declared, supplied, Option.bind_eq_bind, Option.bind_some,
    R.recoverValue_act (uses.arguments supplied) recovered]
  exact R.assign_act assigned

theorem scopedArgs_act (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) (patterns : List Pattern)
    (each : ∀ pattern ∈ patterns, ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (term : Pattern)
      (found : Assignment), found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment
        pattern term → R.actAssignment found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth
          (R.actAssignment assignment) pattern (R.act term)) :
    ∀ (index : ℕ) (assignment : Assignment) (terms : List Pattern) (found : Assignment),
      found ∈ matchArgsAtWith literalBodyComparison rule spec ambient site path depth assignment index patterns terms →
        R.actAssignment found ∈ matchArgsAtWith literalBodyComparison rule spec ambient site path depth
          (R.actAssignment assignment) index patterns (terms.map R.act) := by
  induction patterns with
  | nil =>
    intro index assignment terms found matched
    cases terms with
    | nil => simp only [matchArgsAtWith, List.map_nil, List.mem_singleton] at matched ⊢; rw [matched]
    | cons _ _ => simp [matchArgsAtWith] at matched
  | cons pattern patterns later =>
    intro index assignment terms found matched
    cases terms with
    | nil => simp [matchArgsAtWith] at matched
    | cons term terms =>
      simp only [matchArgsAtWith, List.mem_flatMap, List.map_cons] at matched ⊢
      obtain ⟨middle, first, rest⟩ := matched
      exact ⟨R.actAssignment middle, each pattern (by simp) _ _ _ _ _ first,
        later (fun item member => each item (by simp [member])) _ _ _ _ rest⟩

include uses in
theorem scopedBag_act (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) (patterns : List Pattern)
    (each : ∀ pattern ∈ patterns, ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (term : Pattern)
      (found : Assignment), found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment
        pattern term → R.actAssignment found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth
          (R.actAssignment assignment) pattern (R.act term)) :
    ∀ (index : ℕ) (assignment : Assignment) (rest : Option String) (kind : CollType) (terms : List Pattern)
      (found : Assignment),
      found ∈ matchBagAtWith literalBodyComparison rule spec ambient site path depth assignment index patterns rest kind
          terms →
        R.actAssignment found ∈ matchBagAtWith literalBodyComparison rule spec ambient site path depth
          (R.actAssignment assignment) index patterns rest kind (terms.map R.act) := by
  induction patterns with
  | nil =>
    intro index assignment rest kind terms found matched
    cases rest with
    | none =>
      simp only [matchBagAtWith, List.isEmpty_map] at matched ⊢
      split at matched
      · rename_i empty
        simp only [empty, ite_true, List.mem_singleton] at matched ⊢
        rw [matched]
      · cases matched
    | some name =>
      simp only [matchBagAtWith, captureRestWith?_literal, captureRest?, Option.mem_toList] at matched ⊢
      have moved := R.capture_act uses matched
      simpa [act] using moved
  | cons pattern patterns later =>
    intro index assignment rest kind terms found matched
    simp only [matchBagAtWith, List.mem_flatMap] at matched ⊢
    obtain ⟨⟨term, selected⟩, chosen, middle, first, remaining⟩ := matched
    refine ⟨(R.act term, selected), ?_, R.actAssignment middle, each pattern (by simp) _ _ _ _ _ first, ?_⟩
    · rw [List.zipIdx_map]
      exact List.mem_map.mpr ⟨(term, selected), chosen, rfl⟩
    · rw [List.eraseIdx_map]
      exact later (fun item member => each item (by simp [member])) _ _ _ _ _ _ remaining

include uses in
theorem scoped_act (ambient : ℕ) (site : RulePatternSite) (pattern : Pattern) : avoids R.new pattern = true →
    noExplicitSubst pattern = true →
    ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (term : Pattern) (found : Assignment),
      found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment pattern term →
        R.actAssignment found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth
          (R.actAssignment assignment) pattern (R.act term) := by
  induction pattern using Pattern.inductionOn with
  | hbvar expected =>
    intro _ _ path depth assignment term found matched
    cases term with
    | bvar actual =>
      simp only [matchAtWith, act] at matched ⊢
      split at matched
      · rename_i same
        simp only [same, ite_true, List.mem_singleton] at matched ⊢
        rw [matched]
      · cases matched
    | _ => simp [matchAtWith] at matched
  | hfvar name =>
    intro _ _ path depth assignment term found matched
    simp only [matchAtWith, captureWith?_literal, Option.mem_toList] at matched ⊢
    exact R.capture_act uses matched
  | happly label patterns each =>
    intro quiet plain path depth assignment term found matched
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    cases term with
    | apply actual terms =>
      simp only [matchAtWith] at matched
      split at matched
      · rename_i same
        simp only [beq_iff_eq] at same
        subst same
        rw [R.act_other quiet.1]
        simp only [matchAtWith, beq_self_eq_true, ite_true]
        exact R.scopedArgs_act ambient site path depth patterns
          (fun item member => each item member (avoidsList_iff.mp quiet.2 item member)
            (plain_list (by simpa [noExplicitSubst] using plain) item member)) 0 assignment terms found matched
      · cases matched
    | _ => simp [matchAtWith] at matched
  | hlambda _ _ inner =>
    intro quiet plain path depth assignment term found matched
    cases term with
    | lambda _ body =>
      simp only [matchAtWith, act] at matched ⊢
      exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain) _ _ _ _ _ matched
    | _ => simp [matchAtWith] at matched
  | hmultiLambda arity _ _ inner =>
    intro quiet plain path depth assignment term found matched
    cases term with
    | multiLambda actual _ body =>
      simp only [matchAtWith, act] at matched ⊢
      split at matched
      · rename_i same
        simp only [same, ite_true]
        exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain) _ _ _ _ _ matched
      · cases matched
    | _ => simp [matchAtWith] at matched
  | hsubst _ _ _ _ => intro _ plain; simp [noExplicitSubst] at plain
  | hcollection kind patterns rest each =>
    intro quiet plain path depth assignment term found matched
    simp only [avoids] at quiet
    have parts := fun item member => each item member (avoidsList_iff.mp quiet item member)
      (plain_list (by simpa [noExplicitSubst] using plain) item member)
    cases term with
    | collection actualKind terms actualRest =>
      simp only [act, actList_eq_map]
      unfold matchAtWith at matched ⊢
      split at matched
      · rename_i admitted
        simp only [admitted, ite_true]
        split at matched
        · rename_i isVector
          simp only [isVector, ite_true]
          cases rest with
          | none => exact R.scopedArgs_act ambient site path depth patterns parts 0 assignment terms found matched
          | some name =>
            simp only [List.mem_filterMap] at matched ⊢
            obtain ⟨middle, first, captured⟩ := matched
            refine ⟨R.actAssignment middle, ?_, ?_⟩
            · rw [← List.map_take]
              exact R.scopedArgs_act ambient site path depth patterns parts 0 assignment _ middle first
            · simp only [captureRestWith?_literal, captureRest?] at captured ⊢
              rw [← List.map_drop]
              have moved := R.capture_act uses captured
              simpa [act] using moved
        · rename_i notVector
          simp only [notVector]
          exact R.scopedBag_act uses ambient site path depth patterns parts 0 assignment rest kind terms found matched
      · cases matched
    | _ => simp [matchAtWith] at matched

/-! ### Declared instances are made alike -/

theorem makeArgs_act (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) (assignment : Assignment)
    (patterns : List Pattern)
    (each : ∀ pattern ∈ patterns, ∀ (path : List ℕ) (result : Pattern),
      instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth assignment pattern = some result →
        instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth (R.actAssignment assignment)
          pattern = some (R.act result)) :
    ∀ (index : ℕ) (results : List Pattern),
      instantiateArgsWith? Substitution.instantiateBVar rule spec ambient site path depth assignment index patterns =
          some results →
        instantiateArgsWith? Substitution.instantiateBVar rule spec ambient site path depth (R.actAssignment assignment)
          index patterns = some (results.map R.act) := by
  induction patterns with
  | nil =>
    intro index results built
    simp only [instantiateArgsWith?, Option.some.injEq] at built
    subst built
    simp [instantiateArgsWith?]
  | cons pattern patterns later =>
    intro index results built
    simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨head, first, tail, rest, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    simp only [List.map_cons, instantiateArgsWith?, Option.bind_eq_bind, each pattern (by simp) _ _ first,
      Option.bind_some, later (fun item member => each item (by simp [member])) _ _ rest]

include uses in
theorem make_act (ambient : ℕ) (site : RulePatternSite) (pattern : Pattern) : avoids R.new pattern = true →
    noExplicitSubst pattern = true → ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (result : Pattern),
      instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth assignment pattern = some result →
        instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth (R.actAssignment assignment)
          pattern = some (R.act result) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
    intro _ _ path depth assignment result built
    simp only [instantiateWith?, Option.some.injEq] at built
    subst built
    simp [instantiateWith?, act]
  | hfvar name =>
    intro _ _ path depth assignment result built
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨value, stored, arguments, supplied, made⟩ := built
    simp only [instantiateWith?, Option.bind_eq_bind, lookup_act, stored, Option.map_some, Option.bind_some, supplied,
      R.instantiateValue_act (uses.arguments supplied) made]
  | happly label patterns each =>
    intro quiet plain path depth assignment result built
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    simp only [noExplicitSubst] at plain
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨results, row, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    rw [R.act_other quiet.1]
    simp only [instantiateWith?, Option.bind_eq_bind,
      R.makeArgs_act ambient site path depth assignment patterns (fun item member path' =>
        each item member (avoidsList_iff.mp quiet.2 item member) (plain_list plain item member) path' depth assignment)
        0 results row, Option.bind_some]
  | hlambda _ _ inner =>
    intro quiet plain path depth assignment result built
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨body, first, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    simp only [act, instantiateWith?, Option.bind_eq_bind, inner (by simpa [avoids] using quiet)
      (by simpa [noExplicitSubst] using plain) _ _ _ _ first, Option.bind_some]
  | hmultiLambda _ _ _ inner =>
    intro quiet plain path depth assignment result built
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨body, first, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    simp only [act, instantiateWith?, Option.bind_eq_bind, inner (by simpa [avoids] using quiet)
      (by simpa [noExplicitSubst] using plain) _ _ _ _ first, Option.bind_some]
  | hsubst _ _ _ _ => intro _ plain; simp [noExplicitSubst] at plain
  | hcollection kind patterns rest each =>
    intro quiet plain path depth assignment result built
    simp only [avoids] at quiet
    simp only [noExplicitSubst] at plain
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨explicit, row, built⟩ := built
    have moved := R.makeArgs_act ambient site path depth assignment patterns (fun item member path' =>
      each item member (avoidsList_iff.mp quiet item member) (plain_list plain item member) path' depth assignment)
      0 explicit row
    simp only [instantiateWith?, Option.bind_eq_bind, moved, Option.bind_some]
    cases rest with
    | none =>
      simp only [Option.some.injEq] at built
      subst built
      simp [act]
    | some name =>
      simp only [Option.bind_eq_some_iff] at built
      obtain ⟨value, stored, arguments, supplied, residual, made, built⟩ := built
      simp only [lookup_act, stored, Option.map_some, Option.bind_some, supplied,
        R.instantiateValue_act (uses.arguments supplied) made]
      cases residual with
      | collection actualKind elements residualRest =>
        cases residualRest with
        | none =>
          simp only at built
          split_ifs at built with same
          simp only [Option.some.injEq] at built
          subst built
          simp [same, act]
        | some _ => simp at built
      | _ => simp at built

/-! ### Equations -/

section Instances

variable {R} {base : BasePremiseEvaluator} {language : LanguageDef.Source}

/-- **An instance of an equation stays one when the words are replaced.** -/
theorem instance_act (ignores : ∀ equation ∈ language.equations, Ignores R.new equation) {fuel : ℕ} {source target :
    Pattern}
    (law : EquationInstanceAt base language fuel source target) :
    EquationInstanceAt base language fuel (R.act source) (R.act target) := by
  cases law with
  | @forward equation _ _ initial final member raw matched premises built plain =>
    have here := ignores equation member
    rw [here.unconditional] at premises
    obtain rfl := premises_nil premises
    have rel := matchPattern_sound matched
    refine .forward (equation := equation) (initialBindings := R.actBindings final)
      (finalBindings := R.actBindings final) member raw
      (matchRel_complete (R.match_act rel here.left here.plainLeft)) (by rw [here.unconditional]; exact .nil _) ?_ plain
    rw [← built]
    exact R.apply_act final equation.right here.right here.plainRight fun rest inside =>
      rest_listed rel rest ((here.rests rest).mpr inside)
  | @reverse equation _ _ initial final member raw matched premises built plain =>
    have here := ignores equation member
    rw [here.unconditional] at premises
    obtain rfl := premises_nil premises
    have rel := matchPattern_sound matched
    refine .reverse (equation := equation) (initialBindings := R.actBindings final)
      (finalBindings := R.actBindings final) member raw
      (matchRel_complete (R.match_act rel here.right here.plainRight)) (by rw [here.unconditional]; exact .nil _) ?_
      plain
    rw [← built]
    exact R.apply_act final equation.left here.left here.plainLeft fun rest inside =>
      rest_listed rel rest ((here.rests rest).mp inside)
  | @moving equation orientation _ _ initial final member moves read matched premises built =>
    have here := ignores equation member
    have empty := here.unconditional
    rw [empty] at premises
    obtain rfl := premises_nil premises
    have rel := matchPattern_sound matched
    refine .moving (equation := equation) (orientation := orientation) (initialBindings := R.actBindings final)
      (finalBindings := R.actBindings final) member moves read
      (matchRel_complete (R.match_act rel (here.orientedLeft orientation).1 (here.orientedLeft orientation).2))
      (by rw [empty]; exact .nil _) ?_
    rw [← built]
    exact R.applyScoped_act _ final _ 0 (here.orientedRight orientation).1 (here.orientedRight orientation).2
      fun rest inside => rest_listed rel rest (here.orientedRests orientation inside)
  | @declared equation orientation ambient _ _ member reads made =>
    have here := ignores equation member
    have empty := here.unconditional
    obtain ⟨spec, captured, final, bound, admitted, sourceScoped, matched, premises, applied, targetScoped⟩ := made
    rw [empty] at premises
    obtain rfl := premises_nil premises
    rw [extendClosed_closedRoot] at applied
    have uses := here.orientedUses bound
    refine .declared member reads ⟨spec, R.actAssignment captured, closedRoot (R.actAssignment captured),
      bound, admitted, R.act_scoped _ sourceScoped, ?_, by rw [empty]; exact .nil _, ?_, R.act_scoped _ targetScoped⟩
    · exact R.scoped_act uses ambient .left _ (here.orientedLeft orientation).1 (here.orientedLeft orientation).2 [] 0
        []
        source captured matched
    · rw [extendClosed_closedRoot]
      exact R.make_act uses ambient .right _ (here.orientedRight orientation).1 (here.orientedRight orientation).2 [] 0
        captured target applied

/-- What is put in the place of the words respects what is equal. -/
def Respects (R : Replacement) (base : BasePremiseEvaluator) (language : LanguageDef.Source) : Prop :=
  ∀ label ∈ R.new, ∀ {parts others : List Pattern}, List.Forall₂ (EquationEquiv base language) parts others →
    EquationEquiv base language (R.put label parts) (R.put label others)

private theorem beside_same {before after : List Pattern} {first second : Pattern}
    (equal : EquationEquiv base language first second) :
    List.Forall₂ (EquationEquiv base language) (before ++ first :: after) (before ++ second :: after) :=
  List.rel_append (List.forall₂_same.mpr fun _ _ => .refl _) (.cons equal (List.forall₂_same.mpr fun _ _ => .refl _))

/-- **What is equal stays equal when the words are replaced.** -/
theorem equal_act (ignores : ∀ equation ∈ language.equations, Ignores R.new equation)
    (laws : ∀ {source target : Pattern}, DerivedInstance language source target →
      EquationEquiv base language (R.act source) (R.act target))
    (respects : Respects R base language) {source target : Pattern}
    (equal : EquationEquiv base language source target) :
    EquationEquiv base language (R.act source) (R.act target) := by
  have root : ∀ {source target : Pattern}, EquationGenerator base language source target →
      EquationEquiv base language (R.act source) (R.act target) := by
    rintro source target (⟨fuel, law⟩ | law)
    · exact .rel _ _ (.inContext .hole (.inl ⟨fuel, instance_act ignores law⟩))
    · exact laws law
  have inside : ∀ (context : OneHoleContext) {source target : Pattern}, EquationGenerator base language source target →
      EquationEquiv base language (R.act (context.fill source)) (R.act (context.fill target)) := by
    intro context
    induction context with
    | hole => exact root
    | apply label before inner after ih =>
      intro source target law
      simp only [OneHoleContext.fill]
      by_cases word : label ∈ R.new
      · rw [R.act_word word, R.act_word word]
        exact respects label word (beside_same (.rel _ _ (.inContext inner law)))
      · rw [R.act_other word, R.act_other word]
        simp only [List.map_append, List.map_cons]
        exact equationEquiv_fill (.apply label (before.map R.act) .hole (after.map R.act)) (ih law)
    | lambda binder inner ih => exact fun law => equationEquiv_fill (.lambda binder .hole) (ih law)
    | multiLambda arity binders inner ih =>
      exact fun law => equationEquiv_fill (.multiLambda arity binders .hole) (ih law)
    | substBody inner value _ => exact fun law => .rel _ _ (.inContext (.substBody inner value) law)
    | substReplacement body inner _ => exact fun law => .rel _ _ (.inContext (.substReplacement body inner) law)
    | collection kind before inner after rest ih =>
      intro source target law
      simp only [OneHoleContext.fill, act, actList_eq_map, List.map_append, List.map_cons]
      exact equationEquiv_fill (.collection kind (before.map R.act) .hole (after.map R.act) rest) (ih law)
  induction equal with
  | rel _ _ step =>
    cases step with
    | inContext context law => exact inside context law
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ one two => exact .trans _ _ _ one two

end Instances

end Replacement

end Mettapedia.GSLT.LanguageDef.FreeWords
