import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceControls

/-!
# The compiled step on object terms of authored modules, typed by inference

Each presentation here is read from its authored `.module` source, whose rules declare few or none of the sorts of
their variables; elaboration infers them (`SchemaSortInference.inferRuleTypeContext`). With the inferred contexts every
rule types its redexes (`SortedRewriting.TypesRedexes`) by the checker's verdicts alone, so
`TypedCorrespondence.derives_step_iff_typed` reaches the presentation: from every object term in a context with no
variable of a collection type, the compiled relation of steps derives exactly the reference steps, to object terms of
the source's sort.

* **A Petri net over a bag of places.** `CollectionPetri` writes `ConsumeAB : {A, B, ...rest} ~> {C, D, ...rest}` and
  `RecycleC`, declaring nothing; `rest` is inferred at `HashBag(Place)` (`petri_inferred`), and each rule is typed at
  the bag type and at the marking its bare constructor builds (`petri_typesRedexes`, `petri_compiled`). The compiled
  program derives the step from `{A, B}` to `{C, D}` (`petri_fires`).
* **The λ-calculus with congruences.** `FullLambda` writes `Beta : App(Lam(^.body), argument) ~> [argument/#0]body`,
  declaring only `argument`, and three congruences declaring nothing, one of them under the binder of `Lam`; every
  variable is inferred at `Term`, the body of `Beta` under the bound term (`fullLambda_inferred`), and every rule types
  its redexes, the premise under `Lam` typed under its binder (`fullLambda_typesRedexes`, `fullLambda_compiled`).
* **ρ-calculus communication.** Rho's `Comm` receives under a binder and substitutes the quoted message into the
  continuation, inside a bag of processes: `{PInput(n, ^.p), POutput(n, q), ...rest} ~> {["NQuote"(q)/#0]p, ...rest}`.
  It declares `n`, `p` and `q`; `rest` is inferred at `HashBag(Proc)` (`comm_inferred`), and the rule types its
  redexes (`comm_typesRedexes`, `comm_compiled`).

**Negative: a congruence through a bag.** Rho's `ParCong : if S ~> T then {S, ...rest} ~> {T, ...rest}` is typed too,
at `Proc` and at bags of processes with `S, T : Proc`; but its left side, a bag whose element is a variable, also
matches bags of names, which are object terms, and no typing of it exists there over its context
(`parCong_matches_names`). So the whole ρ-calculus does not type its redexes at every sort, and the theorem read at
every sort reaches `Comm` but not `ParCong`. A step relation lives at a sort, and at the processes the whole calculus
types its redexes: `TypedCorrespondenceProcessCalculi` reads ρ, π and CCS there.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../metta/gslt/module/CollectionPetri.module"
#module_file "../../../../artifacts/oslf-languages/FullLambda.module"
#module_file "../../../../artifacts/oslf-languages/Rho.module"

namespace Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step ReferenceProfile contextualStep_iff_step)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (scopeOf)
open Mettapedia.GSLT.LanguageDef.SchemaSortInference (ruleCandidates pairOccurrences)
open Mettapedia.GSLT.LanguageDef.SortedRewritingModuleControls (restrictTo)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Derives)
open DemandRules (premiseRelations stepRelation)
open EquationRules (clausesOf clausesOf_spec)
open TypedCorrespondence (derives_step_iff_typed)
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

private instance : DecidableEq LanguageDef := fun first second => by
  cases first
  cases second
  exact decidable_of_iff' _ (Iff.of_eq (LanguageDef.mk.injEq _ _ _ _ _ _ _ _ _ _))

/-- The scope a rule's sides give it at a sort: the binders of the first occurrence of each variable. -/
def ruleScope (language : LanguageDef) (rule : RewriteRule) (type : TypeExpr) : BinderScope :=
  scopeOf (pairOccurrences language rule.left rule.right type)

/-- **A premise-free rule that the checker types is match-sorted** at the scope its sides give: its instance variables
declared once and on its left side, and its right rests matched by its left side. -/
theorem matchSorted_of_check {signatures : List LogicRelationDecl} {language : LanguageDef}
    {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {rule : RewriteRule} {type : TypeExpr}
    (checked : checkRuleTyping language rule (ruleScope language rule type) type = true)
    (premiseFree : rule.premises = []) (distinct : ((instanceContext rule).map Prod.fst).Nodup)
    (declaredOnLeft : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.schemaVariables)
    (rests : ∀ key ∈ restNames rule.right, key ∈ restNames rule.left) :
    MatchSorted signatures language free contexts rule (ruleScope language rule type) type :=
  MatchSorted.of_premiseFree (ruleTyping_of_check checked) premiseFree distinct
    (fun entry member => (Pattern.schemaVariables_eq_freeFvarNames rule.left) ▸ declaredOnLeft entry member)
    fun key member => .inl (rests key member)

/-! ## A Petri net over a bag of places -/

def petri : LanguageDef := module_language_view% CollectionPetri.language.toOption

theorem petri_loaded : CollectionPetri.language.toOption = some petri := by decide +kernel

theorem petri_valid : petri.validate = [] := by decide_cbv

theorem petri_choice : CollectionChoiceDeterministic petri :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem petri_aligned : ReferenceProfile petri := by
  unfold ReferenceProfile
  decide +kernel

def placeSort : TypeExpr := .base "Place"
def markingSort : TypeExpr := .base "Marking"

/-- **The inferred sorts**: each rule's rest, declared nowhere, is a bag of places. -/
theorem petri_inferred :
    petri.rewrites.map (·.typeContext) =
      [[("rest", .collection .hashBag placeSort)], [("rest", .collection .hashBag placeSort)]] := by
  decide +kernel

/-- The only bare constructor of bags of places is the marking's. -/
theorem petri_bare : ∀ constructor ∈ petri.terms,
    bareCollectionElementType? constructor .hashBag (.base constructor.category) = some placeSort →
      constructor.category = "Marking" := by
  decide +kernel

/-- **Both rules are match-sorted** at the bag of places and at the marking, from the checker's verdicts. -/
theorem petri_matchSorted : ∀ rule ∈ petri.rewrites, ∀ type ∈ [TypeExpr.collection .hashBag placeSort, markingSort],
    MatchSorted [] petri FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule
      (ruleScope petri rule type) type := by
  have facts : ∀ rule ∈ petri.rewrites, ∀ type ∈ [TypeExpr.collection .hashBag placeSort, markingSort],
      checkRuleTyping petri rule (ruleScope petri rule type) type = true ∧ rule.premises = [] ∧
        ((instanceContext rule).map Prod.fst).Nodup ∧
        (∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.schemaVariables) ∧
        ∀ key ∈ restNames rule.right, key ∈ restNames rule.left := by
    decide +kernel
  intro rule member type sort
  obtain ⟨checked, premiseFree, distinct, declaredOnLeft, rests⟩ := facts rule member type sort
  exact matchSorted_of_check checked premiseFree distinct declaredOnLeft rests

/-- **Both rules type their redexes**: a bag of places with a place at its root, read at the bag type and at the
marking. -/
theorem petri_typesRedexes :
    TypesRedexes [] petri FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) := by
  intro rule member
  have direct := petri_matchSorted rule member _ List.mem_cons_self
  have authored : ∀ {labelRule : GrammarRule}, labelRule.category = "Place" → ∀ constructor ∈ petri.terms,
      bareCollectionElementType? constructor .hashBag (.base constructor.category) = some (.base labelRule.category) →
        ∃ scope, MatchSorted [] petri FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule scope
          (.base constructor.category) := by
    intro labelRule category constructor constructorMember found
    rw [category] at found
    rw [petri_bare constructor constructorMember found]
    exact ⟨_, petri_matchSorted rule member markingSort (by simp)⟩
  have members := member
  simp only [petri, List.mem_cons, List.not_mem_nil, or_false] at members
  rcases members with same | same
  · exact @ruleTypesRedexes_of_collectionHeaded [] petri petri_valid _ _ rule _ _ _ _ _
      (petri.terms[0]'(by decide +kernel)) (congrArg RewriteRule.left same) List.mem_cons_self (List.getElem_mem _)
      rfl ⟨_, direct⟩ (authored rfl)
  · exact @ruleTypesRedexes_of_collectionHeaded [] petri petri_valid _ _ rule _ _ _ _ _
      (petri.terms[2]'(by decide +kernel)) (congrArg RewriteRule.left same) List.mem_cons_self (List.getElem_mem _)
      rfl ⟨_, direct⟩ (authored rfl)

/-- **The compiled step of the Petri net on object terms** is the reference step, to object terms of the source's
sort, in every context with no variable of a collection type. -/
theorem petri_compiled : ∃ program, clausesOf petri [] = .ok program ∧
    ∀ {bound : List TypeExpr} {type : TypeExpr} {s : Pattern},
      bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted petri FreeTypeContext.empty bound type s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty petri) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty petri s t ∧
            OpenPatternWellSorted petri FreeTypeContext.empty bound type t) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf petri [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext sourceObject w =>
    derives_step_iff_typed (signatures := []) petri_valid petri_choice petri_aligned (empty_rows _ _)
      (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
      (TypesRedexes.typesRedexesAt petri_typesRedexes _)
      (clausesOf_spec computed).1 inContext sourceObject (w := w)⟩

/-- The marking `{A, B}`. -/
def marking : Pattern := .collection .hashBag [.apply "A" [], .apply "B" []] none

/-- The marking `{C, D}`. -/
def consumed : Pattern := .collection .hashBag [.apply "C" [], .apply "D" []] none

/-- **The compiled program fires `ConsumeAB`** from the marking `{A, B}` to `{C, D}`. -/
theorem petri_fires : ∃ program, clausesOf petri [] = .ok program ∧
    Derives (premiseRelations RelationEnv.empty petri) program stepRelation (encode marking) (encode consumed) := by
  obtain ⟨program, computed, compiled⟩ := petri_compiled
  have object : OpenPatternWellSorted petri FreeTypeContext.empty [] markingSort marking :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  refine ⟨program, computed, (compiled nil_mem_collectionFreeContexts_empty object _).mpr ⟨_, rfl, ?_, ?_⟩⟩
  · exact ⟨.rule 0 [("rest", .collection .hashBag [] none)] [],
      (Mettapedia.OSLF.MeTTaIL.ReferenceStep.checkStep_eq_some_iff RelationEnv.empty petri _).mp
        (by decide +kernel)⟩
  · exact checkOpenPatternWellSorted_sound (by decide +kernel)

/-! ## The λ-calculus with congruences under a binder -/

def fullLambda : LanguageDef := module_language_view% FullLambda.language.toOption

theorem fullLambda_loaded : FullLambda.language.toOption = some fullLambda := by decide +kernel

theorem fullLambda_valid : fullLambda.validate = [] := by decide_cbv

theorem fullLambda_choice : CollectionChoiceDeterministic fullLambda :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem fullLambda_aligned : ReferenceProfile fullLambda := by
  unfold ReferenceProfile
  decide +kernel

def termSort : TypeExpr := .base "Term"

/-- **The inferred sorts**: `Beta` declares only its argument, the congruences nothing. -/
theorem fullLambda_inferred :
    fullLambda.rewrites.map (·.typeContext) =
      [[("argument", termSort), ("body", termSort)], [("x", termSort), ("other", termSort), ("y", termSort)],
        [("other", termSort), ("x", termSort), ("y", termSort)], [("x", termSort), ("y", termSort)]] := by
  decide +kernel

/-- The binders above a step premise: the scope of its source variable. -/
def premiseBinders (language : LanguageDef) (rule : RewriteRule) (type : TypeExpr) : Premise → List TypeExpr
  | .congruence (.fvar key) _ => ruleScope language rule type key
  | _ => []

/-- **Every rule is match-sorted** at `Term`, its premise typed under the binders of its source: none for the
congruences of an application, the bound term for the one under `Lam`. -/
theorem fullLambda_matchSorted : ∀ rule ∈ fullLambda.rewrites,
    MatchSorted [] fullLambda FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule
      (ruleScope fullLambda rule termSort) termSort := by
  have facts : ∀ rule ∈ fullLambda.rewrites,
      checkRuleTyping fullLambda rule (ruleScope fullLambda rule termSort) termSort = true ∧
      (∀ premise ∈ rule.premises,
        checkPremiseTyping fullLambda [] (ruleScope fullLambda rule termSort) (premiseContext rule)
            (premiseBinders fullLambda rule termSort premise) termSort premise = true ∧
          ∀ binder ∈ premiseBinders fullLambda rule termSort premise, isCollectionType binder = false) ∧
      ((instanceContext rule).map Prod.fst).Nodup ∧ restNames rule.right = [] := by
    decide +kernel
  have flows : ∀ rule ∈ fullLambda.rewrites,
      flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true := by
    decide_cbv
  have bound : ∀ rule ∈ fullLambda.rewrites, ∀ entry ∈ instanceContext rule,
      entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.premiseProducedFvarNames []) := by
    decide_cbv
  intro rule member
  obtain ⟨checked, premises, distinct, noRests⟩ := facts rule member
  exact
    { typed := ruleTyping_of_check checked
      premisesTyped := fun premise inside => ⟨premiseBinders fullLambda rule termSort premise,
        premiseTyping_of_check (premises premise inside).1,
        collectionFreeContexts_append (premises premise inside).2⟩
      distinct := distinct
      flows := flows rule member
      declaredBound := bound rule member
      rightRestsSplice := fun key inside => by
        rw [noRests] at inside
        cases inside }

/-- **Every rule types its redexes**: all four are constructor-headed. -/
theorem fullLambda_typesRedexes :
    TypesRedexes [] fullLambda FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) := by
  have headed : ∀ rule ∈ fullLambda.rewrites, constructorHeaded rule.left = true := by decide +kernel
  intro rule member
  exact @ruleTypesRedexes_of_headed [] fullLambda fullLambda_valid _ _ rule _ _ (fullLambda_matchSorted rule member)
    (exists_apply_of_constructorHeaded (headed rule member))

/-- **The compiled step of the λ-calculus on object terms** is the reference step, to object terms of the source's
sort, in every context with no variable of a collection type. -/
theorem fullLambda_compiled : ∃ program, clausesOf fullLambda [] = .ok program ∧
    ∀ {bound : List TypeExpr} {type : TypeExpr} {s : Pattern},
      bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted fullLambda FreeTypeContext.empty bound type s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty fullLambda) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty fullLambda s t ∧
            OpenPatternWellSorted fullLambda FreeTypeContext.empty bound type t) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf fullLambda [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext sourceObject w =>
    derives_step_iff_typed (signatures := []) fullLambda_valid fullLambda_choice fullLambda_aligned
      (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
      (TypesRedexes.typesRedexesAt fullLambda_typesRedexes _)
      (clausesOf_spec computed).1 inContext sourceObject (w := w)⟩

/-! ## ρ-calculus communication -/

def rho : LanguageDef := module_language_view% RhoCalc.language.toOption

theorem rho_loaded : RhoCalc.language.toOption = some rho := by decide +kernel

/-- The authored ρ-calculus' grammar with its communication rule. -/
def comm : LanguageDef := module_language_view% (some (restrictTo rho ["Comm"]))

theorem comm_exact : restrictTo rho ["Comm"] = comm := by decide +kernel

theorem comm_valid : comm.validate = [] := by decide_cbv

theorem comm_choice : CollectionChoiceDeterministic comm :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem comm_aligned : ReferenceProfile comm := by
  unfold ReferenceProfile
  decide +kernel

def procSort : TypeExpr := .base "Proc"
def nameSort : TypeExpr := .base "Name"

/-- **The inferred sorts**: `Comm` declares `n`, `p` and `q`; its rest is inferred at a bag of processes. -/
theorem comm_inferred :
    comm.rewrites.map (·.typeContext) =
      [[("n", nameSort), ("p", procSort), ("q", procSort), ("rest", .collection .hashBag procSort)]] := by
  decide +kernel

/-- The only bare constructor of bags of processes is parallel composition. -/
theorem comm_bare : ∀ constructor ∈ comm.terms,
    bareCollectionElementType? constructor .hashBag (.base constructor.category) = some procSort →
      constructor.category = "Proc" := by
  decide +kernel

/-- **`Comm` is match-sorted** at the bag of processes and at `Proc`, its continuation captured under the binder of
the input. -/
theorem comm_matchSorted : ∀ rule ∈ comm.rewrites, ∀ type ∈ [TypeExpr.collection .hashBag procSort, procSort],
    MatchSorted [] comm FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule
      (ruleScope comm rule type) type := by
  have facts : ∀ rule ∈ comm.rewrites, ∀ type ∈ [TypeExpr.collection .hashBag procSort, procSort],
      checkRuleTyping comm rule (ruleScope comm rule type) type = true ∧ rule.premises = [] ∧
        ((instanceContext rule).map Prod.fst).Nodup ∧
        (∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.schemaVariables) ∧
        ∀ key ∈ restNames rule.right, key ∈ restNames rule.left := by
    decide +kernel
  intro rule member type sort
  obtain ⟨checked, premiseFree, distinct, declaredOnLeft, rests⟩ := facts rule member type sort
  exact matchSorted_of_check checked premiseFree distinct declaredOnLeft rests

/-- **`Comm` types its redexes**: a bag of processes with an input at its root. -/
theorem comm_typesRedexes :
    TypesRedexes [] comm FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) := by
  intro rule member
  have direct := comm_matchSorted rule member _ List.mem_cons_self
  have authored : ∀ {labelRule : GrammarRule}, labelRule.category = "Proc" → ∀ constructor ∈ comm.terms,
      bareCollectionElementType? constructor .hashBag (.base constructor.category) = some (.base labelRule.category) →
        ∃ scope, MatchSorted [] comm FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) rule scope
          (.base constructor.category) := by
    intro labelRule category constructor constructorMember found
    rw [category] at found
    rw [comm_bare constructor constructorMember found]
    exact ⟨_, comm_matchSorted rule member procSort (by simp)⟩
  have members := member
  simp only [comm, List.mem_cons, List.not_mem_nil, or_false] at members
  exact @ruleTypesRedexes_of_collectionHeaded [] comm comm_valid _ _ rule _ _ _ _ _
    (comm.terms[5]'(by decide +kernel)) (congrArg RewriteRule.left members) List.mem_cons_self (List.getElem_mem _)
    rfl ⟨_, direct⟩ (authored rfl)

/-- **The compiled step of ρ-calculus communication on object terms** is the reference step, to object terms of the
source's sort, in every context with no variable of a collection type. -/
theorem comm_compiled : ∃ program, clausesOf comm [] = .ok program ∧
    ∀ {bound : List TypeExpr} {type : TypeExpr} {s : Pattern},
      bound ∈ collectionFreeContexts FreeTypeContext.empty →
      OpenPatternWellSorted comm FreeTypeContext.empty bound type s → ∀ w : Expr,
        (Derives (premiseRelations RelationEnv.empty comm) program stepRelation (encode s) w ↔
          ∃ t, w = encode t ∧ Step RelationEnv.empty comm s t ∧
            OpenPatternWellSorted comm FreeTypeContext.empty bound type t) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf comm [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun inContext sourceObject w =>
    derives_step_iff_typed (signatures := []) comm_valid comm_choice comm_aligned (empty_rows _ _)
      (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _)
      (TypesRedexes.typesRedexesAt comm_typesRedexes _)
      (clausesOf_spec computed).1 inContext sourceObject (w := w)⟩

/-- ρ's congruence rule, elaborated: `{S, ...rest} ~> {T, ...rest}` with `S ~> T`. -/
def parCong : RewriteRule := rho.rewrites[1]'(by decide +kernel)

/-- The bag `{@(0)}`, of one name. -/
def nameBag : Pattern := .collection .hashBag [.apply "NQuote" [.apply "PZero" []]] none

/-- **Negative: `ParCong` does not type its redexes.** It is typed at `Proc` and at bags of processes, with `S` a
process (`parCong_typed`), but its left side matches the bag `{@(0)}`, an object term of bags of names, at which no
typing of its left side exists over its context. -/
theorem parCong_matches_names :
    RuleTyping rho parCong (ruleScope rho parCong procSort) procSort ∧
      OpenPatternWellSorted rho FreeTypeContext.empty [] (.collection .hashBag nameSort) nameBag ∧
      (∃ bindings, MatchRel parCong.left nameBag bindings) ∧
      ∀ scope, ¬ RuleTyping rho parCong scope (.collection .hashBag nameSort) := by
  refine ⟨ruleTyping_of_check (by decide +kernel), checkOpenPatternWellSorted_sound (by decide +kernel),
    ⟨_, Mettapedia.OSLF.MeTTaIL.MatchSpec.matchPattern_iff_matchRel.mp
      (List.getElem_mem (show 0 < (matchPattern parCong.left nameBag).length by decide +kernel))⟩,
    fun scope typed => ?_⟩
  have left := typed.left
  have shape : parCong.left = .collection .hashBag [.fvar "S"] (some "rest") := by decide +kernel
  rw [shape] at left
  cases left with
  | collection elements _ =>
      cases elements with
      | cons head _ =>
          cases head with
          | fvar lookup =>
              have declared := (captureContext_eq_some lookup).2
              have inferred : FreeTypeContext.ofList (instanceContext parCong) "S" = some procSort := by
                decide +kernel
              rw [inferred] at declared
              exact absurd declared (by decide)

end Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.petri_typesRedexes
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.petri_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.petri_fires
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.fullLambda_typesRedexes
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.fullLambda_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.comm_typesRedexes
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.comm_compiled
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceModules.parCong_matches_names
