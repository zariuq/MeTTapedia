module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Separators
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Scoped
public import Mettapedia.GSLT.Compilation.Correctness.RedexSupport
public import Mettapedia.GSLT.LanguageDef.SchematicPresentationTransport
public import Mettapedia.GSLT.LanguageDef.SchematicSignatureTransport
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

@[expose] public section

/-!
# Typed contexts along maps of declarations

A map of declarations `s` whose constructor declarations land among those of the target language
(`SchematicTransport.Terms s l k`) carries typed programs (`program_map`) and typed one-hole
contexts (`checkContext_map`) of one authored language to the other. Plugging commutes with the
map (`mapOneHoleContext_fill`). A presentation map of two languages also carries their
conversions and their steps (`PresentationMap.conversion`, `PresentationMap.raw`). Together these
give an interpretation of typed contexts between two stages read at the presentation boundary
(`interpretation`), along which separators are carried, kept partially or refused by the
definitions of `Separators`. The map may rename and merge constructors and sorts.

Two carriers of single answers act along such an interpretation. `decisive` carries the answers
that use no complete frontier and leaves the others pending, since the receiving language may
have more steps at a frontier state. `rechecked` also recomputes, from the receiving declarations
alone, an answer that the image of a state has no step (`quiet`, by `RedexSupport.excludes`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.DeclarationMaps

open IndexedOperational (OperationalTranslation)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTermParam
  mapGrammarRule bareParams_mapGrammarRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Terms PresentationMap)
open Mettapedia.GSLT.LanguageDef.CIGSLT (mapOneHoleContext mapOneHoleContext_fill)
open Scoped (typedContexts)

variable {s : LanguageDefSymbolMap} {l k : LanguageDef.Source}

/-! ## Typing along a map of declarations -/

theorem isObjectPatternList_map (s : LanguageDefSymbolMap) :
    ∀ ps : List Pattern, isObjectPatternList (ps.map (mapPattern s)) = isObjectPatternList ps
  | [] => rfl
  | p :: ps => by
    simp only [List.map, isObjectPatternList, isObjectPattern_mapPattern,
      isObjectPatternList_map s ps]

theorem directElement_map (s : LanguageDefSymbolMap) (t : TypeExpr) (kind : CollType) :
    Typed.directElement (mapTypeExpr s t) kind = (Typed.directElement t kind).map (mapTypeExpr s) := by
  cases t with
  | collection actual element =>
    by_cases same : actual = kind <;> simp [Typed.directElement, mapTypeExpr, same]
  | base _ => rfl
  | arrow _ _ => rfl
  | multiBinder _ => rfl

theorem bareElement_map {r : GrammarRule} {kind : CollType} {expected element : TypeExpr}
    (found : bareCollectionElementType? r kind expected = some element) :
    bareCollectionElementType? (mapGrammarRule s r) kind (mapTypeExpr s expected) =
      some (mapTypeExpr s element) := by
  obtain ⟨rfl, name, shape⟩ := (bareCollectionElementType?_eq_some_iff ..).mp found
  apply (bareCollectionElementType?_eq_some_iff ..).mpr
  refine ⟨rfl, name, ?_⟩
  rw [bareParams_mapGrammarRule, shape]
  rfl

theorem usesBare_map (r : GrammarRule) :
    usesBareCollection? (mapGrammarRule s r) = usesBareCollection? r := by
  apply Bool.eq_iff_iff.mpr
  rw [usesBareCollection?_eq_true_iff, usesBareCollection?_eq_true_iff]
  exact usesBareCollection_mapGrammarRule_iff s r

theorem checkArguments_map (m : Terms s l k) {Γ : List TypeExpr} {xs : List Pattern}
    {ps : List TermParam} (objects : isObjectPatternList xs = true)
    (checked : checkArgumentsHaveTypes l FreeTypeContext.empty Γ xs ps = true) :
    checkArgumentsHaveTypes k FreeTypeContext.empty (Γ.map (mapTypeExpr s))
      (xs.map (mapPattern s)) (ps.map (mapTermParam s)) = true := by
  have typed := m.typedArgs
    (checkArgumentsHaveTypes_sound_of (fun _ _ _ ok => checkHasType_sound ok) checked)
  rw [FreeTypeContext.map_empty] at typed
  exact checkArgumentsHaveTypes_complete_of_objects typed
    (by rw [isObjectPatternList_map]; exact objects)

theorem checkElements_map (m : Terms s l k) {Γ : List TypeExpr} {xs : List Pattern}
    {t : TypeExpr} (objects : isObjectPatternList xs = true)
    (checked : checkElementsHaveType l FreeTypeContext.empty Γ xs t = true) :
    checkElementsHaveType k FreeTypeContext.empty (Γ.map (mapTypeExpr s))
      (xs.map (mapPattern s)) (mapTypeExpr s t) = true := by
  have typed := m.typedElems (checkElementsHaveType_sound checked)
  rw [FreeTypeContext.map_empty] at typed
  exact checkElementsHaveType_complete_of_objects typed
    (by rw [isObjectPatternList_map]; exact objects)

/-- **Typed one-hole contexts are carried along a map of declarations**: every frame on the path
is a slot of the image declaration, and every other argument keeps its type. -/
theorem checkContext_map (m : Terms s l k) :
    ∀ (c : OneHoleContext) {Γ : List TypeExpr} {hole : String} {expected : TypeExpr},
      Typed.checkContext l Γ hole expected c = true →
      Typed.checkContext k (Γ.map (mapTypeExpr s)) (s.sort hole) (mapTypeExpr s expected)
        (mapOneHoleContext s c) = true
  | .hole, Γ, hole, expected, checked => by
    simp only [Typed.checkContext, mapOneHoleContext, beq_iff_eq] at checked ⊢
    rw [checked]
    rfl
  | .apply label before inner after, Γ, hole, expected, checked => by
    simp only [Typed.checkContext, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at checked
    obtain ⟨rule, member, ⟨⟨⟨⟨⟨⟨⟨atSort, atLabel⟩, notBare⟩, objectsBefore⟩, objectsAfter⟩,
      typedBefore⟩, typedAfter⟩, slot⟩⟩ := checked
    simp only [mapOneHoleContext, Typed.checkContext, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true']
    refine ⟨mapGrammarRule s rule, m rule member, ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [atSort]
      rfl
    · rw [← atLabel]
      rfl
    · rw [usesBare_map]
      exact notBare
    · rw [isObjectPatternList_map]
      exact objectsBefore
    · rw [isObjectPatternList_map]
      exact objectsAfter
    · have carried := checkArguments_map m objectsBefore typedBefore
      simpa only [mapGrammarRule, List.length_map, List.map_take] using carried
    · have carried := checkArguments_map m objectsAfter typedAfter
      simpa only [mapGrammarRule, List.length_map, List.map_drop] using carried
    · revert slot
      cases found : rule.params[before.length]? with
      | none => simp
      | some param =>
        have image : (mapGrammarRule s rule).params[(before.map (mapPattern s)).length]? =
            some (mapTermParam s param) := by
          simp [mapGrammarRule, found]
        cases typed : parameterType? param with
        | none => simp [typed]
        | some slotType =>
          intro slot
          dsimp only at slot
          rw [typed] at slot
          rw [image]
          dsimp only
          rw [parameterType?_mapTermParam, typed]
          exact checkContext_map m inner slot
  | .lambda name inner, Γ, hole, expected, checked => by
    cases expected with
    | arrow domain body =>
      cases domain with
      | base binder =>
        exact checkContext_map m inner (Γ := .base binder :: Γ) (hole := hole) (expected := body)
          checked
      | arrow _ _ => simp [Typed.checkContext] at checked
      | multiBinder _ => simp [Typed.checkContext] at checked
      | collection _ _ => simp [Typed.checkContext] at checked
    | base _ => simp [Typed.checkContext] at checked
    | multiBinder _ => simp [Typed.checkContext] at checked
    | collection _ _ => simp [Typed.checkContext] at checked
  | .multiLambda _ _ _, _, _, _, checked => by simp [Typed.checkContext] at checked
  | .substBody _ _, _, _, _, checked => by simp [Typed.checkContext] at checked
  | .substReplacement _ _, _, _, _, checked => by simp [Typed.checkContext] at checked
  | .collection kind before inner after rest, Γ, hole, expected, checked => by
    simp only [Typed.checkContext, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at checked
    obtain ⟨⟨⟨noRest, objectsBefore⟩, objectsAfter⟩, direct | ⟨rule, member, bare⟩⟩ := checked
    · simp only [mapOneHoleContext, Typed.checkContext, Bool.and_eq_true,
        Bool.or_eq_true, List.any_eq_true]
      refine ⟨⟨⟨noRest, by rw [isObjectPatternList_map]; exact objectsBefore⟩,
        by rw [isObjectPatternList_map]; exact objectsAfter⟩, Or.inl ?_⟩
      revert direct
      cases found : Typed.directElement expected kind with
      | none => simp
      | some element =>
        intro direct
        simp only [Bool.and_eq_true] at direct
        obtain ⟨⟨typedBefore, typedAfter⟩, inside⟩ := direct
        rw [directElement_map, found]
        simp only [Option.map_some, Bool.and_eq_true]
        exact ⟨⟨checkElements_map m objectsBefore typedBefore,
          checkElements_map m objectsAfter typedAfter⟩, checkContext_map m inner inside⟩
    · simp only [mapOneHoleContext, Typed.checkContext, Bool.and_eq_true,
        Bool.or_eq_true, List.any_eq_true]
      refine ⟨⟨⟨noRest, by rw [isObjectPatternList_map]; exact objectsBefore⟩,
        by rw [isObjectPatternList_map]; exact objectsAfter⟩,
        Or.inr ⟨mapGrammarRule s rule, m rule member, ?_⟩⟩
      revert bare
      cases found : bareCollectionElementType? rule kind expected with
      | none => simp
      | some element =>
        intro bare
        simp only [Bool.and_eq_true] at bare
        obtain ⟨⟨typedBefore, typedAfter⟩, inside⟩ := bare
        rw [bareElement_map found]
        simp only [Bool.and_eq_true]
        exact ⟨⟨checkElements_map m objectsBefore typedBefore,
          checkElements_map m objectsAfter typedAfter⟩, checkContext_map m inner inside⟩

/-- **Typed programs are carried along a map of declarations.** -/
theorem program_map (m : Terms s l k) {sort : String} {x : Pattern}
    (program : Typed.Program l sort x) : Typed.Program k (s.sort sort) (mapPattern s x) := by
  refine ⟨by rw [isObjectPattern_mapPattern]; exact program.1, ?_⟩
  have typed := m.typed program.2
  rw [FreeTypeContext.map_empty] at typed
  exact typed

/-! ## Interpretations between stages -/

/-- A stage of an authored language read at the presentation boundary. -/
def presented (l : LanguageDef.Source) (env : Engine.RelationEnv) (select : Nat → Bool) :
    IndExecution.Language :=
  ⟨⟨l, env, .presentation⟩, select⟩

variable {env other : Engine.RelationEnv}

/-- **A presentation map acts on the compiled steps of the two stages**: conversions by
`PresentationMap.conversion`, contractions by `PresentationMap.raw`. -/
def stepMap (f : PresentationMap env other l k) (select select' : Nat → Bool) :
    OperationalTranslation (ScopedObservations.steps (presented l env select))
      (ScopedObservations.steps (presented k other select')) where
  mapTerm := f.term
  mapEquiv {_ _} same :=
    ((ScopedObservations.observation (presented k other select')).converts _ _).mpr
      (f.conversion (((ScopedObservations.observation (presented l env select)).converts _ _).mp
        same))
  mapStep {x y} step := by
    obtain ⟨a, b, before, ⟨w, valid⟩, after⟩ :=
      (ScopedObservations.outgoing_iff (presented l env select) x y).mp step
    exact (ScopedObservations.outgoing_iff (presented k other select') _ _).mpr
      ⟨f.term a, f.term b, f.conversion before, ⟨f.rules.carry w, f.raw valid⟩, f.conversion after⟩

/-- **The interpretation of typed contexts along a presentation map**: terms and contexts by the
symbol action, interfaces by the sort action. -/
def interpretation (f : PresentationMap env other l k) (select select' : Nat → Bool) :
    Interpretation (typedContexts (presented l env select))
      (typedContexts (presented k other select')) where
  map := stepMap f select select'
  interface := f.symbols.sort
  context c := ⟨mapOneHoleContext f.symbols c.1, checkContext_map f.terms c.1 c.2⟩
  plug c x := (mapOneHoleContext_fill f.symbols c.1 x).symm
  admits program := program_map f.terms program

/-! ## Carrying single answers -/

instance (L : IndExecution.Language) : DecidableEq (ScopedObservations.steps L).Term :=
  inferInstanceAs (DecidableEq Pattern)

instance (L : IndExecution.Language) (j : (typedContexts L).Interface)
    (z : (ScopedObservations.steps L).Term) : Decidable ((typedContexts L).admits j z) :=
  decidable_of_iff (Typed.checkProgram L.stage.language j z = true) Typed.checkProgram_iff

/-- The same decision at an interface written as a sort name. -/
instance (L : IndExecution.Language) (j : String) (z : (ScopedObservations.steps L).Term) :
    Decidable ((typedContexts L).admits j z) :=
  decidable_of_iff (Typed.checkProgram L.stage.language j z = true) Typed.checkProgram_iff

/-- The steps of a presented stage, each edge read with its target only. -/
abbrev Steps (l : LanguageDef.Source) (env : Engine.RelationEnv) (select : Nat → Bool) :=
  bare (ScopedObservations.steps (presented l env select))

/-- **Carry the answers that use no complete frontier.** Their edges are carried by the map of
steps, so they arrive with their sign (`ModalReceipts.transferOn`). An answer that used a complete
frontier stays pending: the receiving language may have more steps at a frontier state. -/
noncomputable def decisive (f : PresentationMap env other l k) (select select' : Nat → Bool) :
    Carrier (interpretation f select select') (Steps l env select) (Steps k other select') where
  carry {_ _ _} r :=
    match used : ModalReceipts.coverageSites r with
    | [] => some (ModalReceipts.transferOn (A := Steps l env select) (B := Steps k other select')
        (stepMap f select select') (fun {a} => a.elim)
        (fun {_} e => ⟨f.term e.1, (stepMap f select select').mapStep e.2⟩) (fun _ => rfl) r
        (fun _ inside => by rw [used] at inside; cases inside))
    | _ :: _ => none

/-- **Recheck in the receiving language that a state has no step**: the redex support check of
the receiving declarations, with no relation names (`RedexSupport.excludes`). -/
def quiet (k : LanguageDef.Source) (other : Engine.RelationEnv) (select' : Nat → Bool) (z : Pattern) :
    Option (ModalReceipts.Receipt (Steps k other select') (.dia () .top) z false) :=
  if ok : RedexSupport.excludes k z [] = true then
    some (.coverage [] (fun y step => (RedexSupport.compiled_normal (names := []) .presentation
        (fun _ h => nomatch h) ok ⟨y, (ScopedObservations.outgoing_iff _ _ _).mp step⟩).elim)
      (fun _ h => nomatch h))
  else none

/-- **Carry the decisive answers and recheck a pending no-step answer** in the receiving language.
Any other pending answer stays pending. -/
noncomputable def rechecked (f : PresentationMap env other l k) (select select' : Nat → Bool) :
    Carrier (interpretation f select select') (Steps l env select) (Steps k other select') where
  carry {p z b} r :=
    match (decisive f select select').carry r with
    | some carried => some carried
    | none =>
      match p, b with
      | .dia () .top, false => quiet k other select' (f.term z)
      | _, _ => none

#print axioms checkContext_map
#print axioms program_map
#print axioms stepMap
#print axioms interpretation
#print axioms decisive
#print axioms quiet
#print axioms rechecked

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.DeclarationMaps

end
