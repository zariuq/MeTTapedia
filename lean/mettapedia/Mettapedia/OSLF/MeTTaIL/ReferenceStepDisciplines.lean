import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
import Mettapedia.OSLF.MeTTaIL.DeclaredMatching
import Mettapedia.GSLT.LanguageDef.SortedEquationInstance
import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
import Mettapedia.GSLT.LanguageDef.WellSortedOccurrenceReplacement
import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping

/-!
# Equation disciplines of the reference relation

An authored equation declares, in its type context, the sort each schema variable ranges over. The reference
relation's equations (`ReferenceStep.AuthoredEquation`) match a side of the equation with the ordinary pattern matcher
and do not read that context, so a variable declared to be a name may be bound to a process. That is the **syntax
theory** of the equations. The disciplines below read the context, each in its own way, and live beside it:

- `raw`: every binding is admitted; the syntax theory (`disciplinedEquation_raw_iff`);
- `sorted`: each declared variable is bound to a pattern of its declared type in some context, as the derived
  collection laws already require of their elements. A variable occurring under a binder of the term may still be
  bound to that binder's variable;
- `fresh`: sorted, and **scoped values** (`ScopedValues`): a variable that the instantiated side uses outside a binder
  the matched side captured it under is bound to a closed pattern. The scoped instantiation lifts a value used deeper
  than it was captured but does not lower one used shallower, so without this a bound variable of the value would
  change binder: `λy. Lam (λx. App x x)` would be an η-instance of `λy. y`. With it, the η-law `Lam (λx. App F x) = F`
  reads its side condition, `x` not free in `F`;
- `closed`: each declared variable is bound to a closed object term of its declared type, with scoped values.

A closed binding is fresh, a fresh binding is sorted, and a sorted binding is admitted raw (`BindingsAdmitted.mono`,
`ScopeAdmitted.mono`), so the disciplined equivalences are contained in one another (`DisciplinedEquivalent.mono`,
`DisciplinedEquivalent.toEquivalent`). In an
equation-free language every discipline is equality (`disciplinedEquivalent_iff_eq_of_isEquationFree`). The closed
discipline is the one the generated equation theory already states (`EquationSemantics.SortedBindings`,
`bindingsAdmitted_closed_iff`). The disciplines differ only on authored equations: a language whose equations are all
derived from its declarations reads them alike under each (`disciplinedStep_iff_of_equations_nil`).

**The typed interpretation** reads an equation as a judgment `Γ ⊢ s ≡ t : T` (`TypedStep`, `TypedEquivalent`): one
admitted instance between two object terms of the same type in the same context. Typing a whole term types each of its
occurrences in the binder context there (`WellSorted.hasType_typedAt`), so the instance is read at the sort and the
binder context of the place it rewrites, as the binding disciplines above cannot: they see a binding without its place.
Frames that keep types carry the judgment (`TypedEquivalent.fill`), in particular every typed occurrence of base type
(`TypedEquivalent.congr`), and it is contained in the discipline it interprets (`TypedEquivalent.toDisciplined`).

**The sorted equation theory** (`EquationSemantics.SortedEquationEquiv`) reads each orientation of an equation the
ordinary matcher reads as a rule, lifting a value captured outside a binder to its use under it, and an equation with
binders declaring its binding dependencies under its declaration, matched by the ordinary matcher. Its instances are
reference instances (`authoredEquation_of_sortedEquationInstance`) on an aligned language whose orientations read by
the ordinary matcher are aligned rules (`OrientationsAligned`) and whose declared orientations have admitted
declarations and linear matched sides (`DeclaredEquationsRead`): a declared instance is then a firing of the scoped
executor, whose matcher reads at each binding occurrence the contextual value of the ordinary match, at an ambient
context holding the place and the support of the bindings (`scopedFiring_of_declaredTyping`). Its theory of closed
terms is contained in the reference equivalence (`equivalent_of_sortedEquationEquiv`), declared equations included.
-/

set_option autoImplicit false

/-! ## What the declared reading reads -/

namespace Mettapedia.GSLT.LanguageDef.WellSorted

open Mettapedia.OSLF.MeTTaIL.Syntax

mutual
/-- **An object term carries no collection rest.** -/
theorem restFree_of_isObjectPattern : ∀ {pattern : Pattern}, isObjectPattern pattern = true → pattern.restFree = true
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply _ _, object => by
      simp only [isObjectPattern] at object
      simpa only [Pattern.restFree] using restFreeList_of_isObjectPatternList object
  | .lambda _ _, object => by
      simp only [isObjectPattern] at object
      simpa only [Pattern.restFree] using restFree_of_isObjectPattern object
  | .multiLambda _ _ _, object => by
      simp only [isObjectPattern] at object
      simpa only [Pattern.restFree] using restFree_of_isObjectPattern object
  | .subst _ _, object => by simp [isObjectPattern] at object
  | .collection _ _ _, object => by
      simp only [isObjectPattern, Bool.and_eq_true] at object
      simp only [Pattern.restFree, object.1, restFreeList_of_isObjectPatternList object.2, Bool.and_self]

/-- The ordered companion. -/
theorem restFreeList_of_isObjectPatternList :
    ∀ {patterns : List Pattern}, isObjectPatternList patterns = true → Pattern.restFreeList patterns = true
  | [], _ => rfl
  | _ :: _, object => by
      simp only [isObjectPatternList, Bool.and_eq_true] at object
      simp only [Pattern.restFreeList, restFree_of_isObjectPattern object.1,
        restFreeList_of_isObjectPatternList object.2, Bool.and_self]
end

end Mettapedia.GSLT.LanguageDef.WellSorted

namespace Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

open Mettapedia.OSLF.MeTTaIL.Syntax

mutual
/-- **The occurrences of a pattern are of its metavariables, in their order.** -/
theorem spineOccurrences_map_name (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      (spineOccurrences capture site path depth pattern).map (·.occurrence.name) = pattern.freeFvarNames
  | _, _, .bvar _ => by simp [spineOccurrences, Pattern.freeFvarNames]
  | _, _, .fvar _ => by simp [spineOccurrences, Pattern.freeFvarNames]
  | path, depth, .apply _ arguments => by
      simp only [spineOccurrences, Pattern.freeFvarNames]
      exact spineOccurrencesList_map_name capture site path depth 0 arguments
  | path, depth, .lambda _ body => by
      simp only [spineOccurrences, Pattern.freeFvarNames]
      exact spineOccurrences_map_name capture site _ _ body
  | path, depth, .multiLambda _ _ body => by
      simp only [spineOccurrences, Pattern.freeFvarNames]
      exact spineOccurrences_map_name capture site _ _ body
  | path, depth, .subst body replacement => by
      simp only [spineOccurrences, Pattern.freeFvarNames, List.map_append,
        spineOccurrences_map_name capture site _ _ body, spineOccurrences_map_name capture site _ _ replacement]
  | path, depth, .collection _ elements rest => by
      simp only [spineOccurrences, Pattern.freeFvarNames, List.map_append,
        spineOccurrencesList_map_name capture site path depth 0 elements]
      cases rest <;> simp

/-- The ordered companion. -/
theorem spineOccurrencesList_map_name (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      (spineOccurrencesList capture site path depth start patterns).map (·.occurrence.name) =
        Pattern.freeFvarNamesList patterns
  | _, _, _, [] => by simp [spineOccurrencesList, Pattern.freeFvarNamesList]
  | path, depth, start, pattern :: patterns => by
      simp only [spineOccurrencesList, Pattern.freeFvarNamesList, List.map_append,
        spineOccurrences_map_name capture site _ _ pattern,
        spineOccurrencesList_map_name capture site path depth (start + 1) patterns]
end

end Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (captureDepth)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrences_map_name)
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement (firstOccurrence?_of_mem)

/-- **In a linear pattern every occurrence is its metavariable's first**, captured under its own binders. -/
theorem firstOccurrence?_of_linear {capture : String → Nat} {site : RulePatternSite} {depth : Nat}
    {pattern : Pattern} (linear : pattern.freeFvarNames.Nodup) {entry : SpineOccurrence}
    (inside : entry ∈ spineOccurrences capture site [] depth pattern) :
    firstOccurrence? entry.occurrence.name pattern = some entry.occurrence.path ∧
      captureDepth entry.occurrence.name depth pattern = some entry.depth := by
  obtain ⟨path, found⟩ := firstOccurrence?_of_mem entry.occurrence.name pattern
    (mem_freeFvarNames_of_mem_spineOccurrences capture site [] depth pattern entry inside)
  obtain ⟨first, firstInside, named, address, captured⟩ :=
    firstOccurrence?_entry capture site entry.occurrence.name [] depth pattern found
  have same : first = entry := List.inj_on_of_nodup_map
    (by rw [spineOccurrences_map_name]; exact linear) firstInside inside named
  subst same
  rw [List.nil_append] at address
  exact ⟨address ▸ found, captured⟩

/-- **At a binding occurrence the scoped matcher captures the contextual value**, in every ambient context that
contains the value's reach past its capture binders. -/
theorem occurrenceCapture_eq_contextualValue? {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {entry : SpineOccurrence} {value : Pattern}
    (first : firstOccurrence? entry.occurrence.name rule.left = some entry.occurrence.path)
    (captured : captureDepth entry.occurrence.name 0 sites = some entry.depth)
    (fits : value.looseBVarRange - entry.depth ≤ ambient) :
    occurrenceCapture rule spec ambient .left entry value =
      contextualValue? rule spec sites ambient entry.occurrence.name value := by
  rw [contextualValue?_eq_recoverValue? (by rw [captured, Option.getD_some]; exact fits)]
  simp only [occurrenceCapture, captured, Option.getD_some, bindingArguments?, first]
  rfl

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

namespace Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (instanceContext restNames restNamesList)

mutual
/-- **Every occurrence of a produced side typed against its declaration is of a metavariable of the rule's
instances**, and a rest is a rest of the side, declared at a collection type of its own kind. -/
theorem DeclaredHasType.occurrence_declared {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ {path : List Nat} {binders : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
      DeclaredHasType language rule spec path binders pattern type → ∀ (base : List Nat) (depth : Nat),
        ∀ entry ∈ spineOccurrences capture site base depth pattern,
          ∃ sort, FreeTypeContext.ofList (instanceContext rule) entry.occurrence.name = some sort ∧
            ∀ kind, entry.restKind = some kind →
              entry.occurrence.name ∈ restNames pattern ∧ ∃ elementType, sort = .collection kind elementType
  | _, _, _, _, .bvar _, _, _, _, inside => by simp [spineOccurrences] at inside
  | _, _, _, _, .fvar declaredSort _ _ _, _, _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      exact ⟨_, declaredSort, fun _ restIs => by cases restIs⟩
  | _, _, _, _, .constructor _ _ arguments, base, depth, entry, inside => by
      obtain ⟨sort, declaredSort, rest⟩ := DeclaredArgumentsHaveTypes.occurrence_declared capture site arguments base
        depth 0 entry (by simpa only [spineOccurrences] using inside)
      exact ⟨sort, declaredSort, fun kind restIs => by simpa only [restNames] using rest kind restIs⟩
  | _, _, _, _, .lambda body, base, depth, entry, inside => by
      obtain ⟨sort, declaredSort, rest⟩ := DeclaredHasType.occurrence_declared capture site body _ _ entry
        (by simpa only [spineOccurrences] using inside)
      exact ⟨sort, declaredSort, fun kind restIs => by simpa only [restNames] using rest kind restIs⟩
  | _, _, _, _, .multiLambda body, base, depth, entry, inside => by
      obtain ⟨sort, declaredSort, rest⟩ := DeclaredHasType.occurrence_declared capture site body _ _ entry
        (by simpa only [spineOccurrences] using inside)
      exact ⟨sort, declaredSort, fun kind restIs => by simpa only [restNames] using rest kind restIs⟩
  | _, _, _, _, .collection elements restTyped, base, depth, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      rcases inside with inElements | ⟨name, named, rfl⟩
      · obtain ⟨sort, declaredSort, rest⟩ := DeclaredElementsHaveType.occurrence_declared capture site elements base
          depth 0 entry inElements
        exact ⟨sort, declaredSort, fun kind restIs => by
          obtain ⟨inside, elementType, sortIs⟩ := rest kind restIs
          exact ⟨by simp [restNames, inside], elementType, sortIs⟩⟩
      · subst named
        cases restTyped with
        | some declaredSort =>
            exact ⟨_, declaredSort, fun kind restIs => by
              cases restIs
              exact ⟨by simp [restNames], _, rfl⟩⟩
  | _, _, _, _, .collectionConstructor _ _ elements restTyped, base, depth, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      rcases inside with inElements | ⟨name, named, rfl⟩
      · obtain ⟨sort, declaredSort, rest⟩ := DeclaredElementsHaveType.occurrence_declared capture site elements base
          depth 0 entry inElements
        exact ⟨sort, declaredSort, fun kind restIs => by
          obtain ⟨inside, elementType, sortIs⟩ := rest kind restIs
          exact ⟨by simp [restNames, inside], elementType, sortIs⟩⟩
      · subst named
        cases restTyped with
        | some declaredSort =>
            exact ⟨_, declaredSort, fun kind restIs => by
              cases restIs
              exact ⟨by simp [restNames], _, rfl⟩⟩

/-- The ordered companion. -/
theorem DeclaredArgumentsHaveTypes.occurrence_declared {language : LanguageDef} {rule : RewriteRule}
    {spec : RuleBindingSpec} (capture : String → Nat) (site : RulePatternSite) :
    ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {arguments : List Pattern}
      {parameters : List TermParam},
      DeclaredArgumentsHaveTypes language rule spec path binders index arguments parameters →
        ∀ (base : List Nat) (depth start : Nat), ∀ entry ∈ spineOccurrencesList capture site base depth start arguments,
          ∃ sort, FreeTypeContext.ofList (instanceContext rule) entry.occurrence.name = some sort ∧
            ∀ kind, entry.restKind = some kind →
              entry.occurrence.name ∈ restNamesList arguments ∧ ∃ elementType, sort = .collection kind elementType
  | _, _, _, _, _, .nil, _, _, _, _, inside => by simp [spineOccurrencesList] at inside
  | _, _, _, _, _, .cons _ _ argument arguments, base, depth, start, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · obtain ⟨sort, declaredSort, rest⟩ := DeclaredHasType.occurrence_declared capture site argument _ _ entry here
        exact ⟨sort, declaredSort, fun kind restIs => by
          obtain ⟨inside, elementType, sortIs⟩ := rest kind restIs
          exact ⟨by simp [restNamesList, inside], elementType, sortIs⟩⟩
      · obtain ⟨sort, declaredSort, rest⟩ := DeclaredArgumentsHaveTypes.occurrence_declared capture site arguments
          base depth (start + 1) entry later
        exact ⟨sort, declaredSort, fun kind restIs => by
          obtain ⟨inside, elementType, sortIs⟩ := rest kind restIs
          exact ⟨by simp [restNamesList, inside], elementType, sortIs⟩⟩

/-- The collection companion. -/
theorem DeclaredElementsHaveType.occurrence_declared {language : LanguageDef} {rule : RewriteRule}
    {spec : RuleBindingSpec} (capture : String → Nat) (site : RulePatternSite) :
    ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {elements : List Pattern} {elementType : TypeExpr},
      DeclaredElementsHaveType language rule spec path binders index elements elementType →
        ∀ (base : List Nat) (depth start : Nat), ∀ entry ∈ spineOccurrencesList capture site base depth start elements,
          ∃ sort, FreeTypeContext.ofList (instanceContext rule) entry.occurrence.name = some sort ∧
            ∀ kind, entry.restKind = some kind →
              entry.occurrence.name ∈ restNamesList elements ∧ ∃ elementType, sort = .collection kind elementType
  | _, _, _, _, _, .nil, _, _, _, _, inside => by simp [spineOccurrencesList] at inside
  | _, _, _, _, _, .cons element elements, base, depth, start, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · obtain ⟨sort, declaredSort, rest⟩ := DeclaredHasType.occurrence_declared capture site element _ _ entry here
        exact ⟨sort, declaredSort, fun kind restIs => by
          obtain ⟨inside, elementType, sortIs⟩ := rest kind restIs
          exact ⟨by simp [restNamesList, inside], elementType, sortIs⟩⟩
      · obtain ⟨sort, declaredSort, rest⟩ := DeclaredElementsHaveType.occurrence_declared capture site elements
          base depth (start + 1) entry later
        exact ⟨sort, declaredSort, fun kind restIs => by
          obtain ⟨inside, elementType, sortIs⟩ := rest kind restIs
          exact ⟨by simp [restNamesList, inside], elementType, sortIs⟩⟩
end

end Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match Engine
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)

/-- **How an equation's instances read its type context.** -/
inductive EquationDiscipline where
  /-- Every binding is admitted: the syntax theory. -/
  | raw
  /-- Each declared variable is bound to a pattern of its declared type in some context. -/
  | sorted
  /-- Sorted, with scoped values: no bound variable of a value changes binder. -/
  | fresh
  /-- Each declared variable is bound to a closed object of its declared type, with scoped values. -/
  | closed
  deriving DecidableEq, Repr

/-- The inclusion order of the disciplines: closed, then fresh, then sorted, then raw. -/
def EquationDiscipline.rank : EquationDiscipline → ℕ
  | .closed => 0
  | .fresh => 1
  | .sorted => 2
  | .raw => 3

/-- **The bindings a discipline admits** for an equation's type context. -/
def BindingsAdmitted (language : LanguageDef) : EquationDiscipline → List (String × TypeExpr) → Bindings → Prop
  | .raw, _, _ => True
  | .sorted, typeContext, bindings | .fresh, typeContext, bindings => ∀ name type, (name, type) ∈ typeContext →
      ∃ free bound, HasType language free bound (applyBindings bindings (.fvar name)) type
  | .closed, typeContext, bindings =>
      Mettapedia.GSLT.LanguageDef.EquationSemantics.SortedBindings language FreeTypeContext.empty []
        Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope.empty typeContext bindings

/-- **A stricter discipline admits fewer bindings.** -/
theorem BindingsAdmitted.mono {language : LanguageDef} :
    ∀ {strict loose : EquationDiscipline}, strict.rank ≤ loose.rank →
      ∀ {typeContext : List (String × TypeExpr)} {bindings : Bindings},
        BindingsAdmitted language strict typeContext bindings → BindingsAdmitted language loose typeContext bindings
  | _, .raw, _, _, _, _ => trivial
  | .raw, .sorted, order, _, _, _ => absurd order (by decide)
  | .sorted, .sorted, _, _, _, admitted => admitted
  | .fresh, .sorted, _, _, _, admitted => admitted
  | .closed, .sorted, _, _, _, admitted => fun name type member =>
    ⟨FreeTypeContext.empty, [], (admitted name type member).1⟩
  | .raw, .fresh, order, _, _, _ => absurd order (by decide)
  | .sorted, .fresh, order, _, _, _ => absurd order (by decide)
  | .fresh, .fresh, _, _, _, admitted => admitted
  | .closed, .fresh, _, _, _, admitted => fun name type member =>
    ⟨FreeTypeContext.empty, [], (admitted name type member).1⟩
  | .raw, .closed, order, _, _, _ => absurd order (by decide)
  | .sorted, .closed, order, _, _, _ => absurd order (by decide)
  | .fresh, .closed, order, _, _, _ => absurd order (by decide)
  | .closed, .closed, _, _, _, admitted => admitted

/-! ## Scoped values -/

mutual
/-- The depths, under the binders of a pattern, at which it uses a metavariable. -/
def useDepths (name : String) : ℕ → Pattern → List ℕ
  | depth, .fvar other => if other == name then [depth] else []
  | _, .bvar _ => []
  | depth, .apply _ arguments => useDepthsList name depth arguments
  | depth, .lambda _ body => useDepths name (depth + 1) body
  | depth, .multiLambda arity _ body => useDepths name (depth + arity) body
  | depth, .subst body replacement => useDepths name (depth + 1) body ++ useDepths name depth replacement
  | depth, .collection _ elements rest =>
    useDepthsList name depth elements ++ (if rest == some name then [depth] else [])

/-- The depths at which a list of patterns uses a metavariable. -/
def useDepthsList (name : String) : ℕ → List Pattern → List ℕ
  | _, [] => []
  | depth, pattern :: patterns => useDepths name depth pattern ++ useDepthsList name depth patterns
end

/-- **Scoped values**: a metavariable that the instantiated side uses at fewer binders than the matched side captured
it under is bound to a closed pattern, so that the scoped instantiation, which lifts values used deeper but does not
lower values used shallower, changes the binder of no bound variable. -/
def ScopedValues (matched instantiated : Pattern) (bindings : Bindings) : Prop :=
  ∀ name captured, captureDepth name 0 matched = some captured → (∃ used ∈ useDepths name 0 instantiated, used < captured) →
    (applyBindings bindings (.fvar name)).isWellScopedAt 0 = true

/-- **What a discipline asks of the scope of an instance**: scoped values for the fresh and closed disciplines. -/
def EquationDiscipline.ScopeAdmitted : EquationDiscipline → Pattern → Pattern → Bindings → Prop
  | .raw, _, _, _ | .sorted, _, _, _ => True
  | .fresh, matched, instantiated, bindings | .closed, matched, instantiated, bindings =>
    ScopedValues matched instantiated bindings

/-- **A stricter discipline asks more of the scope.** -/
theorem EquationDiscipline.ScopeAdmitted.mono :
    ∀ {strict loose : EquationDiscipline}, strict.rank ≤ loose.rank →
      ∀ {matched instantiated : Pattern} {bindings : Bindings},
        strict.ScopeAdmitted matched instantiated bindings → loose.ScopeAdmitted matched instantiated bindings
  | _, .raw, _, _, _, _, _ | _, .sorted, _, _, _, _, _ => trivial
  | .raw, .fresh, order, _, _, _, _ | .sorted, .fresh, order, _, _, _, _
  | .raw, .closed, order, _, _, _, _ | .sorted, .closed, order, _, _, _, _
  | .fresh, .closed, order, _, _, _, _ => absurd order (by decide)
  | .fresh, .fresh, _, _, _, _, admitted | .closed, .fresh, _, _, _, _, admitted
  | .closed, .closed, _, _, _, _, admitted => admitted

variable (relEnv : RelationEnv) (language : LanguageDef)

/-- **A disciplined equation instance**: an authored instance whose bindings the discipline admits. -/
inductive DisciplinedEquation (discipline : EquationDiscipline) : Pattern → Pattern → Prop
  | forward {equation : Equation} {source : Pattern} {initial final : Bindings} {witnesses : List Witness} :
      equation ∈ language.equations → readsRaw equation = true →
      initial ∈ matchPattern equation.left source →
      PremisesValid relEnv language (captureSitesOf equation.left equation.premises) initial equation.premises
        witnesses final →
      BindingsAdmitted language discipline equation.typeContext final →
      discipline.ScopeAdmitted (captureSitesOf equation.left equation.premises) equation.right final →
      DisciplinedEquation discipline source
        (applyBindingsScoped (captureSitesOf equation.left equation.premises) final 0 equation.right)
  | reverse {equation : Equation} {source : Pattern} {initial final : Bindings} {witnesses : List Witness} :
      equation ∈ language.equations → readsRaw equation = true →
      initial ∈ matchPattern equation.right source →
      PremisesValid relEnv language (captureSitesOf equation.right equation.premises) initial equation.premises
        witnesses final →
      BindingsAdmitted language discipline equation.typeContext final →
      discipline.ScopeAdmitted (captureSitesOf equation.right equation.premises) equation.left final →
      DisciplinedEquation discipline source
        (applyBindingsScoped (captureSitesOf equation.right equation.premises) final 0 equation.left)
  /-- An equation with binders declaring its binding dependencies, read through the declaration. The scoped route checks scope
  but infers no sorts, so only the raw discipline admits it. -/
  | declared {equation : Equation} {orientation : ScopedEquationExecution.Orientation} {ambient : ℕ}
      {source target : Pattern} :
      discipline = .raw → equation ∈ language.equations → readsRaw equation = false →
      target ∈ ScopedEquationExecution.applyEquationAt language ambient equation orientation source →
      DisciplinedEquation discipline source target
  /-- A declared equation with premises, its premises witnessed over the closed captures; again only the raw
  discipline admits it. -/
  | premised {equation : Equation} {orientation : ScopedEquationExecution.Orientation} {ambient : ℕ}
      {witnesses : List Witness} {source target : Pattern} :
      discipline = .raw → equation ∈ language.equations → readsRaw equation = false → equation.premises ≠ [] →
      DeclaredPremised relEnv language equation orientation ambient witnesses source target →
      DisciplinedEquation discipline source target

/-- One generator under a discipline: a disciplined authored instance, or a derived collection law. -/
def DisciplinedGenerator (discipline : EquationDiscipline) (source target : Pattern) : Prop :=
  DisciplinedEquation relEnv language discipline source target ∨ DerivedInstance language source target

/-- One disciplined generator in a one-hole context. -/
inductive DisciplinedStep (discipline : EquationDiscipline) : Pattern → Pattern → Prop
  | inContext (context : OneHoleContext) {redex contractum : Pattern} :
      DisciplinedGenerator relEnv language discipline redex contractum →
      DisciplinedStep discipline (context.fill redex) (context.fill contractum)

/-- **Equivalence modulo the equations under a discipline.** -/
def DisciplinedEquivalent (discipline : EquationDiscipline) : Pattern → Pattern → Prop :=
  Relation.EqvGen (DisciplinedStep relEnv language discipline)

/-- **The reference relation modulo the equations under a discipline.** -/
def DisciplinedStepModulo (discipline : EquationDiscipline) (source target : Pattern) : Prop :=
  ∃ redex contractum, DisciplinedEquivalent relEnv language discipline source redex ∧
    Step relEnv language redex contractum ∧ DisciplinedEquivalent relEnv language discipline contractum target

variable {relEnv language}

/-! ## The disciplines among themselves -/

theorem DisciplinedEquation.mono {strict loose : EquationDiscipline} (order : strict.rank ≤ loose.rank)
    {source target : Pattern} (instance_ : DisciplinedEquation relEnv language strict source target) :
    DisciplinedEquation relEnv language loose source target := by
  cases instance_ with
  | forward member undeclared matched valid admitted scope =>
    exact .forward member undeclared matched valid (BindingsAdmitted.mono order admitted)
      (EquationDiscipline.ScopeAdmitted.mono order scope)
  | reverse member undeclared matched valid admitted scope =>
    exact .reverse member undeclared matched valid (BindingsAdmitted.mono order admitted)
      (EquationDiscipline.ScopeAdmitted.mono order scope)
  | declared raw member notRaw produced =>
    subst raw
    cases loose <;> first | exact .declared rfl member notRaw produced | exact absurd order (by decide)
  | premised raw member notRaw premised declaredPremised =>
    subst raw
    cases loose <;> first
      | exact .premised rfl member notRaw premised declaredPremised
      | exact absurd order (by decide)

theorem DisciplinedStep.mono {strict loose : EquationDiscipline} (order : strict.rank ≤ loose.rank)
    {source target : Pattern} (step : DisciplinedStep relEnv language strict source target) :
    DisciplinedStep relEnv language loose source target := by
  cases step with
  | inContext context generator => exact .inContext context (generator.imp (DisciplinedEquation.mono order) id)

/-- **A stricter discipline relates fewer terms.** -/
theorem DisciplinedEquivalent.mono {strict loose : EquationDiscipline} (order : strict.rank ≤ loose.rank)
    {source target : Pattern} (equivalent : DisciplinedEquivalent relEnv language strict source target) :
    DisciplinedEquivalent relEnv language loose source target :=
  Relation.EqvGen.mono (fun _ _ step => DisciplinedStep.mono order step) _ _ equivalent

/-! ## The raw discipline is the syntax theory -/

theorem disciplinedEquation_raw_iff {source target : Pattern} :
    DisciplinedEquation relEnv language .raw source target ↔ AuthoredEquation relEnv language source target := by
  constructor
  · intro instance_
    cases instance_ with
    | forward member undeclared matched valid _ _ => exact .forward member undeclared matched valid
    | reverse member undeclared matched valid _ _ => exact .reverse member undeclared matched valid
    | declared _ member notRaw produced => exact .declared member notRaw produced
    | premised _ member notRaw premised declaredPremised => exact .premised member notRaw premised declaredPremised
  · intro authored
    cases authored with
    | forward member undeclared matched valid => exact .forward member undeclared matched valid trivial trivial
    | reverse member undeclared matched valid => exact .reverse member undeclared matched valid trivial trivial
    | declared member notRaw produced => exact .declared rfl member notRaw produced
    | premised member notRaw premised declaredPremised => exact .premised rfl member notRaw premised declaredPremised

theorem disciplinedStep_raw_iff {source target : Pattern} :
    DisciplinedStep relEnv language .raw source target ↔ EquationStep relEnv language source target := by
  constructor
  · intro step
    cases step with
    | inContext context generator =>
      exact .inContext context (generator.imp disciplinedEquation_raw_iff.mp id)
  · intro step
    cases step with
    | inContext context generator =>
      exact .inContext context (generator.imp disciplinedEquation_raw_iff.mpr id)

theorem disciplinedEquivalent_raw_iff {source target : Pattern} :
    DisciplinedEquivalent relEnv language .raw source target ↔ Equivalent relEnv language source target :=
  ⟨fun equivalent => Relation.EqvGen.mono (fun _ _ step => disciplinedStep_raw_iff.mp step) _ _ equivalent,
    fun equivalent => Relation.EqvGen.mono (fun _ _ step => disciplinedStep_raw_iff.mpr step) _ _ equivalent⟩

/-- **Every disciplined equivalence is contained in the syntax theory.** -/
theorem DisciplinedEquivalent.toEquivalent {discipline : EquationDiscipline} {source target : Pattern}
    (equivalent : DisciplinedEquivalent relEnv language discipline source target) :
    Equivalent relEnv language source target :=
  disciplinedEquivalent_raw_iff.mp (equivalent.mono (by cases discipline <;> decide))

/-- **In an equation-free language every discipline is equality.** -/
theorem disciplinedEquivalent_iff_eq_of_isEquationFree (free : language.isEquationFree = true)
    {discipline : EquationDiscipline} {first second : Pattern} :
    DisciplinedEquivalent relEnv language discipline first second ↔ first = second :=
  ⟨fun equivalent => (equivalent_iff_eq_of_isEquationFree free).mp equivalent.toEquivalent,
    fun same => same ▸ Relation.EqvGen.refl _⟩

/-- **The closed discipline is the generated theory's sorted bindings.** -/
theorem bindingsAdmitted_closed_iff {language : LanguageDef} {typeContext : List (String × TypeExpr)}
    {bindings : Bindings} :
    BindingsAdmitted language .closed typeContext bindings ↔
      Mettapedia.GSLT.LanguageDef.EquationSemantics.SortedBindings language FreeTypeContext.empty []
        Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope.empty typeContext bindings :=
  Iff.rfl

/-- **The disciplines differ only on authored equations.** -/
theorem disciplinedStep_iff_of_equations_nil (none_ : language.equations = []) {first second : EquationDiscipline}
    {source target : Pattern} :
    DisciplinedStep relEnv language first source target ↔ DisciplinedStep relEnv language second source target := by
  have derived : ∀ {discipline : EquationDiscipline} {redex contractum : Pattern},
      DisciplinedGenerator relEnv language discipline redex contractum ↔ DerivedInstance language redex contractum := by
    intro discipline redex contractum
    refine ⟨fun generator => generator.elim (fun instance_ => ?_) id, Or.inr⟩
    cases instance_ with
    | forward member => rw [none_] at member; cases member
    | reverse member => rw [none_] at member; cases member
    | declared _ member _ => rw [none_] at member; cases member
    | premised _ member _ _ _ => rw [none_] at member; cases member
  constructor
  · rintro ⟨context, generator⟩
    exact .inContext context (derived.mpr (derived.mp generator))
  · rintro ⟨context, generator⟩
    exact .inContext context (derived.mpr (derived.mp generator))

/-! ## The typed interpretation -/

variable (language) in
/-- **A formed term** of a type in a context: an object term of that type meeting a formation condition, such as the
scope policy of a reflective language (`fun _ => True` for typing alone). -/
structure Formed (free : FreeTypeContext) (bound : List TypeExpr) (type : TypeExpr) (formed : Pattern → Prop)
    (term : Pattern) : Prop where
  object : isObjectPattern term = true
  typed : HasType language free bound term type
  formed : formed term

variable (relEnv language) in
/-- **A typed equation step**, the judgment `Γ ⊢ s ≡ t : T` for one instance: two formed terms of type `type` in the
context `(free, bound)`, related by one step of the discipline. -/
def TypedStep (discipline : EquationDiscipline) (free : FreeTypeContext) (bound : List TypeExpr) (type : TypeExpr)
    (formed : Pattern → Prop) (source target : Pattern) : Prop :=
  Formed language free bound type formed source ∧ Formed language free bound type formed target ∧
    DisciplinedStep relEnv language discipline source target

variable (relEnv language) in
/-- **Typed equivalence**: the judgment `Γ ⊢ s ≡ t : T`, through formed terms of that type. -/
def TypedEquivalent (discipline : EquationDiscipline) (free : FreeTypeContext) (bound : List TypeExpr)
    (type : TypeExpr) (formed : Pattern → Prop) : Pattern → Pattern → Prop :=
  Relation.EqvGen (TypedStep relEnv language discipline free bound type formed)

variable {discipline : EquationDiscipline} {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr}
  {formed : Pattern → Prop}

theorem TypedEquivalent.equivalence :
    Equivalence (TypedEquivalent relEnv language discipline free bound type formed) :=
  Relation.EqvGen.is_equivalence _

theorem TypedStep.symm {source target : Pattern}
    (step : TypedStep relEnv language discipline free bound type formed source target) :
    TypedEquivalent relEnv language discipline free bound type formed target source :=
  .symm _ _ (.rel _ _ step)

/-- **Typed equivalence is contained in the discipline it interprets.** -/
theorem TypedEquivalent.toDisciplined {source target : Pattern}
    (equivalent : TypedEquivalent relEnv language discipline free bound type formed source target) :
    DisciplinedEquivalent relEnv language discipline source target :=
  Relation.EqvGen.mono (fun _ _ step => step.2.2) _ _ equivalent

theorem TypedEquivalent.mono {strict loose : EquationDiscipline} (order : strict.rank ≤ loose.rank)
    {source target : Pattern} (equivalent : TypedEquivalent relEnv language strict free bound type formed source target) :
    TypedEquivalent relEnv language loose free bound type formed source target :=
  Relation.EqvGen.mono (fun _ _ step => ⟨step.1, step.2.1, step.2.2.mono order⟩) _ _ equivalent

/-- **A weaker formation condition relates more terms.** -/
theorem TypedEquivalent.weaken {weaker : Pattern → Prop} (implies : ∀ term, formed term → weaker term)
    {source target : Pattern} (equivalent : TypedEquivalent relEnv language discipline free bound type formed source target) :
    TypedEquivalent relEnv language discipline free bound type weaker source target :=
  Relation.EqvGen.mono (fun _ _ step => ⟨⟨step.1.object, step.1.typed, implies _ step.1.formed⟩,
    ⟨step.2.1.object, step.2.1.typed, implies _ step.2.1.formed⟩, step.2.2⟩) _ _ equivalent

/-- **The ends of a typed equivalence are equal or formed.** -/
theorem TypedEquivalent.ends {source target : Pattern}
    (equivalent : TypedEquivalent relEnv language discipline free bound type formed source target) :
    source = target ∨
      (Formed language free bound type formed source ∧ Formed language free bound type formed target) := by
  induction equivalent with
  | rel _ _ step => exact .inr ⟨step.1, step.2.1⟩
  | refl => exact .inl rfl
  | symm _ _ _ ih => exact ih.elim (fun same => .inl same.symm) (fun both => .inr ⟨both.2, both.1⟩)
  | trans _ _ _ _ _ first second =>
    rcases first with rfl | first
    · exact second
    · rcases second with rfl | second
      · exact .inr first
      · exact .inr ⟨first.1, second.2⟩

/-- A typed equivalence from a formed term ends at a formed term. -/
theorem TypedEquivalent.formed_right {source target : Pattern}
    (equivalent : TypedEquivalent relEnv language discipline free bound type formed source target)
    (sourceFormed : Formed language free bound type formed source) :
    Formed language free bound type formed target :=
  equivalent.ends.elim (fun same => same ▸ sourceFormed) (·.2)

/-- **Congruence**: a frame that takes formed terms to formed terms carries the judgment, from the binder context
and formation condition of its hole to its own. -/
theorem TypedEquivalent.fill (context : OneHoleContext) {innerBound : List TypeExpr} {innerType : TypeExpr}
    {innerFormed : Pattern → Prop}
    (frame : ∀ term, Formed language free innerBound innerType innerFormed term →
      Formed language free bound type formed (context.fill term))
    {source target : Pattern}
    (equivalent : TypedEquivalent relEnv language discipline free innerBound innerType innerFormed source target) :
    TypedEquivalent relEnv language discipline free bound type formed (context.fill source) (context.fill target) := by
  induction equivalent with
  | rel _ _ step =>
    obtain ⟨sourceFormed, targetFormed, inner⟩ := step
    refine .rel _ _ ⟨frame _ sourceFormed, frame _ targetFormed, ?_⟩
    cases inner with
    | inContext innerContext generator =>
      rw [← OneHoleContext.fill_comp, ← OneHoleContext.fill_comp]
      exact .inContext _ generator
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

/-- **A term of base type has no binder form**, so replacing it keeps every parameter representation an occurrence
requires. -/
theorem representationCompatible_of_base {free : FreeTypeContext} {bound : List TypeExpr} {source : Pattern}
    {sort : String} (typed : HasType language free bound source (.base sort)) (target : Pattern) :
    Mettapedia.GSLT.LanguageDef.WellSorted.RepresentationCompatible source target := by
  intro context parameter represented
  cases context with
  | hole =>
    cases parameter with
    | simple => trivial
    | abstractionNamed =>
      cases source <;> simp_all [Mettapedia.GSLT.LanguageDef.WellSorted.MatchesParameterRepresentation,
        OneHoleContext.fill]
      cases typed
    | multiAbstractionNamed =>
      cases source <;> simp_all [Mettapedia.GSLT.LanguageDef.WellSorted.MatchesParameterRepresentation,
        OneHoleContext.fill]
      cases typed
  | lambda binder _ =>
    cases binder <;> cases parameter <;>
      simp_all [Mettapedia.GSLT.LanguageDef.WellSorted.MatchesParameterRepresentation, OneHoleContext.fill]
  | multiLambda _ binders _ =>
    cases binders <;> cases parameter <;>
      simp_all [Mettapedia.GSLT.LanguageDef.WellSorted.MatchesParameterRepresentation, OneHoleContext.fill]
  | _ => cases parameter <;>
      simp_all [Mettapedia.GSLT.LanguageDef.WellSorted.MatchesParameterRepresentation, OneHoleContext.fill]

/-- **Congruence at a typed occurrence of base type**: a typed equivalence at the occurrence, in its binder context,
is one of the whole term, when the frame keeps the formation condition. -/
theorem TypedEquivalent.congr {context : OneHoleContext} {focusBound : List TypeExpr} {sort : String}
    {focusFormed : Pattern → Prop} {source target : Pattern}
    (selected : Mettapedia.GSLT.LanguageDef.WellSorted.TypedAt language free source context bound type focusBound
      (.base sort))
    (object : isObjectPattern (context.fill source) = true)
    (formedFrame : ∀ term, focusFormed term → formed (context.fill term))
    (equivalent : TypedEquivalent relEnv language discipline free focusBound (.base sort) focusFormed source target) :
    TypedEquivalent relEnv language discipline free bound type formed (context.fill source) (context.fill target) :=
  TypedEquivalent.fill context (fun term termFormed =>
    ⟨Mettapedia.GSLT.LanguageDef.BagNormalForm.isObjectPattern_fill_replace context object
        (fun _ => termFormed.object),
      selected.replace (representationCompatible_of_base selected.focus_typed term) termFormed.typed,
      formedFrame term termFormed.formed⟩) equivalent

/-! ## The sorted equation theory inside the reference relation

The sorted theory reads each orientation of an equation the ordinary matcher reads as a rule and fires it with the rule
applier, which lifts a value from its capture depth to its use depth. The reference relation's authored instances lift
the same way, reading the capture depths at every binding site of the matched side and the premises. On equations the
ordinary matcher reads, whose orientations' premises are aligned and whose premise outputs are used no deeper than they
are bound, the two read alike, binder motion included.

The sorted theory reads an equation with binders declaring its binding dependencies under its declaration: the
ordinary matcher matches the orientation's matched side, and the reduct instantiates each occurrence with the arguments
the declaration gives it (`ruleReduct?`). The reference relation reads it with the scoped matcher and instantiator, at
an ambient context. On a linear matched side, each occurrence is the binding occurrence of its metavariable, which the
typing against the declaration reads through a permutation of its capture binders, so the scoped matcher captures
there the contextual value of the ordinary match (`DeclaredInstantiation.matchRuleAt_of_matchPattern`), at an ambient
context holding the place and the support of the bindings. The typing binds every metavariable and rest of the
produced side, a rest to a closed collection of its own kind, so the scoped instantiation at those values is the
reduct. The scoped executor fires a declaration only when it is admitted. So on declared orientations with admitted
declarations and linear matched sides (`DeclaredEquationsRead`) a declared instance is a firing of the scoped executor
(`scopedFiring_of_declaredTyping`), every sorted instance is a reference instance, and the sorted theory is contained
in the reference one. -/

open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted hasType_collection_inversion
  restFree_of_isObjectPattern)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (admittedFor)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (firstOccurrence?_entry firstOccurrence?_of_linear occurrenceCapture
  occurrenceCapture_eq_contextualValue? contextualValue? bindingArguments? assignment lookup_assignment support
  reach_le_support declaredReduct? declaredReduct?_ambient matchRuleAt_of_matchPattern)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (AgreeOn literalBodyComparison matchRuleAt reduct?
  instantiateAt?_congr)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (instanceContext restNames RestsSpliced mem_of_ofList_eq_some)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping applyBindings_fvar_of_find)
open Mettapedia.GSLT.LanguageDef.DeclaredOccurrences (contextualValue?_permutation length_of_perm_range)
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement (firstOccurrence?_of_mem bound_of_sortedBindings)

/-- The two orientations of an equation. -/
theorem forall_orientation {property : Orientation → Prop} :
    (∀ orientation, property orientation) ↔ property .forward ∧ property .reverse :=
  ⟨fun all => ⟨all _, all _⟩, fun both orientation => by cases orientation <;> simp [both.1, both.2]⟩

/-- **Equations whose orientations the ordinary matcher reads are aligned rules**: each orientation of an equation
read by the ordinary matcher, read as a rule, is interpreted alike by the reference relation and by the least
contextual relation (`ruleAligned`). Unlike `EquationsAligned`, an orientation may lift a matched value across a
binder. -/
def OrientationsAligned (language : LanguageDef) : Prop :=
  ∀ equation ∈ language.equations, readsRaw equation = true → ∀ orientation,
    ruleAligned (orientedRule equation orientation) = true

/-- `OrientationsAligned` is decided equation by equation, in both orientations. -/
theorem orientationsAligned_iff {language : LanguageDef} :
    OrientationsAligned language ↔
      language.equations.all (fun equation => !readsRaw equation ||
        [Orientation.forward, .reverse].all fun orientation => ruleAligned (orientedRule equation orientation)) =
        true := by
  simp only [OrientationsAligned, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine forall₂_congr fun equation _ => ?_
  rw [forall_orientation]
  cases readsRaw equation <;> simp

instance : DecidablePred OrientationsAligned := fun _ => decidable_of_iff _ orientationsAligned_iff.symm

/-- **Declared equations the reference relation reads as the sorted theory does**: every orientation of an equation
with binders declaring its binding dependencies has an admitted declaration and a linear matched side. -/
def DeclaredEquationsRead (language : LanguageDef) : Prop :=
  ∀ equation ∈ language.equations, readsRaw equation = false → ∀ orientation spec,
    (orientedRule equation orientation).bindings = some spec →
      admittedFor (orientedRule equation orientation) spec = true ∧
        (orientedRule equation orientation).left.freeFvarNames.Nodup

/-- `DeclaredEquationsRead` is decided equation by equation, in both orientations. -/
theorem declaredEquationsRead_iff {language : LanguageDef} :
    DeclaredEquationsRead language ↔
      language.equations.all (fun equation => readsRaw equation ||
        [Orientation.forward, .reverse].all fun orientation =>
          (orientedRule equation orientation).bindings.all fun spec =>
            admittedFor (orientedRule equation orientation) spec &&
              decide (orientedRule equation orientation).left.freeFvarNames.Nodup) = true := by
  simp only [DeclaredEquationsRead, List.all_eq_true, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Option.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine forall₂_congr fun equation _ => ?_
  rw [forall_orientation]
  cases readsRaw equation <;> simp

instance : DecidablePred DeclaredEquationsRead := fun _ => decidable_of_iff _ declaredEquationsRead_iff.symm

/-- A name some entry binds is found at its first entry. -/
theorem find?_of_mem {bindings : Bindings} {name : String} {value : Pattern} (member : (name, value) ∈ bindings) :
    ∃ found, bindings.find? (·.1 == name) = some (name, found) := by
  cases findIs : bindings.find? (·.1 == name) with
  | none => exact absurd (List.find?_eq_none.mp findIs _ member) (by simp)
  | some pair =>
      obtain ⟨key, found⟩ := pair
      have keyIs : key = name := by simpa using List.find?_some findIs
      subst keyIs
      exact ⟨found, rfl⟩

/-- **A declared reading of a premise-free rule is a firing of the scoped executor**: on an ordinary match of a linear
matched side against an object term of a place, at values that are object terms of their sorts in their scopes and
rests spliced, the reduct of a rule typed against an admitted declaration is one the scoped matcher and instantiator
give, in an ambient context holding the binders of the place and the support of the bindings. -/
theorem scopedFiring_of_declaredTyping {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} {bound : List TypeExpr} {source target : Pattern} {bindings : Bindings}
    (premiseFree : rule.premises = []) (declared : rule.bindings = some spec) (admitted : admittedFor rule spec = true)
    (linear : rule.left.freeFvarNames.Nodup)
    (object : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
    (matched : bindings ∈ matchPattern rule.left source) (typed : DeclaredTyping language rule spec scope type)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope (instanceContext rule) bindings)
    (spliced : RestsSpliced rule.right bindings) (reduct : ruleReduct? rule bindings = some target) :
    ∃ ambient captured, source.isWellScopedAt ambient = true ∧ target.isWellScopedAt ambient = true ∧
      captured ∈ matchRuleAt rule spec ambient source ∧ reduct? rule spec ambient captured = some target := by
  obtain ⟨ambient, boundFits, supportFits⟩ : ∃ ambient,
      bound.length ≤ ambient ∧ support (captureSites rule) bindings ≤ ambient :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  -- A bound value reaches no further past its capture binders than the ambient context.
  have fits : ∀ {name : String} {value : Pattern}, bindings.lookup name = some value →
      value.looseBVarRange - (captureDepth name 0 (captureSites rule)).getD 0 ≤ ambient := by
    intro name value found
    simp only [Bindings.lookup, Option.map_eq_some_iff] at found
    obtain ⟨⟨key, value'⟩, findIs, rfl⟩ := found
    have keyIs : key = name := by simpa using List.find?_some findIs
    subst keyIs
    exact le_trans (reach_le_support (List.mem_of_find?_eq_some findIs)) supportFits
  -- Every occurrence of the linear matched side is a binding occurrence, typed against the declaration, so the
  -- scoped matcher captures there the contextual value of the binding.
  have reads : ∀ entry ∈ spineOccurrences (fun _ => 0) .left [] 0 rule.left, ∀ value,
      bindings.lookup entry.occurrence.name = some value →
        occurrenceCapture rule spec ambient .left entry value =
            contextualValue? rule spec (captureSites rule) ambient entry.occurrence.name value ∧
          (contextualValue? rule spec (captureSites rule) ambient entry.occurrence.name value).isSome := by
    intro entry inside value found
    obtain ⟨first, captured⟩ := firstOccurrence?_of_linear linear inside
    have sitesCaptured : captureDepth entry.occurrence.name 0 (captureSites rule) = some entry.depth := by
      rw [captureSites, captureDepth_captureSitesOf first, captured]
    have reach := fits found
    rw [sitesCaptured, Option.getD_some] at reach
    refine ⟨occurrenceCapture_eq_contextualValue? first sitesCaptured reach, ?_⟩
    have binding := typed.binding _ _ first
    have depthIs : entry.depth = (scope entry.occurrence.name).length := by
      have bindingCaptured := binding.captured
      rw [captured] at bindingCaptured
      exact Option.some.inj bindingCaptured
    obtain ⟨dependencies, indices, declaredDependencies, bindingArgs, permutation, argumentsTyped⟩ := binding.spine
    have arity : dependencies.length = (scope entry.occurrence.name).length := by
      rw [← argumentsTyped.length_eq, List.length_map, length_of_perm_range permutation]
    have atBinding : bindingArguments? rule spec (scope entry.occurrence.name).length entry.occurrence.name =
        some (indices.map .bvar) := by
      simp only [bindingArguments?, first, bindingArgs]
    rw [depthIs] at sitesCaptured reach
    rw [contextualValue?_permutation (by rw [sitesCaptured, Option.getD_some]) declaredDependencies atBinding
      permutation arity reach]
    rfl
  obtain ⟨captured, capturedIn, lookups, -⟩ := matchRuleAt_of_matchPattern (compare := literalBodyComparison)
    (spec := spec) (ambient := ambient) matched linear (restFree_of_isObjectPattern object.2.2.1)
    fun entry inside value found => by
      rw [(reads entry inside value found).1]
      exact (reads entry inside value found).2
  -- A metavariable of the produced side is one of the instances, so the sorted bindings bind it.
  have produced : ∀ entry ∈ spineOccurrences (captureOf rule) .right [] 0 rule.right, ∃ sort found,
      (entry.occurrence.name, sort) ∈ instanceContext rule ∧
        bindings.find? (·.1 == entry.occurrence.name) = some (entry.occurrence.name, found) ∧
        ∀ kind, entry.restKind = some kind →
          entry.occurrence.name ∈ restNames rule.right ∧ ∃ elementType, sort = .collection kind elementType := by
    intro entry inside
    obtain ⟨sort, declaredSort, rest⟩ := typed.right.occurrence_declared (captureOf rule) .right [] 0 entry inside
    have member := mem_of_ofList_eq_some declaredSort
    obtain ⟨value, valueIn⟩ := bound_of_sortedBindings sorted _ member
    obtain ⟨found, findIs⟩ := find?_of_mem valueIn
    exact ⟨sort, found, member, findIs, rest⟩
  -- The scoped match agrees with the declared reading on the produced side.
  have agree : AgreeOn captured (assignment rule spec (captureSites rule) ambient bindings)
      rule.right.freeFvarNames := by
    intro name inRight
    obtain ⟨path, found⟩ := firstOccurrence?_of_mem name rule.right inRight
    obtain ⟨entry, inside, named, -, -⟩ := firstOccurrence?_entry (captureOf rule) .right name [] 0 rule.right found
    obtain ⟨sort, value, member, findIs, -⟩ := produced entry inside
    rw [named] at member findIs
    obtain ⟨leftPath, leftFirst⟩ := typed.bound _ member
    obtain ⟨leftEntry, leftInside, leftNamed, -, -⟩ :=
      firstOccurrence?_entry (fun _ => 0) .left name [] 0 rule.left leftFirst
    have lookupIs : bindings.lookup leftEntry.occurrence.name = some value := by
      simp [Bindings.lookup, leftNamed, findIs]
    have here := lookups leftEntry leftInside value lookupIs
    rw [(reads leftEntry leftInside value lookupIs).1, leftNamed] at here
    rw [here, lookup_assignment, findIs, Option.bind_some]
  -- The produced side's occurrences are bound, a rest to a closed collection of its kind.
  have covers : CoverRight rule bindings := by
    intro entry inside
    obtain ⟨sort, value, member, findIs, rest⟩ := produced entry inside
    refine ⟨value, by simp [Bindings.lookup, findIs], fun kind restIs => ?_⟩
    obtain ⟨restName, elementType, rfl⟩ := rest kind restIs
    obtain ⟨actual, values, splicedIs⟩ := spliced _ restName
    rw [applyBindings_fvar_of_find findIs] at splicedIs
    subst splicedIs
    have valueSorted := sorted _ _ member
    rw [applyBindings_fvar_of_find findIs] at valueSorted
    rcases hasType_collection_inversion valueSorted.1 with ⟨_, sameType, _⟩ | ⟨_, _, _, _, _, wrongType, _⟩
    · cases sameType
      exact ⟨values, rfl⟩
    · cases wrongType
  refine ⟨ambient, captured, ScopedPattern.isWellScopedAt_mono object.2.2.2 boundFits,
    ScopedPattern.isWellScopedAt_mono (typed.reduct_wellSorted premiseFree declared sorted spliced reduct).2.2.2
      boundFits, capturedIn, ?_⟩
  have sameReduct : reduct? rule spec ambient captured =
      declaredReduct? rule spec (captureSites rule) ambient bindings := by
    unfold declaredReduct? reduct?
    exact instantiateAt?_congr rule spec ambient .right [] 0 _ _ rule.right agree
  rw [sameReduct, declaredReduct?_ambient admitted supportFits]
  cases byCapture : readsByCapture rule with
  | false => rw [← ruleReduct?_of_declared declared byCapture]; exact reduct
  | true =>
      rw [declaredReduct?_of_readsByCapture declared byCapture covers, ← ruleReduct?_of_readsByCapture byCapture]
      exact reduct

open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstance SortedEquationInstanceAt
  SortedEquationGenerator SortedEquationContextStep SortedEquationEquiv derivedInstance_of_sorted)

variable {relEnv : RelationEnv} {language : LanguageDef}

/-- **A sorted equation instance is a reference instance**, on an aligned language whose orientations read by the
ordinary matcher are aligned rules and whose declared orientations have admitted declarations and linear matched
sides. An instance read by the ordinary matcher has premise witnesses at the orientation's binding sites, and the
reference instantiation, which lifts each value from its capture depth, is the rule applier's. A declared instance is
a firing of the scoped executor, at an ambient context holding its place and the support of its bindings. -/
theorem authoredEquation_of_sortedEquationInstance (profile : ReferenceProfile language)
    (aligned : OrientationsAligned language) (read : DeclaredEquationsRead language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (sorted : SortedEquationInstance (ContextualStep.engineBasePremises relEnv) language bound type source target) :
    AuthoredEquation relEnv language source target := by
  obtain ⟨fuel, instance'⟩ := sorted
  cases instance' with
  | @oriented equation orientation _ _ _ _ final member raw _ matched premises _ _ _ applied =>
      have ruleIs := aligned equation member raw orientation
      have instantiated := instantiate_right language final ruleIs
      rw [applied] at instantiated
      have premisesAligned := (ruleAligned_parts ruleIs).2.1
      cases orientation with
      | forward =>
          obtain ⟨witnesses, valid⟩ := premisesValid_of_premisesAt relEnv language profile premisesAligned premises
          rw [← instantiated]
          exact .forward member raw matched valid
      | reverse =>
          obtain ⟨witnesses, valid⟩ := premisesValid_of_premisesAt relEnv language profile premisesAligned premises
          rw [← instantiated]
          exact .reverse member raw matched valid
  | declared member notRaw premiseFree declared object matched typed sortedBindings spliced reduct =>
      obtain ⟨admitted, linear⟩ := read _ member notRaw _ _ declared
      obtain ⟨ambient, captured, sourceScoped, targetScoped, capturedIn, applied⟩ :=
        scopedFiring_of_declaredTyping (by rw [ScopedEquationExecution.orientedRule_premises]; exact premiseFree)
          declared admitted linear object matched typed sortedBindings spliced reduct
      exact .declared member notRaw ((ScopedEquationExecution.mem_applyEquationAt_iff language ambient _ _ source
        target).mpr ⟨premiseFree, sourceScoped, targetScoped, _, captured, declared, admitted, capturedIn, applied⟩)

/-- **A sorted generator is a reference generator**, declared equations included. -/
theorem generator_of_sortedEquationGenerator (profile : ReferenceProfile language)
    (aligned : OrientationsAligned language) (read : DeclaredEquationsRead language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (generator : SortedEquationGenerator (ContextualStep.engineBasePremises relEnv) language bound type source target) :
    Generator relEnv language source target :=
  generator.imp (authoredEquation_of_sortedEquationInstance profile aligned read) derivedInstance_of_sorted

/-- **A typed-place sorted step is a reference equation step**, declared equations included. -/
theorem equationStep_of_sortedEquationContextStep (profile : ReferenceProfile language)
    (aligned : OrientationsAligned language) (read : DeclaredEquationsRead language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedEquationContextStep (ContextualStep.engineBasePremises relEnv) language bound type source target) :
    EquationStep relEnv language source target := by
  cases step with
  | inContext context _ _ generator =>
      exact .inContext context (generator_of_sortedEquationGenerator profile aligned read generator)

/-- **The sorted theory of closed terms is contained in the reference equivalence**, binder motion and declared
equations included. -/
theorem equivalent_of_sortedEquationEquiv (profile : ReferenceProfile language)
    (aligned : OrientationsAligned language) (read : DeclaredEquationsRead language)
    {left right : Pattern}
    (equivalent : SortedEquationEquiv (ContextualStep.engineBasePremises relEnv) language left right) :
    Equivalent relEnv language left right := by
  induction equivalent with
  | rel _ _ step =>
      obtain ⟨_, step⟩ := step
      exact Relation.EqvGen.rel _ _ (equationStep_of_sortedEquationContextStep profile aligned read step)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ inductionHypothesis => exact Relation.EqvGen.symm _ _ inductionHypothesis
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
