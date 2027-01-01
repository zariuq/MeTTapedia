module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching
public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance
public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
public import Mettapedia.GSLT.LanguageDef.WellSortedOccurrenceReplacement
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping

/-!
# Equation disciplines of the reference relation

An authored equation declares, in its type context, the sort each schema variable ranges over. The reference
relation's equations (`ReferenceStep.AuthoredEquation`) match a side of the equation with the ordinary pattern matcher
and do not read that context, so a variable declared to be a name may be bound to a process. That is the **syntax
theory** of the equations. A value may use the binders the matched side captured it under, and an orientation that uses
it outside one of them is not read (`readsOriented`): the η-law `Lam (λx. App F x) = F` relates `F` to its expansion,
where `x` does not occur in `F`. The disciplines below read the context, each in its own way, and live beside it:

- `raw`: every binding is admitted; the syntax theory (`disciplinedEquation_raw_iff`);
- `sorted`: each declared variable is bound to a pattern of its declared type in some context, as the derived
  collection laws already require of their elements. A variable occurring under a binder of the term may still be
  bound to that binder's variable;
- `closed`: each declared variable is bound to a closed object term of its declared type.

A closed binding is sorted, and a sorted binding is admitted raw (`BindingsAdmitted.mono`), so the disciplined
equivalences are contained in one another (`DisciplinedEquivalent.mono`, `DisciplinedEquivalent.toEquivalent`). In an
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
binders declaring its binding dependencies under its declaration, matched through the declaration
(`ReferenceStep.matchRule`), so that repeated metavariables are compared by the value they read. Its instances are
reference instances (`authoredEquation_of_sortedEquationInstance`) on an aligned language whose orientations read by
the ordinary matcher are aligned rules (`OrientationsAligned`) and whose declared orientations have admitted
declarations (`DeclaredEquationsRead`): a declared instance is then a firing of the scoped executor, whose matcher
captures at each occurrence the contextual value of the reference match's binding, at an ambient context holding the
place and the support of the bindings (`scopedFiring_of_declaredTyping`). Its theory of closed terms is contained in
the reference equivalence (`equivalent_of_sortedEquationEquiv`), declared equations included.
-/


@[expose] public section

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

end Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec


namespace Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (instanceContext restNames restNamesList)

mutual
/-- **Every occurrence of a produced side typed against its declaration is of a metavariable of the rule's
instances**, and a rest is a rest of the side, declared at a collection type of its own kind. -/
theorem DeclaredHasType.occurrence_declared {language : LanguageDef.Source} {rule : RewriteRule} {spec : RuleBindingSpec}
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
theorem DeclaredArgumentsHaveTypes.occurrence_declared {language : LanguageDef.Source} {rule : RewriteRule}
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
theorem DeclaredElementsHaveType.occurrence_declared {language : LanguageDef.Source} {rule : RewriteRule}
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
  /-- Each declared variable is bound to a closed object of its declared type. -/
  | closed
  deriving DecidableEq, Repr

/-- The inclusion order of the disciplines: closed, then sorted, then raw. -/
def EquationDiscipline.rank : EquationDiscipline → ℕ
  | .closed => 0
  | .sorted => 1
  | .raw => 2

/-- **The bindings a discipline admits** for an equation's type context. -/
def BindingsAdmitted (language : LanguageDef.Source) : EquationDiscipline → List (String × TypeExpr) → Bindings → Prop
  | .raw, _, _ => True
  | .sorted, typeContext, bindings => ∀ name type, (name, type) ∈ typeContext →
      ∃ free bound, HasType language free bound (applyBindings bindings (.fvar name)) type
  | .closed, typeContext, bindings =>
      Mettapedia.GSLT.LanguageDef.EquationSemantics.SortedBindings language FreeTypeContext.empty []
        Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope.empty typeContext bindings

/-- **A stricter discipline admits fewer bindings.** -/
theorem BindingsAdmitted.mono {language : LanguageDef.Source} :
    ∀ {strict loose : EquationDiscipline}, strict.rank ≤ loose.rank →
      ∀ {typeContext : List (String × TypeExpr)} {bindings : Bindings},
        BindingsAdmitted language strict typeContext bindings → BindingsAdmitted language loose typeContext bindings
  | _, .raw, _, _, _, _ => trivial
  | .raw, .sorted, order, _, _, _ => absurd order (by decide)
  | .sorted, .sorted, _, _, _, admitted => admitted
  | .closed, .sorted, _, _, _, admitted => fun name type member =>
    ⟨FreeTypeContext.empty, [], (admitted name type member).1⟩
  | .raw, .closed, order, _, _, _ => absurd order (by decide)
  | .sorted, .closed, order, _, _, _ => absurd order (by decide)
  | .closed, .closed, _, _, _, admitted => admitted

variable (relEnv : RelationEnv) (language : LanguageDef.Source)

/-- **A disciplined equation instance**: an authored instance whose bindings the discipline admits. -/
inductive DisciplinedEquation (discipline : EquationDiscipline) : Pattern → Pattern → Prop
  | forward {equation : Equation} {source : Pattern} {initial final : Bindings} {witnesses : List Witness} :
      equation ∈ language.equations → readsOriented equation .forward = true →
      initial ∈ matchPattern equation.left source →
      Fixed.PremisesValid relEnv language (captureSitesOf equation.left equation.premises) initial equation.premises
        witnesses final →
      BindingsAdmitted language discipline equation.typeContext final →
      DisciplinedEquation discipline source
        (applyBindingsScoped (captureSitesOf equation.left equation.premises) final 0 equation.right)
  | reverse {equation : Equation} {source : Pattern} {initial final : Bindings} {witnesses : List Witness} :
      equation ∈ language.equations → readsOriented equation .reverse = true →
      initial ∈ matchPattern equation.right source →
      Fixed.PremisesValid relEnv language (captureSitesOf equation.right equation.premises) initial equation.premises
        witnesses final →
      BindingsAdmitted language discipline equation.typeContext final →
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
    Fixed.Step relEnv language redex contractum ∧ DisciplinedEquivalent relEnv language discipline contractum target

variable {relEnv language}

/-! ## The disciplines among themselves -/

theorem DisciplinedEquation.mono {strict loose : EquationDiscipline} (order : strict.rank ≤ loose.rank)
    {source target : Pattern} (instance_ : DisciplinedEquation relEnv language strict source target) :
    DisciplinedEquation relEnv language loose source target := by
  cases instance_ with
  | forward member read matched valid admitted =>
    exact .forward member read matched valid (BindingsAdmitted.mono order admitted)
  | reverse member read matched valid admitted =>
    exact .reverse member read matched valid (BindingsAdmitted.mono order admitted)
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
    | forward member read matched valid _ => exact .forward member read matched valid
    | reverse member read matched valid _ => exact .reverse member read matched valid
    | declared _ member notRaw produced => exact .declared member notRaw produced
    | premised _ member notRaw premised declaredPremised => exact .premised member notRaw premised declaredPremised
  · intro authored
    cases authored with
    | forward member read matched valid => exact .forward member read matched valid trivial
    | reverse member read matched valid => exact .reverse member read matched valid trivial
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
    DisciplinedEquivalent relEnv language .raw source target ↔ OnePass.Equivalent relEnv language source target :=
  ⟨fun equivalent => Relation.EqvGen.mono (fun _ _ step => disciplinedStep_raw_iff.mp step) _ _ equivalent,
    fun equivalent => Relation.EqvGen.mono (fun _ _ step => disciplinedStep_raw_iff.mpr step) _ _ equivalent⟩

/-- **Every disciplined equivalence is contained in the syntax theory.** -/
theorem DisciplinedEquivalent.toEquivalent {discipline : EquationDiscipline} {source target : Pattern}
    (equivalent : DisciplinedEquivalent relEnv language discipline source target) :
    OnePass.Equivalent relEnv language source target :=
  disciplinedEquivalent_raw_iff.mp (equivalent.mono (by cases discipline <;> decide))

/-- **In an equation-free language every discipline is equality.** -/
theorem disciplinedEquivalent_iff_eq_of_isEquationFree (free : language.isEquationFree = true)
    {discipline : EquationDiscipline} {first second : Pattern} :
    DisciplinedEquivalent relEnv language discipline first second ↔ first = second :=
  ⟨fun equivalent => (equivalent_iff_eq_of_isEquationFree free).mp equivalent.toEquivalent,
    fun same => same ▸ Relation.EqvGen.refl _⟩

/-- **The closed discipline is the generated theory's sorted bindings.** -/
theorem bindingsAdmitted_closed_iff {language : LanguageDef.Source} {typeContext : List (String × TypeExpr)}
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
an ambient context. Both read the matched side through the declaration: the sorted theory's match is the orientation's
reference match (`ReferenceStep.matchRule`), which binds each metavariable to the value its occurrences read, and the
scoped matcher captures there, at every occurrence, the contextual value of that binding
(`DeclaredInstantiation.matchRuleAt_of_matchRule`), at an ambient context holding the place and the support of the
bindings. The typing binds every metavariable and rest of the produced side, a rest to a closed collection of its own
kind, so the scoped instantiation at those values is the reduct. The scoped executor fires a declaration only when it
is admitted. So on declared orientations with admitted declarations (`DeclaredEquationsRead`) a declared instance is a
firing of the scoped executor (`scopedFiring_of_declaredTyping`), repeated metavariables included, every sorted
instance is a reference instance, and the sorted theory is contained in the reference one. -/

open Mettapedia.GSLT.LanguageDef.WellSorted (OpenPatternWellSorted hasType_collection_inversion
  restFree_of_isObjectPattern)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (admittedFor)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (contextualValue? assignment lookup_assignment support
  reach_le_support declaredReduct? declaredReduct?_ambient matchRuleAt_of_matchRule)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (AgreeOn literalBodyComparison matchRuleAt reduct?
  instantiateAt?_congr)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (instanceContext restNames RestsSpliced mem_of_ofList_eq_some)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping applyBindings_fvar_of_find)
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement (firstOccurrence?_of_mem bound_of_sortedBindings)

/-- The two orientations of an equation. -/
theorem forall_orientation {property : Orientation → Prop} :
    (∀ orientation, property orientation) ↔ property .forward ∧ property .reverse :=
  ⟨fun all => ⟨all _, all _⟩, fun both orientation => by cases orientation <;> simp [both.1, both.2]⟩

/-- **Equations whose typed orientations the ordinary matcher reads are aligned rules**: each orientation of an
equation read by the ordinary matcher that is typed at some scope and type, read as a rule, is interpreted alike by the
reference relation and by the least contextual relation (`ruleAligned`). An orientation typed nowhere, as one that moves
a value out from under its capture binders is, has no sorted instance, so its alignment is not asked. Unlike
`EquationsAligned`, an orientation may lift a matched value across a binder. -/
def OrientationsAligned (language : LanguageDef.Source) : Prop :=
  ∀ equation ∈ language.equations, readsRaw equation = true → ∀ orientation scope type,
    Mettapedia.GSLT.LanguageDef.SortedRewriting.RuleTyping language (orientedRule equation orientation) scope type →
      ruleAligned (orientedRule equation orientation) = true

/-- **A decided sufficient condition for `OrientationsAligned`**: each orientation of an equation the ordinary matcher
reads is aligned, or is premise-free and uses a value under fewer binders than it was captured under, which no typing
allows (`RuleTyping.keepsCaptures`). -/
def orientationsAlignedCheck (language : LanguageDef.Source) : Bool :=
  language.equations.all fun equation => !readsRaw equation ||
    [Orientation.forward, .reverse].all fun orientation =>
      ruleAligned (orientedRule equation orientation) ||
        ((orientedRule equation orientation).premises.isEmpty &&
          !keepsCaptures (captureSites (orientedRule equation orientation)) (orientedRule equation orientation).right)

/-- The check is sound. -/
theorem orientationsAligned_of_check {language : LanguageDef.Source} (checked : orientationsAlignedCheck language = true) :
    OrientationsAligned language := by
  intro equation member raw orientation scope type typed
  simp only [orientationsAlignedCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    List.isEmpty_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at checked
  rcases checked equation member with notRaw | both
  · rw [raw] at notRaw
    cases notRaw
  · have pick : ruleAligned (orientedRule equation orientation) = true ∨
        ((orientedRule equation orientation).premises = [] ∧
          keepsCaptures (captureSites (orientedRule equation orientation))
            (orientedRule equation orientation).right = false) := by
      cases orientation
      · exact both.1
      · exact both.2
    rcases pick with aligned | ⟨quiet, moves⟩
    · exact aligned
    · rw [typed.keepsCaptures quiet] at moves
      cases moves

/-- **Declared equations the reference relation reads as the sorted theory does**: every orientation of an equation
with binders declaring its binding dependencies has an admitted declaration. -/
def DeclaredEquationsRead (language : LanguageDef.Source) : Prop :=
  ∀ equation ∈ language.equations, readsRaw equation = false → ∀ orientation spec,
    (orientedRule equation orientation).bindings = some spec →
      admittedFor (orientedRule equation orientation) spec = true

/-- `DeclaredEquationsRead` is decided equation by equation, in both orientations. -/
theorem declaredEquationsRead_iff {language : LanguageDef.Source} :
    DeclaredEquationsRead language ↔
      language.equations.all (fun equation => readsRaw equation ||
        [Orientation.forward, .reverse].all fun orientation =>
          (orientedRule equation orientation).bindings.all fun spec =>
            admittedFor (orientedRule equation orientation) spec) = true := by
  simp only [DeclaredEquationsRead, List.all_eq_true, Bool.or_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Option.all_eq_true]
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

/-- **Sorted bindings whose rests splice cover the produced side of a declared rule**: each metavariable occurring
there is bound, and each rest to a closed collection of its own kind. -/
theorem coverRight_of_declaredTyping {language : LanguageDef.Source} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} {bound : List TypeExpr} {bindings : Bindings}
    (typed : DeclaredTyping language rule spec scope type)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope (instanceContext rule) bindings)
    (spliced : RestsSpliced rule.right bindings) : CoverRight rule bindings := by
  intro entry inside
  obtain ⟨sort, declaredSort, rest⟩ := typed.right.occurrence_declared (captureOf rule) .right [] 0 entry inside
  have member := mem_of_ofList_eq_some declaredSort
  obtain ⟨value, valueIn⟩ := bound_of_sortedBindings sorted _ member
  obtain ⟨found, findIs⟩ := find?_of_mem valueIn
  refine ⟨found, by simp [Bindings.lookup, findIs], fun kind restIs => ?_⟩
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

/-- **A declared reading of a premise-free rule is a firing of the scoped executor**: on a reference match of the
matched side against an object term of a place, repeated metavariables included, at values that are object terms of
their sorts in their scopes and rests spliced, the reduct of a rule typed against an admitted declaration is one the
scoped matcher and instantiator give, in an ambient context holding the binders of the place and the support of the
bindings. -/
theorem scopedFiring_of_declaredTyping {language : LanguageDef.Source} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} {bound : List TypeExpr} {source target : Pattern} {bindings : Bindings}
    (premiseFree : rule.premises = []) (declared : rule.bindings = some spec) (admitted : admittedFor rule spec = true)
    (object : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
    (matched : bindings ∈ matchRule rule source) (typed : DeclaredTyping language rule spec scope type)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope (instanceContext rule) bindings)
    (spliced : RestsSpliced rule.right bindings) (reduct : ruleReduct? rule bindings = some target) :
    ∃ ambient captured, source.isWellScopedAt ambient = true ∧ target.isWellScopedAt ambient = true ∧
      captured ∈ matchRuleAt rule spec ambient source ∧ reduct? rule spec ambient captured = some target := by
  obtain ⟨ambient, boundFits, supportFits⟩ : ∃ ambient,
      bound.length ≤ ambient ∧ support (captureSites rule) bindings ≤ ambient :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have sourceFits : source.isWellScopedAt ambient = true := ScopedPattern.isWellScopedAt_mono object.2.2.2 boundFits
  -- The scoped matcher captures, at every occurrence, the contextual value of the reference match's binding.
  obtain ⟨captured, capturedIn, lookups⟩ :=
    matchRuleAt_of_matchRule declared matched (restFree_of_isObjectPattern object.2.2.1) sourceFits
  -- A premise-free rule binds its metavariables where its left side does.
  have sitesAlike : ∀ name, captureDepth name 0 (captureSites rule) = captureDepth name 0 rule.left := by
    intro name
    simp only [captureSites, captureSitesOf, premiseFree, List.foldl_nil, captureDepth, captureDepthList]
    cases captureDepth name 0 rule.left <;> rfl
  have agree : AgreeOn captured (assignment rule spec (captureSites rule) ambient bindings)
      rule.right.freeFvarNames := by
    intro name _
    rw [lookups name, lookup_assignment]
    simp only [Bindings.lookup]
    cases bindings.find? (·.1 == name) with
    | none => rfl
    | some entry => simp only [Option.map_some, Option.bind_some, contextualValue?, sitesAlike]
  refine ⟨ambient, captured, sourceFits,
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
      rw [declaredReduct?_of_readsByCapture declared byCapture (coverRight_of_declaredTyping typed sorted spliced),
        ← ruleReduct?_of_readsByCapture byCapture]
      exact reduct

open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstance SortedEquationInstanceAt
  SortedEquationGenerator SortedEquationContextStep SortedEquationEquiv derivedInstance_of_sorted)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RuleTyping weakeningContext_of_ruleUseContext weakeningContext_eq_some)

/-- **An orientation typed as a rule is read**, when the ordinary matcher reads its equation and its matched side reads
by capture: the produced side is typed where the binders extend each metavariable's scope, so it uses every value under
at least its capture binders. -/
theorem readsOriented_of_ruleTyping {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {scope : BinderScope} {type : TypeExpr} (raw : readsRaw equation = true)
    (byCapture : leftByCapture (orientedRule equation orientation) = true)
    (typed : RuleTyping language (orientedRule equation orientation) scope type) :
    readsOriented equation orientation = true := by
  have left : leftByCapture { orientedRule equation orientation with bindings := none } = true := by
    simp only [leftByCapture, List.all_eq_true, Bool.and_eq_true, Bool.and_true] at byCapture ⊢
    exact fun entry inside => (byCapture entry inside).1
  have uses : keepsCaptures (orientedRule equation orientation).left (orientedRule equation orientation).right =
      true := by
    simp only [keepsCaptures, List.all_eq_true, Option.all_eq_true, decide_eq_true_eq]
    intro entry inside captured found
    obtain ⟨binders, sort, length, lookup⟩ :=
      Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.ScopedHasType.occurrence_answered _ .right
        (typed.right.mono weakeningContext_of_ruleUseContext) [] entry inside
    obtain ⟨suffix, -⟩ := weakeningContext_eq_some lookup
    have depthIs := Mettapedia.GSLT.LanguageDef.CaptureScope.RuleTyping.captureDepth_left_eq typed
      (Option.isSome_iff_exists.mpr ⟨_, found⟩)
    rw [found, Option.some.injEq] at depthIs
    rw [depthIs, ← length]
    exact suffix.length_le
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨raw, left⟩, uses⟩

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

/-- **A sorted equation instance is a reference instance**, on an aligned language whose orientations read by the
ordinary matcher are aligned rules and whose declared orientations have admitted declarations. An instance read by the ordinary matcher has premise witnesses at the orientation's binding sites, and the
reference instantiation, which lifts each value from its capture depth, is the rule applier's. A declared instance is
a firing of the scoped executor, at an ambient context holding its place and the support of its bindings. -/
theorem authoredEquation_of_sortedEquationInstance (profile : ReferenceProfile language)
    (aligned : OrientationsAligned language) (read : DeclaredEquationsRead language)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (sorted : SortedEquationInstance (ContextualStep.engineBasePremises relEnv) language bound type source target) :
    AuthoredEquation relEnv language source target := by
  obtain ⟨fuel, instance'⟩ := sorted
  cases instance' with
  | @oriented equation orientation _ _ _ _ final member raw _ matched premises typed _ _ applied =>
      have ruleIs := aligned equation member raw orientation _ _ typed
      have read := readsOriented_of_ruleTyping raw (ruleAligned_leftByCapture ruleIs) typed
      have instantiated := instantiate_right language final ruleIs
      rw [applied] at instantiated
      have premisesAligned := (ruleAligned_parts ruleIs).2.1
      cases orientation with
      | forward =>
          obtain ⟨witnesses, valid⟩ := premisesValid_of_premisesAt relEnv language profile premisesAligned premises
          rw [← instantiated]
          exact .forward member read matched valid
      | reverse =>
          obtain ⟨witnesses, valid⟩ := premisesValid_of_premisesAt relEnv language profile premisesAligned premises
          rw [← instantiated]
          exact .reverse member read matched valid
  | declared member notRaw premiseFree declared object matched typed sortedBindings spliced reduct =>
      have admitted := read _ member notRaw _ _ declared
      obtain ⟨ambient, captured, sourceScoped, targetScoped, capturedIn, applied⟩ :=
        scopedFiring_of_declaredTyping (by rw [ScopedEquationExecution.orientedRule_premises]; exact premiseFree)
          declared admitted object matched typed sortedBindings spliced reduct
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
    OnePass.Equivalent relEnv language left right := by
  induction equivalent with
  | rel _ _ step =>
      obtain ⟨_, step⟩ := step
      exact Relation.EqvGen.rel _ _ (equationStep_of_sortedEquationContextStep profile aligned read step)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ inductionHypothesis => exact Relation.EqvGen.symm _ _ inductionHypothesis
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
