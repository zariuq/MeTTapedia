module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SignatureBridge
public import Mettapedia.GSLT.LanguageDef.SortedStep
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext
public import Mettapedia.GSLT.LanguageDef.BinderTypingInversion
public import Mettapedia.GSLT.Control.AddressedFrames

/-!
# The formation-fibred signature of an authored language

An authored language (a `LanguageDef.Source`) determines a formation-fibred signature (`signature`).

* **A sort** is a free typing context and a type (`Index`). Terms are locally closed: the body of a
  binder is entered by opening it at fresh names, so it has no sort of its own.
* **Formation** is the authored typing: an object term of the type in the context, under no
  ambient binder (`Formed`).
* **The frames** are the language's declared congruences (`GSLT.Control.FrameSet.declared`).
  - At a simple parameter, the hole has the sort the parameter declares (`argumentSort`).
  - At an element of a collection, the hole has the element type its declaration gives
    (`elementSort`). At a collection type, that is its element type; at a category, it is the
    element type of that category's bare-collection constructor. A carrier is identified by its
    declaration, not by its collection's kind.
  - At a binder parameter, the body is a port. Opened at distinct fresh names, one for each bound
    variable, it lives in the context extended by the names at the binder's domain (`portSort`).
    Formation crosses the port both ways, by the typing of opening and closing
    (`NamedFreeContext.openContext_typed_iff`).
  - A wire label names one constructor, and a category has one bare collection of each kind
    (`Deterministic`), so an occurrence determines the sorts of its holes. Content and refilling
    follow from inverting the authored typing.

**The laws are the language's sorted steps** from formed terms (`laws`), and they carry the
language: the laws of every authored language are sound (`lawsSound`). A sorted step's target is
an object term of the step's type, by the substitution lemma of rule instantiation
(`SortedRewriting.sortedStep_preserves`, through `SortedRewriting.applyBindingsForRule_typed`). So
the bridge holds for every authored language (`bridge`, `formed_iff`): on formed terms of one
sort, the guarded conversion of raw judgments is the fibred conversion.

**Cuts.** A flattening carrier whose members have its own sort has cuts at that sort, with a unit
that is a nullary constructor of the sort (`cutSort`): a part of the carrier, packed, is formed there,
and a contractum merged back keeps the carrier formed (`cut_content`, `cut_refill`).

**Name-generic steps.** A premise-free authored rule whose left side matches the source
relationally (`MatchSpec.MatchRel`) gives a sorted step, with no run of the matcher
(`sortedStep_of_matchRel`), so a step at a symbolic name is a proof term.

Worked instances: FullLambda (`AuthoredLanguages.FullLambda`), CCS (`AuthoredLanguages.CCS`) and
Rho (`AuthoredLanguages.Rho`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings)
open Mettapedia.GSLT.Control (SortedFrameSet FrameSet binderOf withBody binderOf_eq_some
  binderOf_lambda exists_fresh_names packPart)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice Laws)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel matchRel_complete matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings mergeBindings)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRuleUsing
  applyBindingsForRuleUsing_empty_eq_applyBindings)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames openContext contextSorts
  openContext_typed_iff openNames_shape closeNames)
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.Logic.Relation.Guarded (GuardedConversion)

/-! ## Sorts, formation and frames -/

/-- **A sort of an authored language**: a free typing context and a type. -/
abbrev Index : Type := FreeTypeContext × TypeExpr

/-- **Formation**: an object term of the type in the context, under no ambient binder. -/
def Formed (language : LanguageDef.Source) (s : Index) (p : Pattern) : Prop :=
  OpenPatternWellSorted language s.1 [] s.2 p

/-- **The sort of an argument hole**: the type of the simple parameter there, when the occurrence's
type is the category of the constructor its label names. -/
def argumentSort (language : LanguageDef.Source) (s : Index) (c : String) (i : Nat) : Option Index :=
  match language.terms.find? (·.label == c) with
  | some rule =>
      if s.2 = .base rule.category then
        match rule.params[i]? with
        | some (.simple _ type) => some (s.1, type)
        | _ => none
      else none
  | none => none

theorem argumentSort_eq_some {language : LanguageDef.Source} {s s' : Index} {c : String} {i : Nat}
    (h : argumentSort language s c i = some s') :
    ∃ (rule : GrammarRule) (name : String) (type : TypeExpr), rule ∈ language.terms ∧
      rule.label = c ∧ s.2 = .base rule.category ∧ rule.params[i]? = some (.simple name type) ∧
      s' = (s.1, type) := by
  unfold argumentSort at h
  split at h
  · rename_i rule found
    split at h
    · rename_i category
      split at h
      · rename_i name type param
        cases h
        exact ⟨rule, name, type, List.mem_of_find?_eq_some found,
          by simpa using List.find?_some found, category, param, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The element type of a bare-collection constructor of one collection kind. -/
def bareElement? (ct : CollType) (rule : GrammarRule) : Option TypeExpr :=
  match rule.bareParams with
  | [.simple _ (.collection ct' element)] => if ct' = ct then some element else none
  | _ => none

theorem bareElement?_eq_some {ct : CollType} {rule : GrammarRule} {element : TypeExpr}
    (h : bareElement? ct rule = some element) :
    ∃ name, rule.bareParams = [.simple name (.collection ct element)] := by
  unfold bareElement? at h
  split at h
  · rename_i name ct' element' shape
    split at h
    · rename_i same
      cases h
      exact ⟨name, by rw [shape, same]⟩
    · cases h
  · cases h

/-- **The sort of an element hole**, read from the declaration. At a collection type, the hole has
its element type. At a category, it has the element type of the category's bare-collection
constructor of that kind. -/
def elementSort (language : LanguageDef.Source) (s : Index) (ct : CollType) : Option Index :=
  match s.2 with
  | .collection ct' element => if ct' = ct then some (s.1, element) else none
  | .base category =>
      match language.terms.find? (fun rule =>
          rule.category == category && (bareElement? ct rule).isSome) with
      | some rule => (bareElement? ct rule).map fun element => (s.1, element)
      | none => none
  | _ => none

theorem elementSort_eq_some {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    (h : elementSort language s ct = some s') :
    (∃ element, s.2 = .collection ct element ∧ s' = (s.1, element)) ∨
      (∃ (rule : GrammarRule) (name : String) (element : TypeExpr), rule ∈ language.terms ∧
        rule.bareParams = [.simple name (.collection ct element)] ∧ s.2 = .base rule.category ∧
        s' = (s.1, element)) := by
  obtain ⟨free, type⟩ := s
  cases type with
  | collection ct' element =>
      simp only [elementSort] at h
      split at h
      · rename_i same
        cases h
        exact .inl ⟨element, by rw [same], rfl⟩
      · cases h
  | base category =>
      simp only [elementSort] at h
      split at h
      · rename_i rule found
        obtain ⟨element, sort, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨name, shape⟩ := bareElement?_eq_some sort
        have chosen := List.find?_some found
        simp only [Bool.and_eq_true, beq_iff_eq] at chosen
        exact .inr ⟨rule, name, element, List.mem_of_find?_eq_some found, shape,
          by rw [chosen.1], rfl⟩
      · cases h
  | arrow _ _ => simp [elementSort] at h
  | multiBinder _ => simp [elementSort] at h

/-- The domain and codomain of an arrow. -/
def arrowParts : Option TypeExpr → Option (TypeExpr × TypeExpr)
  | some (.arrow domain codomain) => some (domain, codomain)
  | _ => none

/-- The domain and codomain of an arrow out of several variables of one domain. -/
def multiArrowParts : Option TypeExpr → Option (TypeExpr × TypeExpr)
  | some (.arrow (.multiBinder domain) codomain) => some (domain, codomain)
  | _ => none

theorem arrowParts_eq_some {t : Option TypeExpr} {domain codomain : TypeExpr}
    (h : arrowParts t = some (domain, codomain)) : t = some (.arrow domain codomain) := by
  cases t with
  | none => simp [arrowParts] at h
  | some t => cases t <;> simp_all [arrowParts]

theorem multiArrowParts_eq_some {t : Option TypeExpr} {domain codomain : TypeExpr}
    (h : multiArrowParts t = some (domain, codomain)) :
    t = some (.arrow (.multiBinder domain) codomain) := by
  cases t with
  | none => simp [multiArrowParts] at h
  | some t =>
      cases t with
      | arrow d c => cases d <;> simp_all [multiArrowParts]
      | _ => simp [multiArrowParts] at h

/-- **The sorts of a binder parameter**: the domain of its bound variables, and the codomain of its
body. -/
def binderSorts : TermParam → Option (TypeExpr × TypeExpr)
  | .simple _ _ => none
  | .abstractionNamed binder name type =>
      arrowParts (parameterType? (.abstractionNamed binder name type))
  | .multiAbstractionNamed binders name type =>
      multiArrowParts (parameterType? (.multiAbstractionNamed binders name type))

/-- **The sort of a port's opened body**: at a binder parameter, the body opened at names lives in
the context extended by the names, each at the binder's domain, and has the codomain. -/
def portSort (language : LanguageDef.Source) (s : Index) (c : String) (i : Nat) :
    Option (List String → Index) :=
  match language.terms.find? (·.label == c) with
  | some rule =>
      if s.2 = .base rule.category then
        (rule.params[i]?.bind binderSorts).map fun sorts names =>
          (extend s.1 (names.map fun name => (name, sorts.1)), sorts.2)
      else none
  | none => none

theorem portSort_eq_some {language : LanguageDef.Source} {s : Index} {c : String} {i : Nat}
    {opened : List String → Index} (h : portSort language s c i = some opened) :
    ∃ (rule : GrammarRule) (param : TermParam) (domain codomain : TypeExpr),
      rule ∈ language.terms ∧ rule.label = c ∧ s.2 = .base rule.category ∧
      rule.params[i]? = some param ∧ binderSorts param = some (domain, codomain) ∧
      opened = fun names => (extend s.1 (names.map fun name => (name, domain)), codomain) := by
  unfold portSort at h
  split at h
  · rename_i rule found
    split at h
    · rename_i category
      obtain ⟨⟨domain, codomain⟩, sorts, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨param, selected, sorted⟩ := Option.bind_eq_some_iff.mp sorts
      exact ⟨rule, param, domain, codomain, List.mem_of_find?_eq_some found,
        by simpa using List.find?_some found, category, selected, sorted, rfl⟩
    · cases h
  · cases h

/-- **Whether a unit is formed at a sort**: there is none, or it names a nullary constructor of the
sort's category. -/
def unitFormedAt (language : LanguageDef.Source) (s : Index) : Option String → Bool
  | none => true
  | some label => (language.terms.find? (·.label == label)).any fun rule =>
      rule.params.isEmpty && s.2 == .base rule.category

/-- **The sort of a cut's part**: a part of a flattening carrier whose members have the carrier's own
sort has that sort too. A single member packs as itself, several as a sub-collection, and none as
the unit, which must then be formed there. -/
def cutSort (language : LanguageDef.Source) (s : Index) (ct : CollType) (unit : Option String) :
    Option (Option String × Index) :=
  if (elementSort language s ct).map Prod.snd = some s.2 ∧ unitFormedAt language s unit = true then
    some (unit, s)
  else none

theorem cutSort_eq_some {language : LanguageDef.Source} {s : Index} {ct : CollType} {unit : Option String}
    {cut : Option String × Index} (h : cutSort language s ct unit = some cut) :
    cut = (unit, s) ∧ elementSort language s ct = some s ∧ unitFormedAt language s unit = true := by
  unfold cutSort at h
  split at h
  · rename_i both
    cases h
    refine ⟨rfl, ?_, both.2⟩
    obtain ⟨sorted, -⟩ := both
    rcases sort : elementSort language s ct with _ | s''
    · rw [sort] at sorted
      cases sorted
    · rw [sort] at sorted
      simp only [Option.map_some, Option.some.injEq] at sorted
      have first : s''.1 = s.1 := by
        rcases elementSort_eq_some sort with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rfl
      exact congrArg some (Prod.ext first sorted)
  · cases h

/-- A carrier with cuts is a bare collection of its own category, its members of that category. -/
theorem flattening_constructor {language : LanguageDef.Source} {s : Index} {ct : CollType}
    (element : elementSort language s ct = some s) :
    ∃ (rule : GrammarRule) (name : String), rule ∈ language.terms ∧
      rule.bareParams = [.simple name (.collection ct s.2)] ∧ s.2 = .base rule.category := by
  rcases elementSort_eq_some element with ⟨e, sort, same⟩ | ⟨rule, name, e, member, shape, sort, same⟩
  · have second : s.2 = e := congrArg Prod.snd same
    rw [second] at sort
    have size := congrArg sizeOf sort
    simp only [TypeExpr.collection.sizeOf_spec] at size
    omega
  · have second : s.2 = e := congrArg Prod.snd same
    exact ⟨rule, name, member, by rw [shape, second], sort⟩

theorem mem_splice {laws : Laws} {y e : Pattern} (mem : e ∈ splice laws y) :
    e = y ∨ ∃ elements, y = .collection laws.kind elements none ∧ e ∈ elements := by
  unfold splice at mem
  split at mem
  · rename_i actual elements
    split at mem
    · rename_i same
      exact .inr ⟨elements, by rw [same], mem⟩
    · exact .inl (List.mem_singleton.mp mem)
  · split at mem
    · cases mem
    · exact .inl (List.mem_singleton.mp mem)
  · exact .inl (List.mem_singleton.mp mem)

theorem elements_typed {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} :
    ∀ {l : List Pattern}, (∀ e ∈ l, HasType language free bound e type) →
      ElementsHaveType language free bound l type
  | [], _ => .nil _ _
  | e :: _, all => .cons (all e (List.mem_cons_self ..))
      (elements_typed fun x mem => all x (List.mem_cons_of_mem _ mem))

/-- **The frames of an authored language**: its declared congruences. Argument congruences are at
the sorts their parameters declare, ports at the sort of the opened body, and element congruences at
the element sorts their declarations give. Its cuts are those of its flattening carriers whose
members have the carrier's own sort, at that sort. -/
def frames (language : LanguageDef.Source) : SortedFrameSet Index where
  argument s c args i :=
    ((FrameSet.declared language).argument () c args i).bind fun _ => argumentSort language s c i
  port s c args i :=
    ((FrameSet.declared language).port () c args i).bind fun _ => portSort language s c i
  element s ct elems rest i :=
    ((FrameSet.declared language).element () ct elems rest i).bind fun _ => elementSort language s ct
  group s ct elems rest :=
    ((FrameSet.declared language).group () ct elems rest).bind fun cut => cutSort language s ct cut.1

theorem frames_argument {language : LanguageDef.Source} {s s' : Index} {c : String} {args : List Pattern}
    {i : Nat} (frame : (frames language).argument s c args i = some s') :
    ∃ (rule : GrammarRule) (name : String) (type : TypeExpr), rule ∈ language.terms ∧
      rule.label = c ∧ s.2 = .base rule.category ∧ rule.params[i]? = some (.simple name type) ∧
      s' = (s.1, type) := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  exact argumentSort_eq_some sort

theorem frames_element {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest : Option String} {i : Nat}
    (frame : (frames language).element s ct elems rest i = some s') :
    (∃ element, s.2 = .collection ct element ∧ s' = (s.1, element)) ∨
      (∃ (rule : GrammarRule) (name : String) (element : TypeExpr), rule ∈ language.terms ∧
        rule.bareParams = [.simple name (.collection ct element)] ∧ s.2 = .base rule.category ∧
        s' = (s.1, element)) := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  exact elementSort_eq_some sort

theorem frames_port {language : LanguageDef.Source} {s : Index} {c : String} {args : List Pattern}
    {i : Nat} {opened : List String → Index} (frame : (frames language).port s c args i = some opened) :
    ∃ (rule : GrammarRule) (param : TermParam) (domain codomain : TypeExpr),
      rule ∈ language.terms ∧ rule.label = c ∧ s.2 = .base rule.category ∧
      rule.params[i]? = some param ∧ binderSorts param = some (domain, codomain) ∧
      opened = fun names => (extend s.1 (names.map fun name => (name, domain)), codomain) := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  exact portSort_eq_some sort

theorem frames_group {language : LanguageDef.Source} {s s' : Index} {ct : CollType} {elems : List Pattern}
    {rest unit : Option String} (frame : (frames language).group s ct elems rest = some (unit, s')) :
    s' = s ∧ elementSort language s ct = some s ∧ unitFormedAt language s unit = true ∧
      ∀ elems' rest' i, (frames language).element s ct elems' rest' i = some s := by
  obtain ⟨cut, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  obtain ⟨same, element, unitFormed⟩ := cutSort_eq_some sort
  simp only [Prod.mk.injEq] at same
  obtain ⟨unitSame, sortSame⟩ := same
  refine ⟨sortSame, element, unitSame ▸ unitFormed, fun elems' rest' i => ?_⟩
  have elementDeclared : (FrameSet.declared language).element () ct elems' rest' i = some () := by
    simp only [FrameSet.declared, Option.map_eq_some_iff] at declared
    obtain ⟨u, cutUnitSome, -⟩ := declared
    unfold FrameSet.cutUnit at cutUnitSome
    split at cutUnitSome
    · rename_i any
      simp only [FrameSet.declared, Mettapedia.GSLT.Control.frameIf, any, ite_true]
    · cases cutUnitSome
  show ((FrameSet.declared language).element () ct elems' rest' i).bind
    (fun _ => elementSort language s ct) = some s
  rw [elementDeclared]
  exact element

/-- Distinct wire labels make an authored language label-deterministic. -/
theorem labelDeterministic_of_nodup {language : LanguageDef.Source}
    (nodup : (language.terms.map (·.label)).Nodup) : LabelDeterministic language :=
  fun left right same => List.inj_on_of_nodup_map nodup left right same

/-- **Determinism of an authored language**: a wire label names one constructor, and a category has
one bare collection of each kind. Then an occurrence determines the sorts of its holes. -/
structure Deterministic (language : LanguageDef.Source) : Prop where
  label : LabelDeterministic language
  collection : CollectionChoiceDeterministic language

/-- Determinism, decided: distinct wire labels, and the collection-choice check. -/
theorem Deterministic.of_check {language : LanguageDef.Source}
    (nodup : (language.terms.map (·.label)).Nodup)
    (collections : collectionChoiceCheck language.terms = true) : Deterministic language :=
  ⟨labelDeterministic_of_nodup nodup, collectionChoiceDeterministic_of_check collections⟩

/-! ## Content and refilling -/

theorem canonicalList_iff :
    ∀ {l : List Pattern}, Pattern.hasCanonicalBinderMetadataList l = true ↔
      ∀ p ∈ l, p.hasCanonicalBinderMetadata = true
  | [] => by simp [Pattern.hasCanonicalBinderMetadataList]
  | _ :: _ => by simp [Pattern.hasCanonicalBinderMetadataList, canonicalList_iff]

theorem objectList_iff :
    ∀ {l : List Pattern}, isObjectPatternList l = true ↔ ∀ p ∈ l, isObjectPattern p = true
  | [] => by simp [isObjectPatternList]
  | _ :: _ => by simp [isObjectPatternList, objectList_iff]

theorem scopedList_iff {depth : Nat} :
    ∀ {l : List Pattern}, Pattern.isWellScopedListAt depth l = true ↔
      ∀ p ∈ l, p.isWellScopedAt depth = true
  | [] => by simp [Pattern.isWellScopedListAt]
  | _ :: _ => by simp [Pattern.isWellScopedListAt, scopedList_iff]

theorem forall_mem_set {P : Pattern → Prop} {l : List Pattern} {i : Nat} {y : Pattern}
    (all : ∀ p ∈ l, P p) (hy : P y) : ∀ p ∈ l.set i y, P p :=
  fun p member => (List.mem_or_eq_of_mem_set member).elim (all p) fun same => same ▸ hy

/-- **The body of a binder argument is typed** under as many variables of the binder's domain as it
binds, at the codomain. -/
theorem binder_body_typed {language : LanguageDef.Source} {free : FreeTypeContext} {param : TermParam}
    {b body : Pattern} {n : Nat} {domain codomain expected : TypeExpr}
    (sorts : binderSorts param = some (domain, codomain))
    (represented : MatchesParameterRepresentation param b)
    (parameterType : parameterType? param = some expected)
    (typed : HasType language free [] b expected) (binder : binderOf b = some (n, body)) :
    HasType language free (List.replicate n domain) body codomain := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩
  · cases param with
    | simple _ _ => simp [binderSorts] at sorts
    | multiAbstractionNamed _ _ _ => simp [MatchesParameterRepresentation] at represented
    | abstractionNamed binderName name type =>
        rw [arrowParts_eq_some sorts] at parameterType
        cases parameterType
        obtain ⟨d, c, same, bodyTyped⟩ := HasType.lambda_inv typed
        cases same
        simpa using bodyTyped
  · cases param with
    | simple _ _ => simp [binderSorts] at sorts
    | abstractionNamed _ _ _ => simp [MatchesParameterRepresentation] at represented
    | multiAbstractionNamed binderNames name type =>
        rw [multiArrowParts_eq_some sorts] at parameterType
        cases parameterType
        obtain ⟨d, c, same, bodyTyped⟩ := HasType.multiLambda_inv typed
        cases same
        simpa using bodyTyped

/-- **Refilling a binder's body** with one typed under the binder's variables keeps the argument
typed, in its parameter's representation. -/
theorem binder_refill_typed {language : LanguageDef.Source} {free : FreeTypeContext} {param : TermParam}
    {b body body' : Pattern} {n : Nat} {domain codomain expected : TypeExpr}
    (sorts : binderSorts param = some (domain, codomain))
    (represented : MatchesParameterRepresentation param b)
    (parameterType : parameterType? param = some expected) (binder : binderOf b = some (n, body))
    (bodyTyped : HasType language free (List.replicate n domain) body' codomain) :
    HasType language free [] (withBody b body') expected ∧
      MatchesParameterRepresentation param (withBody b body') := by
  rcases binderOf_eq_some binder with ⟨h, rfl, rfl⟩ | ⟨names, rfl⟩
  · cases param with
    | simple _ _ => simp [binderSorts] at sorts
    | multiAbstractionNamed _ _ _ => simp [MatchesParameterRepresentation] at represented
    | abstractionNamed binderName name type =>
        rw [arrowParts_eq_some sorts] at parameterType
        cases parameterType
        exact ⟨.lambda (by simpa using bodyTyped), trivial⟩
  · cases param with
    | simple _ _ => simp [binderSorts] at sorts
    | abstractionNamed _ _ _ => simp [MatchesParameterRepresentation] at represented
    | multiAbstractionNamed binderNames name type =>
        rw [multiArrowParts_eq_some sorts] at parameterType
        cases parameterType
        exact ⟨.multiLambda (by simpa using bodyTyped), trivial⟩

/-- The body of a canonical object binder is a canonical object term. -/
theorem binder_body_shape {b body : Pattern} {n : Nat} (binder : binderOf b = some (n, body))
    (canonical : b.hasCanonicalBinderMetadata = true) (object : isObjectPattern b = true) :
    body.hasCanonicalBinderMetadata = true ∧ isObjectPattern body = true := by
  rcases binderOf_eq_some binder with ⟨h, rfl, -⟩ | ⟨names, rfl⟩
  · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
    exact ⟨canonical.2, object⟩
  · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
    exact ⟨canonical.2, object⟩

/-- A canonical binder with a canonical object body is a canonical object term. -/
theorem withBody_shape {b body body' : Pattern} {n : Nat} (binder : binderOf b = some (n, body))
    (canonical : b.hasCanonicalBinderMetadata = true)
    (canonical' : body'.hasCanonicalBinderMetadata = true) (object' : isObjectPattern body' = true) :
    (withBody b body').hasCanonicalBinderMetadata = true ∧ isObjectPattern (withBody b body') = true := by
  rcases binderOf_eq_some binder with ⟨h, rfl, -⟩ | ⟨names, rfl⟩
  · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
    refine ⟨?_, object'⟩
    simp only [withBody, Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true]
    exact ⟨canonical.1, canonical'⟩
  · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
    refine ⟨?_, object'⟩
    simp only [withBody, Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true]
    exact ⟨canonical.1, canonical'⟩

theorem entries_names (names : List String) (domain : TypeExpr) :
    (names.map fun name => (name, domain)).map Prod.fst = names := by
  simp [List.map_map, Function.comp_def]

theorem entries_sorts {names : List String} {n : Nat} (length : names.length = n)
    (domain : TypeExpr) :
    contextSorts (names.map fun name => (name, domain)) = List.replicate n domain := by
  subst length
  simp [contextSorts, List.map_map, Function.comp_def]

theorem openContext_entries (names : List String) (domain : TypeExpr) (p : Pattern) :
    openContext 0 (names.map fun name => (name, domain)) p = openNames 0 names p := by
  simp only [openContext, entries_names]

section

variable {language : LanguageDef.Source} (deterministic : Deterministic language)
include deterministic

/-- **The content of an argument frame** of a formed term is formed at the frame's sort. -/
theorem argument_content {s s' : Index} {c : String} {args : List Pattern} {i : Nat}
    {x : Pattern} (formed : Formed language s (.apply c args))
    (frame : (frames language).argument s c args i = some s') (at' : args[i]? = some x) :
    Formed language s' x := by
  obtain ⟨rule, name, type, member, label, -, param, rfl⟩ := frames_argument frame
  obtain ⟨typed, canonical, object, inScope⟩ := formed
  obtain ⟨rule', member', label', -, -, arguments⟩ := hasType_apply_inversion typed
  obtain rfl := deterministic.label member member' (label.trans label')
  obtain ⟨argument, expected, found, expectedType, -, argumentTyped⟩ := arguments.argument_at param
  rw [at'] at found
  cases found
  cases expectedType
  have inside := List.mem_of_getElem? at'
  exact ⟨argumentTyped, canonicalList_iff.mp canonical x inside,
    objectList_iff.mp object x inside, scopedList_iff.mp inScope x inside⟩

/-- **Refilling an argument frame** of a formed term with a term formed at the frame's sort keeps
the whole formed. -/
theorem argument_refill {s s' : Index} {c : String} {args : List Pattern} {i : Nat}
    {y : Pattern} (formed : Formed language s (.apply c args))
    (frame : (frames language).argument s c args i = some s') (formedY : Formed language s' y) :
    Formed language s (.apply c (args.set i y)) := by
  obtain ⟨rule, name, type, member, label, category, param, rfl⟩ := frames_argument frame
  obtain ⟨typed, canonical, object, inScope⟩ := formed
  obtain ⟨rule', member', label', notBare, -, arguments⟩ := hasType_apply_inversion typed
  obtain rfl := deterministic.label member member' (label.trans label')
  obtain ⟨typedY, canonicalY, objectY, inScopeY⟩ := formedY
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [category, ← label]
    exact .constructor member notBare (arguments.set param trivial rfl typedY)
  · exact canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalY)
  · exact objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectY)
  · exact scopedList_iff.mpr (forall_mem_set (scopedList_iff.mp inScope) inScopeY)

/-- **The content of an element frame** of a formed collection is formed at the frame's sort. -/
theorem element_content {s s' : Index} {ct : CollType} {elems : List Pattern}
    {rest : Option String} {i : Nat} {x : Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (frames language).element s ct elems rest i = some s') (at' : elems[i]? = some x) :
    Formed language s' x := by
  obtain ⟨typed, canonical, object, inScope⟩ := formed
  have inside := List.mem_of_getElem? at'
  simp only [isObjectPattern, Bool.and_eq_true] at object
  refine ⟨?_, canonicalList_iff.mp canonical x inside, objectList_iff.mp object.2 x inside,
    scopedList_iff.mp inScope x inside⟩
  rcases frames_element frame with ⟨element, sort, rfl⟩ |
      ⟨rule, name, element, member, shape, sort, rfl⟩ <;>
    rcases hasType_collection_inversion typed with ⟨element₀, sort₀, elemsTyped⟩ |
      ⟨rule₀, name₀, element₀, member₀, shape₀, sort₀, elemsTyped⟩
  · rw [sort₀] at sort
    cases sort
    exact elemsTyped.element_at at'
  · rw [sort₀] at sort
    cases sort
  · rw [sort₀] at sort
    cases sort
  · rw [sort₀] at sort
    obtain rfl := deterministic.collection member₀ member shape₀ shape (TypeExpr.base.inj sort)
    exact elemsTyped.element_at at'

/-- **Refilling an element frame** of a formed collection with a term formed at the frame's sort
keeps the collection formed. -/
theorem element_refill {s s' : Index} {ct : CollType} {elems : List Pattern}
    {rest : Option String} {i : Nat} {y : Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (frames language).element s ct elems rest i = some s') (formedY : Formed language s' y) :
    Formed language s (.collection ct (elems.set i y) rest) := by
  obtain ⟨typed, canonical, object, inScope⟩ := formed
  obtain ⟨typedY, canonicalY, objectY, inScopeY⟩ := formedY
  simp only [isObjectPattern, Bool.and_eq_true] at object
  refine ⟨?_, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalY), ?_,
    scopedList_iff.mpr (forall_mem_set (scopedList_iff.mp inScope) inScopeY)⟩
  · rcases frames_element frame with ⟨element, sort, rfl⟩ |
        ⟨rule, name, element, member, shape, sort, rfl⟩ <;>
      rcases hasType_collection_inversion typed with ⟨element₀, sort₀, elemsTyped⟩ |
        ⟨rule₀, name₀, element₀, member₀, shape₀, sort₀, elemsTyped⟩
    · rw [sort₀] at sort
      cases sort
      rw [sort₀]
      exact .collection (elemsTyped.set i typedY)
    · rw [sort₀] at sort
      cases sort
    · rw [sort₀] at sort
      cases sort
    · rw [sort₀] at sort
      obtain rfl := deterministic.collection member₀ member shape₀ shape (TypeExpr.base.inj sort)
      rw [sort₀]
      exact .collectionConstructor member₀ shape₀ (elemsTyped.set i typedY)
  · simp only [isObjectPattern, Bool.and_eq_true]
    exact ⟨object.1, objectList_iff.mpr (forall_mem_set (objectList_iff.mp object.2) objectY)⟩

/-- **The content of a port** of a formed term: its body, opened at distinct names fresh for it, is
formed in the context extended by the names. -/
theorem port_content {s : Index} {opened : List String → Index} {c : String} {args : List Pattern}
    {i : Nat} {b : Pattern} {n : Nat} {body : Pattern} (formed : Formed language s (.apply c args))
    (frame : (frames language).port s c args i = some opened) (at' : args[i]? = some b)
    (binder : binderOf b = some (n, body)) :
    ∃ avoid : List String, ∀ xs : List String, xs.length = n → xs.Nodup →
      (∀ name ∈ xs, name ∉ avoid) → Formed language (opened xs) (openNames 0 xs body) := by
  obtain ⟨rule, param, domain, codomain, member, label, -, selected, sorts, rfl⟩ := frames_port frame
  obtain ⟨typed, canonical, object, -⟩ := formed
  obtain ⟨rule', member', label', -, -, arguments⟩ := hasType_apply_inversion typed
  obtain rfl := deterministic.label member member' (label.trans label')
  obtain ⟨argument, expected, found, parameterType, represented, argumentTyped⟩ :=
    arguments.argument_at selected
  rw [at'] at found
  cases found
  have bodyTyped := binder_body_typed sorts represented parameterType argumentTyped binder
  have inside := List.mem_of_getElem? at'
  obtain ⟨canonicalBody, objectBody⟩ := binder_body_shape binder
    (canonicalList_iff.mp canonical b inside) (objectList_iff.mp object b inside)
  refine ⟨body.freeFvarNames, fun xs length nodup fresh => ?_⟩
  have openedTyped := (openContext_typed_iff (bound := []) (xs.map fun name => (name, domain))
    (by rw [entries_names]; exact nodup) (by rw [entries_names]; exact fresh)).mpr
    (by simpa [entries_sorts length] using bodyTyped)
  simp only [List.length_nil, openContext_entries] at openedTyped
  exact ⟨openedTyped, (openNames_shape 0 xs body).2.trans canonicalBody,
    (openNames_shape 0 xs body).1.trans objectBody, openedTyped.isWellScopedAt⟩

/-- **Refilling a port** of a formed term with a body formed, at fresh names, in the extended
context keeps the whole formed. -/
theorem port_refill {s : Index} {opened : List String → Index} {c : String} {args : List Pattern}
    {i : Nat} {b : Pattern} {n : Nat} {body body' : Pattern} (avoid : List String)
    (formed : Formed language s (.apply c args))
    (frame : (frames language).port s c args i = some opened) (at' : args[i]? = some b)
    (binder : binderOf b = some (n, body))
    (bodies : ∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
      Formed language (opened xs) (openNames 0 xs body')) :
    Formed language s (.apply c (args.set i (withBody b body'))) := by
  obtain ⟨rule, param, domain, codomain, member, label, category, selected, sorts, rfl⟩ :=
    frames_port frame
  obtain ⟨typed, canonical, object, -⟩ := formed
  obtain ⟨rule', member', label', notBare, -, arguments⟩ := hasType_apply_inversion typed
  obtain rfl := deterministic.label member member' (label.trans label')
  obtain ⟨argument, expected, found, parameterType, represented, -⟩ := arguments.argument_at selected
  rw [at'] at found
  cases found
  obtain ⟨xs, length, nodup, fresh⟩ := exists_fresh_names n (avoid ++ body'.freeFvarNames)
  obtain ⟨openedTyped, openedCanonical, openedObject, -⟩ :=
    bodies xs length nodup fun name member inside => fresh name member (List.mem_append_left _ inside)
  have bodyTyped : HasType language s.1 (List.replicate n domain) body' codomain := by
    have back := (openContext_typed_iff (bound := []) (xs.map fun name => (name, domain))
      (by rw [entries_names]; exact nodup)
      (by rw [entries_names]; exact fun name member inside =>
        fresh name member (List.mem_append_right _ inside))).mp
      (by simpa only [List.length_nil, openContext_entries] using openedTyped)
    simpa [entries_sorts length] using back
  obtain ⟨refilled, representedNew⟩ :=
    binder_refill_typed sorts represented parameterType binder bodyTyped
  have canonicalBody' : body'.hasCanonicalBinderMetadata = true :=
    (openNames_shape 0 xs body').2.symm.trans openedCanonical
  have objectBody' : isObjectPattern body' = true :=
    (openNames_shape 0 xs body').1.symm.trans openedObject
  have inside := List.mem_of_getElem? at'
  obtain ⟨canonicalNew, objectNew⟩ :=
    withBody_shape binder (canonicalList_iff.mp canonical b inside) canonicalBody' objectBody'
  have typedNew : HasType language s.1 [] (.apply c (args.set i (withBody b body'))) s.2 := by
    rw [category, ← label]
    exact .constructor member notBare (arguments.set selected representedNew parameterType refilled)
  exact ⟨typedNew, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalNew),
    objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectNew),
    typedNew.isWellScopedAt⟩

theorem members_formed {s s' : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    (formed : Formed language s (.collection ct elems rest))
    (frame : ∀ i, (frames language).element s ct elems rest i = some s') :
    ∀ x ∈ elems, Formed language s' x := by
  intro x member
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp member
  exact element_content deterministic formed (frame i) at'

/-- **The content of a cut** of a formed carrier: its part, packed, is formed at the carrier's sort. -/
theorem cut_content {s s' : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {unit : Option String} {part : List Pattern} (formed : Formed language s (.collection ct elems rest))
    (frame : (frames language).group s ct elems rest = some (unit, s'))
    (inside : ∀ e ∈ part, e ∈ elems) :
    Formed language s' (packPart ct unit part) := by
  obtain ⟨same, element, unitFormed, frames⟩ := frames_group frame
  rw [same]
  have members := members_formed deterministic formed (frames elems rest)
  obtain ⟨rule, name, member, shape, sort⟩ := flattening_constructor element
  match part, inside with
  | [x], inside => exact members x (inside x (List.mem_singleton_self x))
  | x :: y :: more, inside =>
      have all : ∀ e ∈ x :: y :: more, Formed language s e := fun e mem => members e (inside e mem)
      refine ⟨?_, canonicalList_iff.mpr fun e mem => (all e mem).2.1, ?_,
        scopedList_iff.mpr fun e mem => (all e mem).2.2.2⟩
      · show HasType language s.1 [] (.collection ct (x :: y :: more) none) s.2
        rw [sort]
        exact .collectionConstructor member shape (elements_typed fun e mem => (all e mem).1)
      · show (none : Option String).isNone && isObjectPatternList (x :: y :: more) = true
        simp only [Option.isNone_none, Bool.true_and]
        exact objectList_iff.mpr fun e mem => (all e mem).2.2.1
  | [], _ =>
      cases unit with
      | none =>
          refine ⟨?_, rfl, rfl, rfl⟩
          show HasType language s.1 [] (.collection ct [] none) s.2
          rw [sort]
          exact .collectionConstructor member shape (.nil _ _)
      | some label =>
          cases found : language.terms.find? (·.label == label) with
          | none => simp [unitFormedAt, found] at unitFormed
          | some unitRule =>
              simp [unitFormedAt, found] at unitFormed
              obtain ⟨noParams, unitSort⟩ := unitFormed
              have unitLabel : unitRule.label = label := by simpa using List.find?_some found
              refine ⟨?_, rfl, rfl, rfl⟩
              show HasType language s.1 [] (.apply label []) s.2
              rw [unitSort, ← unitLabel]
              refine .constructor (List.mem_of_find?_eq_some found) ?_ (by rw [noParams]; exact .nil)
              rintro ⟨_, _, _, bare⟩
              unfold GrammarRule.bareParams at bare
              split at bare
              · rw [noParams] at bare
                cases bare
              · cases bare

/-- **Refilling a cut** of a formed carrier: a contractum formed at the carrier's sort, merged back
with members of the carrier, keeps it formed. -/
theorem cut_refill {s s' : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {unit : Option String} {pre post : List Pattern} {y : Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (frames language).group s ct elems rest = some (unit, s'))
    (inside : ∀ e ∈ pre ++ post, e ∈ elems) (formedY : Formed language s' y) :
    Formed language s (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) := by
  obtain ⟨same, element, -, frames⟩ := frames_group frame
  rw [same] at formedY
  have members := members_formed deterministic formed (frames elems rest)
  obtain ⟨rule, name, member, shape, sort⟩ := flattening_constructor element
  have all : ∀ e ∈ pre ++ splice ⟨ct, unit⟩ y ++ post, Formed language s e := by
    intro e mem
    simp only [List.mem_append] at mem
    rcases mem with (inPre | inSplice) | inPost
    · exact members e (inside e (List.mem_append_left _ inPre))
    · rcases mem_splice inSplice with rfl | ⟨elements, rfl, inElements⟩
      · exact formedY
      · obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inElements
        exact element_content deterministic formedY (frames elements none i) at'
    · exact members e (inside e (List.mem_append_right _ inPost))
  obtain ⟨-, -, object, -⟩ := formed
  simp only [isObjectPattern, Bool.and_eq_true] at object
  refine ⟨?_, canonicalList_iff.mpr fun e mem => (all e mem).2.1, ?_,
    scopedList_iff.mpr fun e mem => (all e mem).2.2.2⟩
  · show HasType language s.1 [] (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) s.2
    rw [sort]
    exact .collectionConstructor member shape (elements_typed fun e mem => (all e mem).1)
  · show rest.isNone && isObjectPatternList (pre ++ splice ⟨ct, unit⟩ y ++ post) = true
    simp only [Bool.and_eq_true]
    exact ⟨object.1, objectList_iff.mpr fun e mem => (all e mem).2.2.1⟩

end

/-! ## The signature, its laws, and the bridge -/

/-- **The formation-fibred signature of an authored language**: its declared argument frames, ports
and element frames at their sorts, and its typing as formation. Nothing in it is dependent. -/
def signature (language : LanguageDef.Source) (deterministic : Deterministic language) :
    Signature Index where
  frames := frames language
  Formed := Formed language
  dependent _ _ _ _ := false
  argument_content := argument_content deterministic
  argument_refill formed frame _ formedY := argument_refill deterministic formed frame formedY
  element_content := element_content deterministic
  element_refill := element_refill deterministic
  port_content := port_content deterministic
  port_refill := port_refill deterministic
  cut_content := cut_content deterministic
  cut_refill := cut_refill deterministic

/-- **The laws of an authored language**: its sorted steps from formed terms, at one sort. -/
def laws (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    (Index × Pattern → Index × Pattern → Prop) →o (Index × Pattern → Index × Pattern → Prop) where
  toFun _ a b := a.1 = b.1 ∧ Formed language a.1 a.2 ∧ SortedStep base language a.1.1 [] a.1.2 a.2 b.2
  monotone' _ _ _ _ _ holds := holds

/-- **The laws of every authored language are sound**: a sorted step from a formed term ends at a
term formed at the same sort, by the substitution lemma of rule instantiation. -/
theorem lawsSound (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (deterministic : Deterministic language) :
    (signature language deterministic).LawsSound (laws base language) := by
  rintro R - ⟨s, p⟩ ⟨s', q⟩ ⟨same, formed, step⟩
  change s = s' at same
  subst same
  exact ⟨rfl, formed, sortedStep_preserves step⟩

/-- **The bridge for every authored language**: on formed terms of one sort, the guarded
conversion of raw judgments is the fibred conversion of the language's sorted steps. -/
theorem bridge (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (deterministic : Deterministic language) {s : Index}
    {x y : (signature language deterministic).Carrier s} :
    GuardedConversion ((signature language deterministic).extrinsic (laws base language))
        (s, x.1) (s, y.1) ↔
      Conversion ((signature language deterministic).declaration
        ((signature language deterministic).induced (laws base language))) s x y :=
  Signature.bridge (lawsSound base language deterministic)

/-- **Formation is the carrier** for every authored language: a raw judgment is formed in the
guarded conversion exactly when its pattern is an object term of its sort. -/
theorem formed_iff (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (deterministic : Deterministic language) {a : Index × Pattern} :
    Mettapedia.Logic.Relation.Guarded.Formed
        ((signature language deterministic).extrinsic (laws base language)) a ↔
      Formed language a.1 a.2 :=
  Signature.formed_iff (lawsSound base language deterministic)

/-- **An authored step from relational matching.** A premise-free authored rule whose left side
matches the source relationally steps, sorted at a type, when it is typed there, its bindings are
sorted, its rests are spliced, and applying its bindings gives the target. The relation is the
matcher's specification (`MatchSpec.matchRel_complete`), so a step at a symbolic name is a proof
term rather than a run of the matcher. -/
theorem sortedStep_of_matchRel {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {rule : RewriteRule}
    {scope : BinderScope} {bindings : Bindings} {source target : Pattern}
    (member : rule ∈ language.rewrites) (premiseFree : rule.premises = [])
    (matched : MatchRel rule.left source bindings) (typing : RuleTyping language rule scope type)
    (sorted : SortedBindings language free bound scope (instanceContext rule) bindings)
    (spliced : RestsSpliced rule.right bindings)
    (applied : applyBindingsForRule language rule bindings = target) :
    SortedStep base language free bound type source target := by
  refine ⟨1, .rule (initialBindings := bindings) (finalBindings := bindings) member ?_ ?_ typing
    sorted spliced applied⟩
  · rw [matchPatternForRule_eq_syntactic]
    exact matchRel_complete matched
  · rw [premiseFree]
    exact .nil _

/-- A term formed in the empty context is formed in every context. -/
theorem formed_closed {language : LanguageDef.Source} {free : FreeTypeContext} {type : TypeExpr}
    {p : Pattern} (formed : Formed language (FreeTypeContext.empty, type) p) :
    Formed language (free, type) p := by
  obtain ⟨typed, canonical, object, inScope⟩ := formed
  exact ⟨typed.recontextualizeFree fun _ present => by simp [FreeTypeContext.empty] at present,
    canonical, object, inScope⟩

/-! ## Axiom audit -/

#print axioms lawsSound
#print axioms bridge
#print axioms formed_iff
#print axioms sortedStep_of_matchRel

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
