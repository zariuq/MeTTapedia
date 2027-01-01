module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.CarrierIdentities

/-!
# Checked frames: carriers read from the occurrence

The authored signature's guards search for a declaration by label, or by category and collection kind.
Where two declarations share these, the search can pick one that does not type the occurrence. The
**checked guards** instead pick the first declaration that types the occurrence's actual subterms,
by the decidable typing checker:
* at an application, the constructor with its label and the occurrence's category that types its
  arguments (`checkedRule`);
* at a collection, its own element type at a collection type, or the bare collection constructor of
  the category whose element type types its elements (`elementSortChecked`);
* at a cut, the same carrier, granted only where every bare carrier of that kind at that category
  has the category for element type (`cutSortChecked`).

The guards are functions, so single-valued, and their content and refilling need no determinism:
the declaration they pick types the occurrence by construction. So every authored language has a
formation-fibred signature over the checked frames, with no hypothesis (`signatureChecked`).

On a sorted declaration, a declared framed step from a term formed at a base sort is a sorted step
over the checked frames (`sortedFramed_of_framed_checked`), and a firing rooted in the authored
steps keeps formation and is a fibred conversion (`framed_formed_checked`, `framedAt_formed_checked`),
with no determinism. Under determinism the checked guards are the searched guards on formed
occurrences, so the searched theorems are corollaries (`sortedFramed_of_checked`,
`sortedFramed_of_framed`, `framed_formed`, `framedAt_formed`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control (SortedFrameSet FrameSet binderOf withBody packPart exists_fresh_names)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames openContext_typed_iff openNames_shape)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice Laws)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.Control (SortedFramed Framed FramedAt framed_of_framedAt)
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.Logic.Relation.Guarded (GuardedConversion)

/-! ## The checked guards -/

/-- Whether a rule is a bare collection constructor. -/
def isBareCollection (rule : GrammarRule) : Bool :=
  match rule.bareParams with
  | [.simple _ (.collection _ _)] => true
  | _ => false

theorem not_usesBare {rule : GrammarRule} (h : isBareCollection rule = false) :
    ¬ UsesBareCollection rule := by
  rintro ⟨_, _, _, bare⟩
  simp [isBareCollection, bare] at h

theorem isBareCollection_false {rule : GrammarRule} (h : ¬ UsesBareCollection rule) :
    isBareCollection rule = false := by
  unfold isBareCollection
  split
  · rename_i name ct element bare
    exact absurd ⟨name, ct, element, bare⟩ h
  · rfl

/-- **The checked constructor of an application**: the first declaration with its label and the
occurrence's category that types its actual arguments. -/
def checkedRule (language : LanguageDef.Source) (s : Index) (c : String) (args : List Pattern) :
    Option GrammarRule :=
  language.terms.find? fun rule => rule.label == c && s.2 == .base rule.category &&
    !isBareCollection rule && checkArgumentsHaveTypes language s.1 [] args rule.params

theorem checkedRule_spec {language : LanguageDef.Source} {s : Index} {c : String} {args : List Pattern}
    {rule : GrammarRule} (h : checkedRule language s c args = some rule) :
    rule ∈ language.terms ∧ rule.label = c ∧ s.2 = .base rule.category ∧ ¬ UsesBareCollection rule ∧
      ArgumentsHaveTypes language s.1 [] args rule.params := by
  have chosen := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at chosen
  obtain ⟨⟨⟨label, category⟩, notBare⟩, checked⟩ := chosen
  exact ⟨List.mem_of_find?_eq_some h, label, category, not_usesBare notBare,
    checkArgumentsHaveTypes_sound_of (fun _ _ _ typed => checkHasType_sound typed) checked⟩

/-- A formed application has a checked constructor. -/
theorem checkedRule_exists {language : LanguageDef.Source} {s : Index} {c : String} {args : List Pattern}
    (formed : Formed language s (.apply c args)) : ∃ rule, checkedRule language s c args = some rule := by
  obtain ⟨typed, -, object, -⟩ := formed
  obtain ⟨rule, member, label, notBare, category, arguments⟩ := hasType_apply_inversion typed
  exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨rule, member, by
    simp [← label, category, isBareCollection_false notBare,
      checkArgumentsHaveTypes_complete_of_objects arguments object]⟩)

/-- **The checked argument sort.** -/
def argumentSortChecked (language : LanguageDef.Source) (s : Index) (c : String) (args : List Pattern)
    (i : Nat) : Option Index :=
  (checkedRule language s c args).bind fun rule =>
    match rule.params[i]? with
    | some (.simple _ type) => some (s.1, type)
    | _ => none

/-- **The checked port sort.** -/
def portSortChecked (language : LanguageDef.Source) (s : Index) (c : String) (args : List Pattern)
    (i : Nat) : Option (List String → Index) :=
  (checkedRule language s c args).bind fun rule =>
    (rule.params[i]?.bind binderSorts).map fun sorts names =>
      (extend s.1 (names.map fun name => (name, sorts.1)), sorts.2)

/-- **The checked carrier of a bare collection**: the first bare collection constructor of the
category whose element type types the elements. -/
def elementRuleChecked (language : LanguageDef.Source) (category : String) (s : Index) (ct : CollType)
    (elems : List Pattern) : Option GrammarRule :=
  language.terms.find? fun rule => rule.category == category &&
    (bareElement? ct rule).any fun element => checkElementsHaveType language s.1 [] elems element

/-- **The checked element sort.** -/
def elementSortChecked (language : LanguageDef.Source) (s : Index) (ct : CollType) (elems : List Pattern) :
    Option Index :=
  match s.2 with
  | .collection ct' element => if ct' = ct then some (s.1, element) else none
  | .base category =>
      (elementRuleChecked language category s ct elems).bind fun rule =>
        (bareElement? ct rule).map (s.1, ·)
  | _ => none

/-- Every bare carrier of a kind at a category has the category for element type. -/
def ownSortCarriers (language : LanguageDef.Source) (category : String) (ct : CollType) : Bool :=
  language.terms.all fun rule =>
    rule.category != category || (bareElement? ct rule).all (· == .base category)

/-- **The checked cut sort**: the carrier's own sort, where its members have it, every bare carrier
of the kind at the category has it, and the unit is formed there. -/
def cutSortChecked (language : LanguageDef.Source) (s : Index) (ct : CollType) (elems : List Pattern)
    (unit : Option String) : Option (Option String × Index) :=
  match s.2 with
  | .base category =>
      if (elementSortChecked language s ct elems).map Prod.snd = some s.2 ∧
          ownSortCarriers language category ct = true ∧ unitFormedAt language s unit = true then
        some (unit, s)
      else none
  | _ => none

/-- **The checked frames** of an authored language: its declared congruences, at the sorts the
checked guards read. -/
def framesChecked (language : LanguageDef.Source) : SortedFrameSet Index where
  argument s c args i := ((FrameSet.declared language).argument () c args i).bind fun _ =>
    argumentSortChecked language s c args i
  port s c args i := ((FrameSet.declared language).port () c args i).bind fun _ =>
    portSortChecked language s c args i
  element s ct elems rest i := ((FrameSet.declared language).element () ct elems rest i).bind fun _ =>
    elementSortChecked language s ct elems
  group s ct elems rest := ((FrameSet.declared language).group () ct elems rest).bind fun cut =>
    cutSortChecked language s ct elems cut.1

/-! ## Specifications -/

theorem framesChecked_argument {language : LanguageDef.Source} {s s' : Index} {c : String}
    {args : List Pattern} {i : Nat} (frame : (framesChecked language).argument s c args i = some s') :
    ∃ rule name type, checkedRule language s c args = some rule ∧
      rule.params[i]? = some (.simple name type) ∧ s' = (s.1, type) := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  obtain ⟨rule, found, param⟩ := Option.bind_eq_some_iff.mp sort
  split at param
  · rename_i name type selected
    cases param
    exact ⟨rule, name, type, found, selected, rfl⟩
  · cases param

theorem framesChecked_port {language : LanguageDef.Source} {s : Index} {c : String} {args : List Pattern}
    {i : Nat} {opened : List String → Index} (frame : (framesChecked language).port s c args i = some opened) :
    ∃ rule parameter domain codomain, checkedRule language s c args = some rule ∧
      rule.params[i]? = some parameter ∧ binderSorts parameter = some (domain, codomain) ∧
      opened = fun names => (extend s.1 (names.map fun name => (name, domain)), codomain) := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  obtain ⟨rule, found, mapped⟩ := Option.bind_eq_some_iff.mp sort
  obtain ⟨⟨domain, codomain⟩, sorts, rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨parameter, selected, sorted⟩ := Option.bind_eq_some_iff.mp sorts
  exact ⟨rule, parameter, domain, codomain, found, selected, sorted, rfl⟩

theorem elementSortChecked_spec {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} (h : elementSortChecked language s ct elems = some s') :
    ∃ element, s' = (s.1, element) ∧ (s.2 = .collection ct element ∨
      ∃ (rule : GrammarRule) (name : String), rule ∈ language.terms ∧
        rule.bareParams = [.simple name (.collection ct element)] ∧ s.2 = .base rule.category ∧
        ElementsHaveType language s.1 [] elems element) := by
  obtain ⟨free, type⟩ := s
  cases type with
  | collection ct' element =>
      simp only [elementSortChecked] at h
      split at h
      · rename_i same
        cases h
        exact ⟨element, rfl, .inl (by rw [same])⟩
      · cases h
  | base category =>
      simp only [elementSortChecked] at h
      obtain ⟨rule, found, mapped⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨element, bare, rfl⟩ := Option.map_eq_some_iff.mp mapped
      have chosen := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq, bare, Option.any_some] at chosen
      obtain ⟨name, shape⟩ := bareElement?_eq_some bare
      exact ⟨element, rfl, .inr ⟨rule, name, List.mem_of_find?_eq_some found, shape,
        by rw [chosen.1], checkElementsHaveType_sound chosen.2⟩⟩
  | arrow _ _ => simp [elementSortChecked] at h
  | multiBinder _ => simp [elementSortChecked] at h

/-- The elements of a formed collection are typed at the checked element sort. -/
theorem elements_typed_checked {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest : Option String} (formed : Formed language s (.collection ct elems rest))
    (h : elementSortChecked language s ct elems = some s') : ElementsHaveType language s.1 [] elems s'.2 := by
  obtain ⟨element, rfl, carrier⟩ := elementSortChecked_spec h
  rcases carrier with sort | ⟨rule, name, member, shape, sort, typed⟩
  · obtain ⟨typedColl, -⟩ := formed
    rcases hasType_collection_inversion typedColl with ⟨element', sort', elemsTyped⟩ |
        ⟨rule', name', element', member', shape', sort', elemsTyped⟩
    · rw [sort] at sort'
      cases sort'
      exact elemsTyped
    · rw [sort] at sort'
      cases sort'
  · exact typed

/-! ## Content and refilling, with no determinism -/

theorem argument_content_checked {language : LanguageDef.Source} {s s' : Index} {c : String}
    {args : List Pattern} {i : Nat} {x : Pattern} (formed : Formed language s (.apply c args))
    (frame : (framesChecked language).argument s c args i = some s') (at' : args[i]? = some x) :
    Formed language s' x := by
  obtain ⟨rule, name, type, found, param, rfl⟩ := framesChecked_argument frame
  obtain ⟨-, -, -, -, arguments⟩ := checkedRule_spec found
  obtain ⟨-, canonical, object, inScope⟩ := formed
  obtain ⟨argument, expected, found', expectedType, -, argumentTyped⟩ := arguments.argument_at param
  rw [at'] at found'
  cases found'
  cases expectedType
  have inside := List.mem_of_getElem? at'
  exact ⟨argumentTyped, canonicalList_iff.mp canonical x inside, objectList_iff.mp object x inside,
    scopedList_iff.mp inScope x inside⟩

theorem argument_refill_checked {language : LanguageDef.Source} {s s' : Index} {c : String}
    {args : List Pattern} {i : Nat} {y : Pattern} (formed : Formed language s (.apply c args))
    (frame : (framesChecked language).argument s c args i = some s') (formedY : Formed language s' y) :
    Formed language s (.apply c (args.set i y)) := by
  obtain ⟨rule, name, type, found, param, rfl⟩ := framesChecked_argument frame
  obtain ⟨member, label, category, notBare, arguments⟩ := checkedRule_spec found
  obtain ⟨-, canonical, object, inScope⟩ := formed
  obtain ⟨typedY, canonicalY, objectY, inScopeY⟩ := formedY
  refine ⟨?_, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalY),
    objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectY),
    scopedList_iff.mpr (forall_mem_set (scopedList_iff.mp inScope) inScopeY)⟩
  rw [category, ← label]
  exact .constructor member notBare (arguments.set param trivial rfl typedY)

theorem element_content_checked {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest : Option String} {i : Nat} {x : Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (framesChecked language).element s ct elems rest i = some s') (at' : elems[i]? = some x) :
    Formed language s' x := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  have typed := elements_typed_checked formed sort
  obtain ⟨element, rfl, -⟩ := elementSortChecked_spec sort
  obtain ⟨-, canonical, object, inScope⟩ := formed
  simp only [isObjectPattern, Bool.and_eq_true] at object
  have inside := List.mem_of_getElem? at'
  exact ⟨typed.element_at at', canonicalList_iff.mp canonical x inside,
    objectList_iff.mp object.2 x inside, scopedList_iff.mp inScope x inside⟩

theorem element_refill_checked {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest : Option String} {i : Nat} {y : Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (framesChecked language).element s ct elems rest i = some s') (formedY : Formed language s' y) :
    Formed language s (.collection ct (elems.set i y) rest) := by
  obtain ⟨_, -, sort⟩ := Option.bind_eq_some_iff.mp frame
  have typed := elements_typed_checked formed sort
  obtain ⟨element, rfl, carrier⟩ := elementSortChecked_spec sort
  obtain ⟨-, canonical, object, inScope⟩ := formed
  obtain ⟨typedY, canonicalY, objectY, inScopeY⟩ := formedY
  simp only [isObjectPattern, Bool.and_eq_true] at object
  refine ⟨?_, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalY), ?_,
    scopedList_iff.mpr (forall_mem_set (scopedList_iff.mp inScope) inScopeY)⟩
  · rcases carrier with sortColl | ⟨rule, name, member, shape, sortRule, -⟩
    · rw [sortColl]
      exact .collection (typed.set i typedY)
    · rw [sortRule]
      exact .collectionConstructor member shape (typed.set i typedY)
  · simp only [isObjectPattern, Bool.and_eq_true]
    exact ⟨object.1, objectList_iff.mpr (forall_mem_set (objectList_iff.mp object.2) objectY)⟩

theorem port_content_checked {language : LanguageDef.Source} {s : Index} {opened : List String → Index}
    {c : String} {args : List Pattern} {i : Nat} {b : Pattern} {n : Nat} {body : Pattern}
    (formed : Formed language s (.apply c args))
    (frame : (framesChecked language).port s c args i = some opened) (at' : args[i]? = some b)
    (binder : binderOf b = some (n, body)) :
    ∃ avoid : List String, ∀ xs : List String, xs.length = n → xs.Nodup →
      (∀ name ∈ xs, name ∉ avoid) → Formed language (opened xs) (openNames 0 xs body) := by
  obtain ⟨rule, parameter, domain, codomain, found, selected, sorts, rfl⟩ := framesChecked_port frame
  obtain ⟨-, -, -, -, arguments⟩ := checkedRule_spec found
  obtain ⟨-, canonical, object, -⟩ := formed
  obtain ⟨argument, expected, foundArgument, parameterType, represented, argumentTyped⟩ :=
    arguments.argument_at selected
  rw [at'] at foundArgument
  cases foundArgument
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

theorem port_refill_checked {language : LanguageDef.Source} {s : Index} {opened : List String → Index}
    {c : String} {args : List Pattern} {i : Nat} {b : Pattern} {n : Nat} {body body' : Pattern}
    (avoid : List String) (formed : Formed language s (.apply c args))
    (frame : (framesChecked language).port s c args i = some opened) (at' : args[i]? = some b)
    (binder : binderOf b = some (n, body))
    (bodies : ∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
      Formed language (opened xs) (openNames 0 xs body')) :
    Formed language s (.apply c (args.set i (withBody b body'))) := by
  obtain ⟨rule, parameter, domain, codomain, found, selected, sorts, rfl⟩ := framesChecked_port frame
  obtain ⟨member, label, category, notBare, arguments⟩ := checkedRule_spec found
  obtain ⟨-, canonical, object, -⟩ := formed
  obtain ⟨argument, expected, foundArgument, parameterType, represented, -⟩ :=
    arguments.argument_at selected
  rw [at'] at foundArgument
  cases foundArgument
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
  have objectBody' : isObjectPattern body' = true := (openNames_shape 0 xs body').1.symm.trans openedObject
  have inside := List.mem_of_getElem? at'
  obtain ⟨canonicalNew, objectNew⟩ :=
    withBody_shape binder (canonicalList_iff.mp canonical b inside) canonicalBody' objectBody'
  have typedNew : HasType language s.1 [] (.apply c (args.set i (withBody b body'))) s.2 := by
    rw [category, ← label]
    exact .constructor member notBare (arguments.set selected representedNew parameterType refilled)
  exact ⟨typedNew, canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalNew),
    objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectNew), typedNew.isWellScopedAt⟩

theorem framesChecked_group {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest unit : Option String}
    (frame : (framesChecked language).group s ct elems rest = some (unit, s')) :
    s' = s ∧ (∃ category, s.2 = .base category ∧ ownSortCarriers language category ct = true) ∧
      elementSortChecked language s ct elems = some s ∧ unitFormedAt language s unit = true := by
  obtain ⟨cut, declared, sort⟩ := Option.bind_eq_some_iff.mp frame
  obtain ⟨free, type⟩ := s
  cases type with
  | base category =>
      simp only [cutSortChecked] at sort
      split at sort
      · rename_i holds
        obtain ⟨elementOk, own, unitOk⟩ := holds
        simp only [Option.some.injEq, Prod.mk.injEq] at sort
        obtain ⟨unitSame, rfl⟩ := sort
        refine ⟨rfl, ⟨category, rfl, own⟩, ?_, unitSame ▸ unitOk⟩
        obtain ⟨s'', found, same⟩ := Option.map_eq_some_iff.mp elementOk
        obtain ⟨element, rfl, -⟩ := elementSortChecked_spec found
        simp only at same
        rw [found, same]
      · cases sort
  | _ => simp [cutSortChecked] at sort

/-- The members of a collection with a checked cut have the collection's own sort, whatever bare
carrier types them. -/
theorem members_own_sort {language : LanguageDef.Source} {s : Index} {ct : CollType} {elems : List Pattern}
    {rest : Option String} {category : String} (sort : s.2 = .base category)
    (own : ownSortCarriers language category ct = true)
    (formed : Formed language s (.collection ct elems rest)) : ∀ e ∈ elems, Formed language s e := by
  obtain ⟨carrier, element, via⟩ := formed_collection_iff.mp formed
  cases carrier with
  | directCollection _ =>
      obtain ⟨_, sort'⟩ := via.1
      rw [sort] at sort'
      cases sort'
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', sortRule, shape⟩ := via.1
      have bare : bareElement? ct rule = some element := by simp [bareElement?, shape]
      have checked := List.all_eq_true.mp own rule (List.mem_of_getElem? at')
      rw [sort] at sortRule
      cases sortRule
      simp [bare] at checked
      intro e member
      have formedE := via.2.1 e member
      rw [checked, ← sort] at formedE
      exact formedE
  | _ => exact via.1.elim

theorem cut_content_checked {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest unit : Option String} {part : List Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (framesChecked language).group s ct elems rest = some (unit, s'))
    (inside : ∀ e ∈ part, e ∈ elems) : Formed language s' (packPart ct unit part) := by
  obtain ⟨sameS, ⟨category, sort, own⟩, elementOk, unitOk⟩ := framesChecked_group frame
  rw [sameS]
  have members := members_own_sort sort own formed
  obtain ⟨element, same, carrier⟩ := elementSortChecked_spec elementOk
  rcases carrier with sortColl | ⟨rule, name, member, shape, sortRule, -⟩
  · rw [sort] at sortColl
    cases sortColl
  · have elementEq : element = s.2 := (congrArg Prod.snd same).symm
    match part, inside with
    | [x], inside => exact members x (inside x (List.mem_singleton_self x))
    | x :: y :: more, inside =>
        refine ⟨?_, canonicalList_iff.mpr fun e member' => (members e (inside e member')).2.1, ?_,
          scopedList_iff.mpr fun e member' => (members e (inside e member')).2.2.2⟩
        · show HasType language s.1 [] (.collection ct (x :: y :: more) none) s.2
          rw [sortRule]
          rw [elementEq] at shape
          exact .collectionConstructor member shape
            (elements_typed fun e member' => (members e (inside e member')).1)
        · show (none : Option String).isNone && isObjectPatternList (x :: y :: more) = true
          simp only [Option.isNone_none, Bool.true_and]
          exact objectList_iff.mpr fun e member' => (members e (inside e member')).2.2.1
    | [], _ =>
        cases unit with
        | none =>
            refine ⟨?_, rfl, rfl, rfl⟩
            show HasType language s.1 [] (.collection ct [] none) s.2
            rw [sortRule]
            exact .collectionConstructor member shape (.nil _ _)
        | some label =>
            cases found : language.terms.find? (·.label == label) with
            | none => simp [unitFormedAt, found] at unitOk
            | some unitRule =>
                simp only [unitFormedAt, found, Option.any_some, Bool.and_eq_true, beq_iff_eq,
                  List.isEmpty_iff] at unitOk
                obtain ⟨noParams, unitSort⟩ := unitOk
                have unitLabel : unitRule.label = label := by simpa using List.find?_some found
                refine ⟨?_, rfl, rfl, rfl⟩
                show HasType language s.1 [] (.apply label []) s.2
                rw [unitSort, ← unitLabel]
                refine .constructor (List.mem_of_find?_eq_some found) ?_ (by rw [noParams]; exact .nil)
                rintro ⟨_, _, _, bare'⟩
                unfold GrammarRule.bareParams at bare'
                split at bare'
                · rw [noParams] at bare'
                  cases bare'
                · cases bare'

theorem cut_refill_checked {language : LanguageDef.Source} {s s' : Index} {ct : CollType}
    {elems : List Pattern} {rest unit : Option String} {pre post : List Pattern} {y : Pattern}
    (formed : Formed language s (.collection ct elems rest))
    (frame : (framesChecked language).group s ct elems rest = some (unit, s'))
    (inside : ∀ e ∈ pre ++ post, e ∈ elems) (formedY : Formed language s' y) :
    Formed language s (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) := by
  obtain ⟨sameS, ⟨category, sort, own⟩, elementOk, -⟩ := framesChecked_group frame
  rw [sameS] at formedY
  have members := members_own_sort sort own formed
  obtain ⟨element, same, carrier⟩ := elementSortChecked_spec elementOk
  rcases carrier with sortColl | ⟨rule, name, member, shape, sortRule, -⟩
  · rw [sort] at sortColl
    cases sortColl
  · have elementEq : element = s.2 := (congrArg Prod.snd same).symm
    have all : ∀ e ∈ pre ++ splice ⟨ct, unit⟩ y ++ post, Formed language s e := by
      intro e member'
      simp only [List.mem_append] at member'
      rcases member' with (inPre | inSplice) | inPost
      · exact members e (inside e (List.mem_append_left _ inPre))
      · rcases mem_splice inSplice with rfl | ⟨elements, rfl, inElements⟩
        · exact formedY
        · exact members_own_sort sort own formedY e inElements
      · exact members e (inside e (List.mem_append_right _ inPost))
    obtain ⟨-, -, object, -⟩ := formed
    simp only [isObjectPattern, Bool.and_eq_true] at object
    refine ⟨?_, canonicalList_iff.mpr fun e member' => (all e member').2.1, ?_,
      scopedList_iff.mpr fun e member' => (all e member').2.2.2⟩
    · show HasType language s.1 [] (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) s.2
      rw [sortRule]
      rw [elementEq] at shape
      exact .collectionConstructor member shape (elements_typed fun e member' => (all e member').1)
    · show rest.isNone && isObjectPatternList (pre ++ splice ⟨ct, unit⟩ y ++ post) = true
      simp only [Bool.and_eq_true]
      exact ⟨object.1, objectList_iff.mpr fun e member' => (all e member').2.2.1⟩

/-- **The checked signature of every authored language**, with no hypothesis. -/
def signatureChecked (language : LanguageDef.Source) : Signature Index where
  frames := framesChecked language
  Formed := Formed language
  dependent _ _ _ _ := false
  argument_content := argument_content_checked
  argument_refill formed frame _ formedY := argument_refill_checked formed frame formedY
  element_content := element_content_checked
  element_refill := element_refill_checked
  port_content := port_content_checked
  port_refill := port_refill_checked
  cut_content := cut_content_checked
  cut_refill := cut_refill_checked

/-! ## Laws and bridge over the checked frames -/

theorem lawsSound_checked (base : BasePremiseEvaluator) (language : LanguageDef.Source) :
    (signatureChecked language).LawsSound (laws base language) := by
  rintro R - ⟨s, p⟩ ⟨s', q⟩ ⟨same, formed, step⟩
  change s = s' at same
  subst same
  exact ⟨rfl, formed, sortedStep_preserves step⟩

/-- **The bridge over the checked frames**, for every authored language, with no hypothesis. -/
theorem bridge_checked (base : BasePremiseEvaluator) (language : LanguageDef.Source) {s : Index}
    {x y : (signatureChecked language).Carrier s} :
    GuardedConversion ((signatureChecked language).extrinsic (laws base language)) (s, x.1) (s, y.1) ↔
      Conversion ((signatureChecked language).declaration
        ((signatureChecked language).induced (laws base language))) s x y :=
  Signature.bridge (lawsSound_checked base language)

/-! ## On formed occurrences, the checked guards answer where the declaration grants a frame -/

section

variable {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
include check

theorem argument_sorted_checked {s : Index} {c : String} {args : List Pattern} {i : Nat} {x : Pattern}
    (formed : Formed language s (.apply c args))
    (declared : (FrameSet.declared language).argument () c args i = some ())
    (at' : args[i]? = some x) :
    ∃ s', (framesChecked language).argument s c args i = some s' ∧ BaseSort s' := by
  obtain ⟨rule, found⟩ := checkedRule_exists formed
  obtain ⟨member, label, -, -, arguments⟩ := checkedRule_spec found
  have inside : i < rule.params.length := by
    rw [← arguments_length arguments]
    exact (List.getElem?_eq_some_iff.mp at').1
  have any : language.rewrites.any (FrameSet.argumentRule · rule.label rule.params.length i) = true := by
    rw [label, ← arguments_length arguments]
    simpa [FrameSet.declared, Mettapedia.GSLT.Control.frameIf] using declared
  have simple := check_positions check member inside
  simp only [any, Bool.not_true, Bool.false_or, Bool.and_eq_true] at simple
  obtain ⟨simple, -⟩ := simple
  cases param : rule.params[i]? with
  | none => rw [param] at simple; cases simple
  | some parameter =>
      rw [param] at simple
      cases parameter with
      | simple name type =>
          cases type with
          | base sortName =>
              refine ⟨(s.1, .base sortName), ?_, ⟨sortName, rfl⟩⟩
              show ((FrameSet.declared language).argument () c args i).bind
                (fun _ => argumentSortChecked language s c args i) = _
              rw [declared]
              simp [argumentSortChecked, found, param]
          | _ => cases simple
      | _ => cases simple

theorem port_sorted_checked {s : Index} {c : String} {args : List Pattern} {i : Nat} {b : Pattern}
    {opened₀ : List String → Unit} (formed : Formed language s (.apply c args))
    (declared : (FrameSet.declared language).port () c args i = some opened₀)
    (at' : args[i]? = some b) :
    ∃ opened, (framesChecked language).port s c args i = some opened ∧ ∀ xs, BaseSort (opened xs) := by
  obtain ⟨rule, found⟩ := checkedRule_exists formed
  obtain ⟨member, label, -, -, arguments⟩ := checkedRule_spec found
  have inside : i < rule.params.length := by
    rw [← arguments_length arguments]
    exact (List.getElem?_eq_some_iff.mp at').1
  have declaredSome : (FrameSet.declared language).port () c args i = some fun _ => () := by
    rw [declared]
  have any : language.rewrites.any (FrameSet.portRule · rule.label rule.params.length i) = true := by
    rw [label, ← arguments_length arguments]
    simp only [FrameSet.declared, Option.map_eq_some_iff] at declared
    obtain ⟨_, frame, -⟩ := declared
    simpa [Mettapedia.GSLT.Control.frameIf] using frame
  have binderCheck := check_positions check member inside
  simp only [any, Bool.not_true, Bool.false_or, Bool.and_eq_true] at binderCheck
  obtain ⟨-, binderCheck⟩ := binderCheck
  cases sorts : rule.params[i]?.bind binderSorts with
  | none => rw [sorts] at binderCheck; cases binderCheck
  | some pair =>
      rw [sorts] at binderCheck
      obtain ⟨domain, codomain⟩ := pair
      cases codomain with
      | base sortName =>
          refine ⟨fun names => (extend s.1 (names.map fun name => (name, domain)), .base sortName),
            ?_, fun _ => ⟨sortName, rfl⟩⟩
          show ((FrameSet.declared language).port () c args i).bind
            (fun _ => portSortChecked language s c args i) = _
          rw [declaredSome, Option.bind_some]
          simp only [portSortChecked, found, Option.bind_some]
          rw [sorts]
          rfl
      | _ => simp [isBase] at binderCheck

omit check in
/-- The bare carrier the checked element guard finds at a base sort. -/
theorem element_found_checked {s : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    (formed : Formed language s (.collection ct elems rest)) {category : String}
    (sort : s.2 = .base category) :
    ∃ found element, found ∈ language.terms ∧ found.category = category ∧
      bareElement? ct found = some element ∧ elementSortChecked language s ct elems = some (s.1, element) := by
  obtain ⟨typed, -, object, -⟩ := formed
  simp only [isObjectPattern, Bool.and_eq_true] at object
  rcases hasType_collection_inversion typed with ⟨_, sort', -⟩ |
      ⟨rule, name, element, member, shape, sort', elemsTyped⟩
  · rw [sort] at sort'
    cases sort'
  · have bare : bareElement? ct rule = some element := by simp [bareElement?, shape]
    rw [sort] at sort'
    cases sort'
    obtain ⟨found, located⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun rule' => rule'.category == rule.category &&
        (bareElement? ct rule').any fun element' =>
          checkElementsHaveType language s.1 [] elems element')).mpr
        ⟨rule, member, by simp [bare, checkElementsHaveType_complete_of_objects elemsTyped object.2]⟩)
    have chosen := List.find?_some located
    simp only [Bool.and_eq_true, beq_iff_eq] at chosen
    obtain ⟨sameCategory, anyCheck⟩ := chosen
    cases bare' : bareElement? ct found with
    | none => rw [bare'] at anyCheck; simp at anyCheck
    | some element' =>
        exact ⟨found, element', List.mem_of_find?_eq_some located, sameCategory, bare',
          by simp [elementSortChecked, sort, elementRuleChecked, located, bare']⟩

theorem element_sorted_checked {s : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    (formed : Formed language s (.collection ct elems rest)) (base : BaseSort s) :
    ∃ s', elementSortChecked language s ct elems = some s' ∧ BaseSort s' := by
  obtain ⟨category, sort⟩ := base
  obtain ⟨found, element, member, -, bare, sorted⟩ := element_found_checked formed sort
  have baseElement := check_elements check member ct
  rw [bare] at baseElement
  cases element with
  | base sortName => exact ⟨(s.1, .base sortName), sorted, ⟨sortName, rfl⟩⟩
  | _ => simp [isBase] at baseElement

theorem own_sort_of_check {ct : CollType} {unit : Option String}
    (cutUnitSome : FrameSet.cutUnit language ct = some unit) (category : String) :
    ownSortCarriers language category ct = true := by
  refine List.all_eq_true.mpr fun rule member => ?_
  cases bare : bareElement? ct rule with
  | none => simp
  | some element =>
      obtain ⟨own, -⟩ := check_cuts check cutUnitSome member bare
      by_cases same : rule.category = category
      · simp [same, own] at *
      · simp [same]

theorem cut_sorted_checked {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String}
    (formed : Formed language s (.collection ct elems rest)) (base : BaseSort s)
    (declared : (FrameSet.declared language).group () ct elems rest = some (unit, ())) :
    (framesChecked language).group s ct elems rest = some (unit, s) := by
  have cutUnitSome := cutUnit_of_declared declared
  obtain ⟨category, sort⟩ := base
  obtain ⟨found, element, member, sameCategory, bare, sorted⟩ := element_found_checked formed sort
  obtain ⟨own, unitOk⟩ := check_cuts check cutUnitSome member bare
  have elementEq : (elementSortChecked language s ct elems).map Prod.snd = some s.2 := by
    rw [sorted, own, sameCategory, sort]
    rfl
  have unitEq : unitFormedAt language s unit = true :=
    unitFormedAt_of_category (sort.trans (by rw [sameCategory])) unitOk
  show ((FrameSet.declared language).group () ct elems rest).bind
    (fun cut => cutSortChecked language s ct elems cut.1) = some (unit, s)
  rw [declared]
  simp only [Option.bind_some, cutSortChecked, sort]
  split
  · rfl
  · rename_i fails
    exact absurd ⟨by rw [← sort]; exact elementEq, own_sort_of_check check cutUnitSome category, unitEq⟩
      fails

/-- **Theorem A over the checked frames, with no determinism.** On a term formed at a base sort, an
unsorted framed step over the declared frames is a sorted framed step over the checked frames. -/
theorem sortedFramed_of_unit_checked {root : Pattern → Pattern → Prop} {u : Unit} {a b : Pattern}
    (step : SortedFramed (FrameSet.declared language) (fun _ => root) u a b) :
    ∀ {s : Index}, BaseSort s → Formed language s a →
      SortedFramed (framesChecked language) (fun _ => root) s a b := by
  induction step with
  | root contracts => exact fun _ _ => .root contracts
  | argument frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := argument_sorted_checked check formed frame at'
      exact .argument sorted at' (ih base' (argument_content_checked formed sorted at'))
  | port avoid frame at' binder _ ih =>
      intro s base formed
      obtain ⟨opened, sorted, base'⟩ := port_sorted_checked check formed frame at'
      obtain ⟨avoid', bodies⟩ := port_content_checked formed sorted at' binder
      exact .port (avoid ++ avoid') sorted at' binder fun xs length nodup fresh =>
        ih xs length nodup (fun name member inside => fresh name member (List.mem_append_left _ inside))
          (base' xs)
          (bodies xs length nodup fun name member inside =>
            fresh name member (List.mem_append_right _ inside))
  | @element _ _ ct elems rest i x y frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := element_sorted_checked check formed base
      have frame' : (framesChecked language).element s ct elems rest i = some s' := by
        show ((FrameSet.declared language).element () ct elems rest i).bind
          (fun _ => elementSortChecked language s ct elems) = some s'
        rw [frame]
        exact sorted
      exact .element frame' at' (ih base' (element_content_checked formed frame' at'))
  | @keep _ _ elems rest i x y frame at' _ ih =>
      intro s base formed
      obtain ⟨s', sorted, base'⟩ := element_sorted_checked check formed base
      have frame' : (framesChecked language).element s .hashSet elems rest i = some s' := by
        show ((FrameSet.declared language).element () .hashSet elems rest i).bind
          (fun _ => elementSortChecked language s .hashSet elems) = some s'
        rw [frame]
        exact sorted
      exact .keep frame' at' (ih base' (element_content_checked formed frame' at'))
  | group frame notVec cut contracts =>
      intro s base formed
      exact .group (cut_sorted_checked check formed base frame) notVec cut contracts
  | segment frame segment contracts =>
      intro s base formed
      exact .segment (cut_sorted_checked check formed base frame) segment contracts

theorem sortedFramed_of_framed_checked {root : Pattern → Pattern → Prop} {a b : Pattern}
    (step : Framed (FrameSet.declared language) root a b) {s : Index} (base : BaseSort s)
    (formed : Formed language s a) : SortedFramed (framesChecked language) (fun _ => root) s a b :=
  sortedFramed_of_unit_checked check step base formed

/-- **Theorem B over the checked frames, with no determinism.** A firing rooted in the authored
steps, from a term formed at a base sort, ends at a term formed there, fibred-converted to the start
over the checked signature. -/
theorem framed_formed_checked (base : BasePremiseEvaluator)
    (noSets : ∀ s elems rest i, (framesChecked language).element s .hashSet elems rest i = none)
    {s : Index} (baseSort : BaseSort s) {a b : Pattern} (ha : Formed language s a)
    (step : Framed (FrameSet.declared language) (sortedRoot base language) a b) :
    ∃ hb : Formed language s b, Conversion ((signatureChecked language).declaration
      ((signatureChecked language).induced (laws base language))) s ⟨a, ha⟩ ⟨b, hb⟩ :=
  (signatureChecked language).framed_conversion
    ((signatureChecked language).induced (laws base language))
    (root := fun _ => sortedRoot base language)
    (fun contracts formed => sortedStep_preserves (contracts _ formed))
    (fun hr _ contracts => ⟨rfl, hr, contracts _ hr⟩)
    (fun _ _ _ _ dependent _ _ => by cases dependent)
    noSets (sortedFramed_of_framed_checked check step baseSort ha) ha

theorem framedAt_formed_checked (base : BasePremiseEvaluator)
    (noSets : ∀ s elems rest i, (framesChecked language).element s .hashSet elems rest i = none)
    {s : Index} (baseSort : BaseSort s) {a b : Pattern}
    {p : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions.Address}
    (ha : Formed language s a)
    (step : FramedAt (FrameSet.declared language) (sortedRoot base language) a p b) :
    ∃ hb : Formed language s b, Conversion ((signatureChecked language).declaration
      ((signatureChecked language).induced (laws base language))) s ⟨a, ha⟩ ⟨b, hb⟩ :=
  framed_formed_checked check base noSets baseSort ha (framed_of_framedAt step)

end

/-! ## Under determinism the checked guards are the search guards -/

/-- **The deterministic search is the special case** at an application. -/
theorem argumentSortChecked_eq {language : LanguageDef.Source} (label : LabelDeterministic language)
    {s : Index} {c : String} {args : List Pattern} (i : Nat) (formed : Formed language s (.apply c args)) :
    argumentSortChecked language s c args i = argumentSort language s c i := by
  obtain ⟨rule, found⟩ := checkedRule_exists formed
  obtain ⟨member, sameLabel, category, -, -⟩ := checkedRule_spec found
  have located := find_label label member
  rw [sameLabel] at located
  simp only [argumentSortChecked, found, Option.bind_some, argumentSort, located, category, ite_true]
  cases rule.params[i]? with
  | none => rfl
  | some parameter => cases parameter <;> rfl

/-- **The deterministic search is the special case** at a port. -/
theorem portSortChecked_eq {language : LanguageDef.Source} (label : LabelDeterministic language)
    {s : Index} {c : String} {args : List Pattern} (i : Nat) (formed : Formed language s (.apply c args)) :
    portSortChecked language s c args i = portSort language s c i := by
  obtain ⟨rule, found⟩ := checkedRule_exists formed
  obtain ⟨member, sameLabel, category, -, -⟩ := checkedRule_spec found
  have located := find_label label member
  rw [sameLabel] at located
  simp only [portSortChecked, found, Option.bind_some, portSort, located, category, ite_true]

/-- **The deterministic search is the special case** at a collection, at every sort. -/
theorem elementSortChecked_eq {language : LanguageDef.Source} (choice : CollectionChoiceDeterministic language)
    {s : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    (formed : Formed language s (.collection ct elems rest)) :
    elementSortChecked language s ct elems = elementSort language s ct := by
  obtain ⟨free, type⟩ := s
  cases type with
  | base category =>
      obtain ⟨found, element, member, sameCategory, bare, sorted⟩ := element_found_checked formed rfl
      have sortFound : (free, TypeExpr.base category).2 = .base found.category := by rw [sameCategory]
      obtain ⟨found', element', -, member', sameCategory', bare', searched⟩ :=
        element_found member bare sortFound
      obtain ⟨name, shape⟩ := bareElement?_eq_some bare
      obtain ⟨name', shape'⟩ := bareElement?_eq_some bare'
      have same := choice member member' shape shape' sameCategory'.symm
      rw [sorted, searched, same]
  | collection _ _ => rfl
  | arrow _ _ => rfl
  | multiBinder _ => rfl

/-- **The deterministic search is the special case** at a cut: a deterministic choice gives every
bare carrier of the kind at the category the one element sort. -/
theorem cutSortChecked_eq {language : LanguageDef.Source} (choice : CollectionChoiceDeterministic language)
    {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String}
    (formed : Formed language s (.collection ct elems rest)) (base : BaseSort s) :
    cutSortChecked language s ct elems unit = cutSort language s ct unit := by
  obtain ⟨category, sort⟩ := base
  have same := elementSortChecked_eq choice formed
  have own : (elementSort language s ct).map Prod.snd = some s.2 →
      ownSortCarriers language category ct = true := by
    intro ownSort
    obtain ⟨found, element, member, sameCategory, bare, sorted⟩ := element_found_checked formed sort
    rw [← same, sorted] at ownSort
    have elementOwn : element = .base category := by simpa [sort] using ownSort
    obtain ⟨name, shape⟩ := bareElement?_eq_some bare
    refine List.all_eq_true.mpr fun rule member' => ?_
    by_cases sameCat : rule.category = category
    · cases bare' : bareElement? ct rule with
      | none => simp
      | some e =>
          obtain ⟨name', shape'⟩ := bareElement?_eq_some bare'
          have agree := choice member' member shape' shape (sameCat.trans sameCategory.symm)
          simp [agree, elementOwn]
    · simp [sameCat]
  simp only [cutSortChecked, cutSort, sort, same]
  by_cases searched : (elementSort language s ct).map Prod.snd = some (.base category) ∧
      unitFormedAt language s unit = true
  · have checked : (elementSort language s ct).map Prod.snd = some (.base category) ∧
        ownSortCarriers language category ct = true ∧ unitFormedAt language s unit = true :=
      ⟨searched.1, own (by rw [sort]; exact searched.1), searched.2⟩
    rw [ite_eq_left checked, ite_eq_left searched]
  · have notChecked : ¬ ((elementSort language s ct).map Prod.snd = some (.base category) ∧
        ownSortCarriers language category ct = true ∧ unitFormedAt language s unit = true) :=
      fun both => searched ⟨both.1, both.2.2⟩
    rw [ite_eq_right notChecked, ite_eq_right searched]

/-! ## The deterministic theorems are corollaries -/

section

variable {language : LanguageDef.Source} (deterministic : Deterministic language)
include deterministic

theorem framesChecked_argument_eq {s : Index} {c : String} {args : List Pattern} (i : Nat)
    (formed : Formed language s (.apply c args)) :
    (framesChecked language).argument s c args i = (frames language).argument s c args i := by
  show ((FrameSet.declared language).argument () c args i).bind
      (fun _ => argumentSortChecked language s c args i) =
    ((FrameSet.declared language).argument () c args i).bind (fun _ => argumentSort language s c i)
  rw [argumentSortChecked_eq deterministic.label i formed]

theorem framesChecked_port_eq {s : Index} {c : String} {args : List Pattern} (i : Nat)
    (formed : Formed language s (.apply c args)) :
    (framesChecked language).port s c args i = (frames language).port s c args i := by
  show ((FrameSet.declared language).port () c args i).bind
      (fun _ => portSortChecked language s c args i) =
    ((FrameSet.declared language).port () c args i).bind (fun _ => portSort language s c i)
  rw [portSortChecked_eq deterministic.label i formed]

theorem framesChecked_element_eq {s : Index} {ct : CollType} {elems : List Pattern}
    {rest : Option String} (i : Nat) (formed : Formed language s (.collection ct elems rest)) :
    (framesChecked language).element s ct elems rest i = (frames language).element s ct elems rest i := by
  show ((FrameSet.declared language).element () ct elems rest i).bind
      (fun _ => elementSortChecked language s ct elems) =
    ((FrameSet.declared language).element () ct elems rest i).bind (fun _ => elementSort language s ct)
  rw [elementSortChecked_eq deterministic.collection formed]

theorem framesChecked_group_eq {s : Index} {ct : CollType} {elems : List Pattern} {rest : Option String}
    (formed : Formed language s (.collection ct elems rest)) (base : BaseSort s) :
    (framesChecked language).group s ct elems rest = (frames language).group s ct elems rest := by
  show ((FrameSet.declared language).group () ct elems rest).bind
      (fun cut => cutSortChecked language s ct elems cut.1) =
    ((FrameSet.declared language).group () ct elems rest).bind (fun cut => cutSort language s ct cut.1)
  cases (FrameSet.declared language).group () ct elems rest with
  | none => rfl
  | some cut => exact cutSortChecked_eq deterministic.collection formed base

/-- **Under determinism a checked step is a searched step**, from a formed term. -/
theorem sortedFramed_of_checked {root : Index → Pattern → Pattern → Prop} {s : Index} {a b : Pattern}
    (step : SortedFramed (framesChecked language) root s a b) :
    Formed language s a → SortedFramed (frames language) root s a b := by
  induction step with
  | root contracts => exact fun _ => .root contracts
  | argument frame at' _ ih =>
      intro formed
      exact .argument ((framesChecked_argument_eq deterministic _ formed).symm.trans frame) at'
        (ih (argument_content_checked formed frame at'))
  | port avoid frame at' binder _ ih =>
      intro formed
      obtain ⟨avoid', bodies⟩ := port_content_checked formed frame at' binder
      exact .port (avoid ++ avoid') ((framesChecked_port_eq deterministic _ formed).symm.trans frame) at'
        binder fun xs length nodup fresh =>
          ih xs length nodup (fun name member inside => fresh name member (List.mem_append_left _ inside))
            (bodies xs length nodup fun name member inside =>
              fresh name member (List.mem_append_right _ inside))
  | element frame at' _ ih =>
      intro formed
      exact .element ((framesChecked_element_eq deterministic _ formed).symm.trans frame) at'
        (ih (element_content_checked formed frame at'))
  | keep frame at' _ ih =>
      intro formed
      exact .keep ((framesChecked_element_eq deterministic _ formed).symm.trans frame) at'
        (ih (element_content_checked formed frame at'))
  | group frame notVec cut contracts =>
      intro formed
      obtain ⟨-, ⟨category, sort, -⟩, -, -⟩ := framesChecked_group frame
      exact .group ((framesChecked_group_eq deterministic formed ⟨category, sort⟩).symm.trans frame)
        notVec cut contracts
  | segment frame segment contracts =>
      intro formed
      obtain ⟨-, ⟨category, sort, -⟩, -, -⟩ := framesChecked_group frame
      exact .segment ((framesChecked_group_eq deterministic formed ⟨category, sort⟩).symm.trans frame)
        segment contracts

/-- **Theorem A: a declared framed step from a formed term is sorted.** On a term formed at a base
sort, an unsorted framed step over the declared frames is a sorted framed step at that sort, over
the authored signature's frames. Under determinism this is the checked Theorem A. -/
theorem sortedFramed_of_framed (check : declaredSortedCheck language = true)
    {root : Pattern → Pattern → Prop} {a b : Pattern}
    (step : Framed (FrameSet.declared language) root a b) {s : Index} (base : BaseSort s)
    (formed : Formed language s a) : SortedFramed (frames language) (fun _ => root) s a b :=
  sortedFramed_of_checked deterministic (sortedFramed_of_framed_checked check step base formed) formed

/-- **Theorem B: a firing keeps formation and is a conversion.** A framed step over the declared
frames, rooted in the authored steps, from a term formed at a base sort ends at a term formed at
that sort, fibred-converted to the start. -/
theorem framed_formed (check : declaredSortedCheck language = true) (base : BasePremiseEvaluator)
    (noSets : ∀ s elems rest i, (frames language).element s .hashSet elems rest i = none)
    {s : Index} (baseSort : BaseSort s) {a b : Pattern} (ha : Formed language s a)
    (step : Framed (FrameSet.declared language) (sortedRoot base language) a b) :
    ∃ hb : Formed language s b, Conversion ((signature language deterministic).declaration
      ((signature language deterministic).induced (laws base language))) s ⟨a, ha⟩ ⟨b, hb⟩ :=
  (signature language deterministic).framed_conversion
    ((signature language deterministic).induced (laws base language))
    (root := fun _ => sortedRoot base language)
    (fun contracts formed => sortedStep_preserves (contracts _ formed))
    (fun hr _ contracts => ⟨rfl, hr, contracts _ hr⟩)
    (fun _ _ _ _ dependent _ _ => by cases dependent)
    noSets (sortedFramed_of_framed deterministic check step baseSort ha) ha

/-- **The addressed firing keeps formation**, at any address. -/
theorem framedAt_formed (check : declaredSortedCheck language = true) (base : BasePremiseEvaluator)
    (noSets : ∀ s elems rest i, (frames language).element s .hashSet elems rest i = none)
    {s : Index} (baseSort : BaseSort s) {a b : Pattern}
    {p : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions.Address}
    (ha : Formed language s a)
    (step : FramedAt (FrameSet.declared language) (sortedRoot base language) a p b) :
    ∃ hb : Formed language s b, Conversion ((signature language deterministic).declaration
      ((signature language deterministic).induced (laws base language))) s ⟨a, ha⟩ ⟨b, hb⟩ :=
  framed_formed deterministic check base noSets baseSort ha (framed_of_framedAt step)

end

/-! ## Axiom audit -/

#print axioms checkedRule_spec
#print axioms element_refill_checked
#print axioms port_refill_checked
#print axioms cut_refill_checked
#print axioms signatureChecked
#print axioms bridge_checked
#print axioms sortedFramed_of_framed_checked
#print axioms framed_formed_checked
#print axioms framedAt_formed_checked
#print axioms argumentSortChecked_eq
#print axioms portSortChecked_eq
#print axioms elementSortChecked_eq
#print axioms cutSortChecked_eq
#print axioms sortedFramed_of_checked
#print axioms sortedFramed_of_framed
#print axioms framed_formed
#print axioms framedAt_formed

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
