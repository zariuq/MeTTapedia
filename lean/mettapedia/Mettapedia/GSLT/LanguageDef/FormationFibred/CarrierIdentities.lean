module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AddressedFormation
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSites

/-!
# Carriers identified by declaration

The guards of the authored signature find a constructor by its label, and a collection's carrier by
its category and kind. They need determinism (`Deterministic`) to know that what they find is what
types the term. A witness can name the carrier instead (`GeneralTypedSites.TypingFrame`):
* an application, by its constructor's declaration ordinal;
* a collection, by its collection type (`directCollection`) or by the ordinal of the bare collection
  constructor that types it (`authoredCollection`).

Then no determinism is needed.
* **Formation is formation via a named carrier.** A collection is formed exactly when it is formed
  via some carrier (`formed_collection_iff`), and an application exactly when it is formed via some
  declaration (`formed_apply_iff`).
* **Content and refilling are read from the carrier**, for collections (`member_formed_via`,
  `refill_via`) and for applications (`argument_formed_via`).
* **Determinism is the special case**: where the language is deterministic, the guards' search finds
  the named carrier's sorts (`elementSort_eq_via`, `argumentSort_eq_via`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.Control (FrameSet FramedAt binderOf withBody packPart exists_fresh_names)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (extend openNames openContext_typed_iff openNames_shape)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice Laws)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Take partOf restOf)

/-! ## Collections -/

/-- **A collection formed via its carrier**: the carrier the witness names declares the element
type, and the members are formed there. -/
def CollectionVia (language : LanguageDef.Source) (s : Index) (kind : CollType) (elems : List Pattern)
    (rest : Option String) (frame : TypingFrame) (element : TypeExpr) : Prop :=
  CollectionCarrier.Declares language.terms kind s.2 frame element ∧
    (∀ x ∈ elems, Formed language (s.1, element) x) ∧ rest.isNone = true

/-- **Formation of a collection is formation via a named carrier.** -/
theorem formed_collection_iff {language : LanguageDef.Source} {s : Index} {kind : CollType}
    {elems : List Pattern} {rest : Option String} :
    Formed language s (.collection kind elems rest) ↔
      ∃ frame element, CollectionVia language s kind elems rest frame element := by
  constructor
  · rintro ⟨typed, canonical, object, inScope⟩
    simp only [isObjectPattern, Bool.and_eq_true] at object
    have members : ∀ element, ElementsHaveType language s.1 [] elems element →
        ∀ x ∈ elems, Formed language (s.1, element) x := fun element typed x member => by
      obtain ⟨_, at'⟩ := List.mem_iff_getElem?.mp member
      exact ⟨typed.element_at at', canonicalList_iff.mp canonical x member,
        objectList_iff.mp object.2 x member, scopedList_iff.mp inScope x member⟩
    rcases hasType_collection_inversion typed with ⟨element, sort, elemsTyped⟩ |
        ⟨rule, name, element, member, shape, sort, elemsTyped⟩
    · exact ⟨.directCollection kind, element, ⟨rfl, sort⟩, members element elemsTyped, object.1⟩
    · obtain ⟨d, at'⟩ := List.mem_iff_getElem?.mp member
      exact ⟨.authoredCollection d, element, ⟨rule, name, at', sort, shape⟩,
        members element elemsTyped, object.1⟩
  · rintro ⟨frame, element, declares, members, restNone⟩
    have typedMembers := elements_typed (language := language) (free := s.1) (bound := [])
      (type := element) (l := elems) fun x member => (members x member).1
    refine ⟨?_, canonicalList_iff.mpr fun x member => (members x member).2.1, ?_,
      scopedList_iff.mpr fun x member => (members x member).2.2.2⟩
    · cases frame with
      | directCollection actual =>
          obtain ⟨rfl, sort⟩ := declares
          rw [sort]
          exact .collection typedMembers
      | authoredCollection d =>
          obtain ⟨rule, parameter, at', sort, shape⟩ := declares
          rw [sort]
          exact .collectionConstructor (List.mem_of_getElem? at') shape typedMembers
      | _ => exact declares.elim
    · simp only [isObjectPattern, Bool.and_eq_true]
      exact ⟨restNone, objectList_iff.mpr fun x member => (members x member).2.2.1⟩

/-- **The element sort read from the carrier.** -/
def elementSortVia (language : LanguageDef.Source) (s : Index) (kind : CollType) (frame : TypingFrame) :
    Option Index :=
  (CollectionCarrier.elementType? language.terms kind s.2 frame).map (s.1, ·)

theorem elementSortVia_of_via {language : LanguageDef.Source} {s : Index} {kind : CollType}
    {elems : List Pattern} {rest : Option String} {frame : TypingFrame} {element : TypeExpr}
    (via : CollectionVia language s kind elems rest frame element) :
    elementSortVia language s kind frame = some (s.1, element) := by
  simp [elementSortVia, CollectionCarrier.elementType?_eq_some_iff.mpr via.1]

/-- **A member is formed at the carrier's element sort.** -/
theorem member_formed_via {language : LanguageDef.Source} {s : Index} {kind : CollType}
    {elems : List Pattern} {rest : Option String} {frame : TypingFrame} {element : TypeExpr}
    (via : CollectionVia language s kind elems rest frame element) {x : Pattern} (member : x ∈ elems) :
    Formed language (s.1, element) x :=
  via.2.1 x member

/-- **Refilling a member** with a term formed at the carrier's element sort keeps the collection
formed via the same carrier. -/
theorem refill_via {language : LanguageDef.Source} {s : Index} {kind : CollType} {elems : List Pattern}
    {rest : Option String} {frame : TypingFrame} {element : TypeExpr}
    (via : CollectionVia language s kind elems rest frame element) (i : Nat) {y : Pattern}
    (formed : Formed language (s.1, element) y) :
    CollectionVia language s kind (elems.set i y) rest frame element :=
  ⟨via.1, forall_mem_set via.2.1 formed, via.2.2⟩

/-- **Determinism is the special case.** Where collection choice is deterministic, the guard's search
at a base sort finds the element sort of every carrier that types the collection. -/
theorem elementSort_eq_via {language : LanguageDef.Source} (choice : CollectionChoiceDeterministic language)
    {s : Index} {kind : CollType} {elems : List Pattern} {rest : Option String} {frame : TypingFrame}
    {element : TypeExpr} (base : BaseSort s) (via : CollectionVia language s kind elems rest frame element) :
    elementSort language s kind = some (s.1, element) := by
  obtain ⟨category, sort⟩ := base
  cases frame with
  | directCollection _ =>
      obtain ⟨_, sort'⟩ := via.1
      rw [sort] at sort'
      cases sort'
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', sort', shape⟩ := via.1
      have bare : bareElement? kind rule = some element := by simp [bareElement?, shape]
      obtain ⟨found, element', -, foundMember, sameCategory, bare', sorted⟩ :=
        element_found (List.mem_of_getElem? at') bare sort'
      obtain ⟨name', shape'⟩ := bareElement?_eq_some bare'
      have same := choice (List.mem_of_getElem? at') foundMember shape shape' sameCategory.symm
      rw [sorted, same]
  | _ => exact via.1.elim

/-! ## Applications -/

/-- **An application formed via its declaration**: the constructor the witness names by its ordinal
has the application's label and the occurrence's category, and types its arguments. -/
def ApplicationVia (language : LanguageDef.Source) (s : Index) (c : String) (args : List Pattern)
    (declaration : Nat) (rule : GrammarRule) : Prop :=
  language.terms[declaration]? = some rule ∧ rule.label = c ∧ s.2 = .base rule.category ∧
    ¬ UsesBareCollection rule ∧ ArgumentsHaveTypes language s.1 [] args rule.params ∧
    Pattern.hasCanonicalBinderMetadataList args = true ∧ isObjectPatternList args = true ∧
    Pattern.isWellScopedListAt 0 args = true

/-- **Formation of an application is formation via a named declaration.** -/
theorem formed_apply_iff {language : LanguageDef.Source} {s : Index} {c : String} {args : List Pattern} :
    Formed language s (.apply c args) ↔ ∃ declaration rule, ApplicationVia language s c args declaration rule := by
  constructor
  · rintro ⟨typed, canonical, object, inScope⟩
    obtain ⟨rule, member, label, notBare, sort, arguments⟩ := hasType_apply_inversion typed
    obtain ⟨d, at'⟩ := List.mem_iff_getElem?.mp member
    exact ⟨d, rule, at', label.symm, sort, notBare, arguments, canonical, object, inScope⟩
  · rintro ⟨d, rule, at', label, sort, notBare, arguments, canonical, object, inScope⟩
    refine ⟨?_, canonical, object, inScope⟩
    rw [sort, ← label]
    exact .constructor (List.mem_of_getElem? at') notBare arguments

/-- **The argument sort read from the declaration.** -/
def argumentSortVia (language : LanguageDef.Source) (s : Index) (declaration i : Nat) : Option Index :=
  (language.terms[declaration]?).bind fun rule =>
    match rule.params[i]? with
    | some (.simple _ type) => some (s.1, type)
    | _ => none

/-- **An argument is formed at the sort its declaration gives.** -/
theorem argument_formed_via {language : LanguageDef.Source} {s s' : Index} {c : String}
    {args : List Pattern} {declaration : Nat} {rule : GrammarRule} {i : Nat} {x : Pattern}
    (via : ApplicationVia language s c args declaration rule)
    (sort : argumentSortVia language s declaration i = some s') (at' : args[i]? = some x) :
    Formed language s' x := by
  obtain ⟨found, -, -, -, arguments, canonical, object, inScope⟩ := via
  simp only [argumentSortVia, found, Option.bind_some] at sort
  split at sort
  · rename_i name type param
    cases sort
    obtain ⟨argument, expected, found', expectedType, -, argumentTyped⟩ := arguments.argument_at param
    rw [at'] at found'
    cases found'
    cases expectedType
    have inside := List.mem_of_getElem? at'
    exact ⟨argumentTyped, canonicalList_iff.mp canonical x inside, objectList_iff.mp object x inside,
      scopedList_iff.mp inScope x inside⟩
  · cases sort

/-- **Determinism is the special case.** Where labels are deterministic, the guard's search finds the
argument sort of the declaration that types the application. -/
theorem argumentSort_eq_via {language : LanguageDef.Source} (label : LabelDeterministic language)
    {s : Index} {c : String} {args : List Pattern} {declaration : Nat} {rule : GrammarRule} (i : Nat)
    (via : ApplicationVia language s c args declaration rule) :
    argumentSort language s c i = argumentSortVia language s declaration i := by
  obtain ⟨found, sameLabel, sort, -⟩ := via
  have located : language.terms.find? (·.label == c) = some rule := by
    subst sameLabel
    exact find_label label (List.mem_of_getElem? found)
  simp only [argumentSort, located, sort, argumentSortVia, found, Option.bind_some, ite_true]
  rfl

/-! ## Cuts through any carrier -/

/-- At a base sort, a collection's carrier is a bare constructor, and its element type is a base
type. -/
theorem carrier_base {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
    {s : Index} {kind : CollType} {elems : List Pattern} {rest : Option String}
    {carrier : TypingFrame} {element : TypeExpr} (base : BaseSort s)
    (via : CollectionVia language s kind elems rest carrier element) : BaseSort (s.1, element) := by
  obtain ⟨category, sort⟩ := base
  cases carrier with
  | directCollection _ =>
      obtain ⟨_, sort'⟩ := via.1
      rw [sort] at sort'
      cases sort'
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', -, shape⟩ := via.1
      have bare : bareElement? kind rule = some element := by simp [bareElement?, shape]
      have baseElement := check_elements check (List.mem_of_getElem? at') kind
      rw [bare] at baseElement
      cases element with
      | base sortName => exact ⟨sortName, rfl⟩
      | _ => simp [isBase] at baseElement
  | _ => exact via.1.elim

theorem cutUnit_of_declared {language : LanguageDef.Source} {ct : CollType} {elems : List Pattern}
    {rest unit : Option String}
    (frame : (FrameSet.declared language).group () ct elems rest = some (unit, ())) :
    FrameSet.cutUnit language ct = some unit := by
  simp only [FrameSet.declared, Option.map_eq_some_iff, Prod.mk.injEq, and_true] at frame
  obtain ⟨u, found, same⟩ := frame
  rw [found, same]

/-- **The members of a cut carrier have its own sort**, whatever carrier types it: every bare
constructor of a kind with cuts has its own category for element type. -/
theorem cut_members_formed {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
    {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String} (base : BaseSort s)
    (cutUnitSome : FrameSet.cutUnit language ct = some unit)
    (formed : Formed language s (.collection ct elems rest)) : ∀ e ∈ elems, Formed language s e := by
  obtain ⟨carrier, element, via⟩ := formed_collection_iff.mp formed
  obtain ⟨category, sort⟩ := base
  cases carrier with
  | directCollection _ =>
      obtain ⟨_, sort'⟩ := via.1
      rw [sort] at sort'
      cases sort'
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', sortRule, shape⟩ := via.1
      have bare : bareElement? ct rule = some element := by simp [bareElement?, shape]
      obtain ⟨own, -⟩ := check_cuts check cutUnitSome (List.mem_of_getElem? at') bare
      have same : element = s.2 := own.trans sortRule.symm
      intro e member
      have formedE := via.2.1 e member
      rw [same] at formedE
      exact formedE
  | _ => exact via.1.elim

/-- **The part of a cut is formed at the carrier's sort.** -/
theorem cut_part_formed {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
    {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String} (base : BaseSort s)
    (formed : Formed language s (.collection ct elems rest))
    (frame : (FrameSet.declared language).group () ct elems rest = some (unit, ()))
    {part : List Pattern} (inside : ∀ e ∈ part, e ∈ elems) : Formed language s (packPart ct unit part) := by
  have cutUnitSome := cutUnit_of_declared frame
  have members := cut_members_formed check base cutUnitSome formed
  obtain ⟨carrier, element, via⟩ := formed_collection_iff.mp formed
  obtain ⟨category, sort⟩ := base
  cases carrier with
  | directCollection _ =>
      obtain ⟨_, sort'⟩ := via.1
      rw [sort] at sort'
      cases sort'
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', sortRule, shape⟩ := via.1
      have bare : bareElement? ct rule = some element := by simp [bareElement?, shape]
      obtain ⟨own, unitOk⟩ := check_cuts check cutUnitSome (List.mem_of_getElem? at') bare
      have same : element = s.2 := own.trans sortRule.symm
      have carried : CollectionCarrier.Declares language.terms ct s.2 (.authoredCollection d) element :=
        ⟨rule, parameter, at', sortRule, shape⟩
      match part, inside with
      | [x], inside => exact members x (inside x (List.mem_singleton_self x))
      | x :: y :: more, inside =>
          exact formed_collection_iff.mpr ⟨.authoredCollection d, element, carried,
            fun e member => by rw [same]; exact members e (inside e member), rfl⟩
      | [], _ =>
          cases unit with
          | none =>
              exact formed_collection_iff.mpr ⟨.authoredCollection d, element, carried,
                (fun _ member => nomatch member), rfl⟩
          | some label =>
              cases found : language.terms.find? (·.label == label) with
              | none => simp [unitOfCategory, found] at unitOk
              | some unitRule =>
                  simp only [unitOfCategory, found, Option.any_some, Bool.and_eq_true, beq_iff_eq,
                    List.isEmpty_iff] at unitOk
                  obtain ⟨noParams, sameCategory⟩ := unitOk
                  have unitLabel : unitRule.label = label := by simpa using List.find?_some found
                  refine ⟨?_, rfl, rfl, rfl⟩
                  show HasType language s.1 [] (.apply label []) s.2
                  rw [sortRule, ← sameCategory, ← unitLabel]
                  refine .constructor (List.mem_of_find?_eq_some found) ?_ (by rw [noParams]; exact .nil)
                  rintro ⟨_, _, _, bare'⟩
                  unfold GrammarRule.bareParams at bare'
                  split at bare'
                  · rw [noParams] at bare'
                    cases bare'
                  · cases bare'
  | _ => exact via.1.elim

/-- **A contractum merged back keeps the carrier formed**: its members, and the members that stay,
have the carrier's sort. -/
theorem cut_merge_formed {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
    {s : Index} {ct : CollType} {elems : List Pattern} {rest unit : Option String} (base : BaseSort s)
    (formed : Formed language s (.collection ct elems rest))
    (frame : (FrameSet.declared language).group () ct elems rest = some (unit, ()))
    {pre post : List Pattern} (inside : ∀ e ∈ pre ++ post, e ∈ elems) {y : Pattern}
    (formedY : Formed language s y) :
    Formed language s (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest) := by
  have cutUnitSome := cutUnit_of_declared frame
  have members := cut_members_formed check base cutUnitSome formed
  obtain ⟨carrier, element, via⟩ := formed_collection_iff.mp formed
  obtain ⟨category, sort⟩ := base
  cases carrier with
  | directCollection _ =>
      obtain ⟨_, sort'⟩ := via.1
      rw [sort] at sort'
      cases sort'
  | authoredCollection d =>
      obtain ⟨rule, parameter, at', sortRule, shape⟩ := via.1
      have bare : bareElement? ct rule = some element := by simp [bareElement?, shape]
      obtain ⟨own, -⟩ := check_cuts check cutUnitSome (List.mem_of_getElem? at') bare
      have same : element = s.2 := own.trans sortRule.symm
      refine formed_collection_iff.mpr ⟨.authoredCollection d, element, via.1, fun e member => ?_, via.2.2⟩
      rw [same]
      simp only [List.mem_append] at member
      rcases member with (inPre | inSplice) | inPost
      · exact members e (inside e (List.mem_append_left _ inPre))
      · rcases mem_splice inSplice with rfl | ⟨elements, rfl, inElements⟩
        · exact formedY
        · exact cut_members_formed check ⟨category, sort⟩ cutUnitSome formedY e inElements
      · exact members e (inside e (List.mem_append_right _ inPost))
  | _ => exact via.1.elim

/-! ## Firings keep formation, carriers read from the source -/

/-- **A firing keeps formation, with no determinism.** At each node along the address, the carrier
is the declaration that types the source there. That is the declaration the checked source term
identifies: the constructor at an application, and the collection's carrier at an element or a cut.
Cuts and segments are reconstructed from the firing, and kept set members are explicit. So an
addressed firing from a term formed at a base sort ends at a term formed at that sort. -/
theorem framedAt_formed_carriers {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
    {root : Pattern → Pattern → Prop}
    (rootFormed : ∀ {s : Index} {r r' : Pattern}, root r r' → Formed language s r → Formed language s r')
    {a b : Pattern} {p : Address} (step : FramedAt (FrameSet.declared language) root a p b) :
    ∀ {s : Index}, BaseSort s → Formed language s a → Formed language s b := by
  induction step with
  | root contracts => exact fun _ formed => rootFormed contracts formed
  | @argument c args i x y p frame at' _ ih =>
      intro s _ formed
      obtain ⟨d, rule, found, label, sort, notBare, arguments, canonical, object, inScope⟩ :=
        formed_apply_iff.mp formed
      have member := List.mem_of_getElem? found
      have inside : i < rule.params.length := by
        rw [← arguments_length arguments]
        exact (List.getElem?_eq_some_iff.mp at').1
      have any : language.rewrites.any (FrameSet.argumentRule · rule.label rule.params.length i) = true := by
        rw [label, ← arguments_length arguments]
        simpa [FrameSet.declared, Mettapedia.GSLT.Control.frameIf] using frame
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
                  have hx : Formed language (s.1, .base sortName) x :=
                    argument_formed_via ⟨found, label, sort, notBare, arguments, canonical, object, inScope⟩
                      (by simp [argumentSortVia, found, param]) at'
                  obtain ⟨typedY, canonicalY, objectY, inScopeY⟩ := ih ⟨sortName, rfl⟩ hx
                  exact formed_apply_iff.mpr ⟨d, rule, found, label, sort, notBare,
                    arguments.set param trivial rfl typedY,
                    canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalY),
                    objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectY),
                    scopedList_iff.mpr (forall_mem_set (scopedList_iff.mp inScope) inScopeY)⟩
              | _ => cases simple
          | _ => cases simple
  | @port c args i b n body body' p opened₀ avoid frame at' binder _ ih =>
      intro s _ formed
      obtain ⟨d, rule, found, label, sort, notBare, arguments, canonical, object, inScope⟩ :=
        formed_apply_iff.mp formed
      have member := List.mem_of_getElem? found
      have inside : i < rule.params.length := by
        rw [← arguments_length arguments]
        exact (List.getElem?_eq_some_iff.mp at').1
      have any : language.rewrites.any (FrameSet.portRule · rule.label rule.params.length i) = true := by
        rw [label, ← arguments_length arguments]
        simp only [FrameSet.declared, Option.map_eq_some_iff] at frame
        obtain ⟨_, frame, -⟩ := frame
        simpa [Mettapedia.GSLT.Control.frameIf] using frame
      have binderCheck := check_positions check member inside
      simp only [any, Bool.not_true, Bool.false_or, Bool.and_eq_true] at binderCheck
      obtain ⟨-, binderCheck⟩ := binderCheck
      obtain ⟨parameter, selected⟩ : ∃ parameter, rule.params[i]? = some parameter :=
        Option.isSome_iff_exists.mp (by simp [inside])
      obtain ⟨argument, expected, foundArgument, parameterType, represented, argumentTyped⟩ :=
        arguments.argument_at selected
      rw [at'] at foundArgument
      cases foundArgument
      rw [selected] at binderCheck
      cases sorts : binderSorts parameter with
      | none => simp [sorts] at binderCheck
      | some pair =>
          obtain ⟨domain, codomain⟩ := pair
          simp only [Option.bind_some, sorts, Option.any_some] at binderCheck
          cases codomain with
          | base codomainName =>
              have bodyTyped := binder_body_typed sorts represented parameterType argumentTyped binder
              have inB := List.mem_of_getElem? at'
              obtain ⟨canonicalBody, objectBody⟩ := binder_body_shape binder
                (canonicalList_iff.mp canonical b inB) (objectList_iff.mp object b inB)
              -- the opened body is formed in the extended context, at every fresh choice of names
              have openedFormed : ∀ xs : List String, xs.length = n → xs.Nodup →
                  (∀ name ∈ xs, name ∉ body.freeFvarNames) →
                  Formed language (extend s.1 (xs.map fun name => (name, domain)), .base codomainName)
                    (openNames 0 xs body) := by
                intro xs length nodup fresh
                have typed := (openContext_typed_iff (bound := []) (xs.map fun name => (name, domain))
                  (by rw [entries_names]; exact nodup) (by rw [entries_names]; exact fresh)).mpr
                  (by simpa [entries_sorts length] using bodyTyped)
                simp only [List.length_nil, openContext_entries] at typed
                exact ⟨typed, (openNames_shape 0 xs body).2.trans canonicalBody,
                  (openNames_shape 0 xs body).1.trans objectBody, typed.isWellScopedAt⟩
              obtain ⟨xs, length, nodup, fresh⟩ :=
                exists_fresh_names n (avoid ++ body.freeFvarNames ++ body'.freeFvarNames)
              have fresh₁ : ∀ name ∈ xs, name ∉ avoid := fun name member inside =>
                fresh name member (List.mem_append_left _ (List.mem_append_left _ inside))
              have fresh₂ : ∀ name ∈ xs, name ∉ body.freeFvarNames := fun name member inside =>
                fresh name member (List.mem_append_left _ (List.mem_append_right _ inside))
              have fresh₃ : ∀ name ∈ xs, name ∉ body'.freeFvarNames := fun name member inside =>
                fresh name member (List.mem_append_right _ inside)
              obtain ⟨openedTyped, openedCanonical, openedObject, -⟩ :=
                ih xs length nodup fresh₁ ⟨codomainName, rfl⟩ (openedFormed xs length nodup fresh₂)
              have bodyTyped' : HasType language s.1 (List.replicate n domain) body' (.base codomainName) := by
                have back := (openContext_typed_iff (bound := []) (xs.map fun name => (name, domain))
                  (by rw [entries_names]; exact nodup) (by rw [entries_names]; exact fresh₃)).mp
                  (by simpa only [List.length_nil, openContext_entries] using openedTyped)
                simpa [entries_sorts length] using back
              obtain ⟨refilled, representedNew⟩ :=
                binder_refill_typed sorts represented parameterType binder bodyTyped'
              have canonicalBody' : body'.hasCanonicalBinderMetadata = true :=
                (openNames_shape 0 xs body').2.symm.trans openedCanonical
              have objectBody' : isObjectPattern body' = true :=
                (openNames_shape 0 xs body').1.symm.trans openedObject
              obtain ⟨canonicalNew, objectNew⟩ :=
                withBody_shape binder (canonicalList_iff.mp canonical b inB) canonicalBody' objectBody'
              have typedNew := arguments.set selected representedNew parameterType refilled
              refine formed_apply_iff.mpr ⟨d, rule, found, label, sort, notBare, typedNew,
                canonicalList_iff.mpr (forall_mem_set (canonicalList_iff.mp canonical) canonicalNew),
                objectList_iff.mpr (forall_mem_set (objectList_iff.mp object) objectNew), ?_⟩
              have whole : HasType language s.1 [] (.apply c (args.set i (withBody b body'))) s.2 := by
                rw [sort, ← label]
                exact .constructor member notBare typedNew
              exact whole.isWellScopedAt
          | _ => simp [isBase] at binderCheck
  | @consume ct elems rest i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨carrier, element, via⟩ := formed_collection_iff.mp formed
      have baseElement : BaseSort (s.1, element) := carrier_base check base via
      exact formed_collection_iff.mpr ⟨carrier, element,
        refill_via via i (ih baseElement (member_formed_via via (List.mem_of_getElem? at')))⟩
  | @keep elems rest i x y p frame at' _ ih =>
      intro s base formed
      obtain ⟨carrier, element, via⟩ := formed_collection_iff.mp formed
      have baseElement : BaseSort (s.1, element) := carrier_base check base via
      have formedY := ih baseElement (member_formed_via via (List.mem_of_getElem? at'))
      exact formed_collection_iff.mpr ⟨carrier, element, via.1,
        fun e member => (List.mem_cons.mp member).elim (fun same => same ▸ formedY) (via.2.1 e), via.2.2⟩
  | @group ct elems rest unit codes y frame _ _ contracts =>
      intro s base formed
      have part := cut_part_formed check base formed frame (part := partOf codes elems)
        (fun _ member => Signature.mem_of_mem_partOf member)
      exact cut_merge_formed check base formed frame (pre := []) (post := restOf codes elems)
        (fun _ member => Signature.mem_of_mem_restOf (by simpa using member)) (rootFormed contracts part)
  | @segment elems rest unit start len y frame _ contracts =>
      intro s base formed
      have part := cut_part_formed check base formed frame (part := (elems.drop start).take len)
        (fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member))
      exact cut_merge_formed check base formed frame (pre := elems.take start)
        (post := elems.drop (start + len))
        (fun _ member => Signature.mem_of_mem_segment_complement member) (rootFormed contracts part)

/-! ## Axiom audit -/

#print axioms formed_collection_iff
#print axioms refill_via
#print axioms elementSort_eq_via
#print axioms formed_apply_iff
#print axioms argument_formed_via
#print axioms argumentSort_eq_via
#print axioms cut_members_formed
#print axioms framedAt_formed_carriers

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
