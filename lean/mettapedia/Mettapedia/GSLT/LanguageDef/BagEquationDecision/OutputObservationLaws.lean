import Mettapedia.GSLT.LanguageDef.BagEquationDecision.SourceMatching

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.WithAuthoredEquations.AlgebraFocus.RoleAwareReadout.OutputSites

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted

/-- Induct on an accepted application read, with the parameter guards and
ordered prefix and suffix at each child available to the motive. -/
@[elab_as_elim]
private theorem readArguments_induct (language : LanguageDef) (bound : List TypeExpr)
    (declaration : Nat) (label : String) (allArguments : List Pattern)
    (P : (start : Nat) → List Pattern → List TermParam → List TypedOrigin →
      List OutputOrigin → List TypedOrigin → Prop)
    (empty : ∀ start origins, P start [] [] origins [] origins)
    (step : ∀ start argument arguments parameter parameters expected origins first afterFirst later suffix,
      matchesParameterRepresentation? parameter argument = true → parameterType? parameter = some expected →
      readAt language bound expected argument origins = some (first,afterFirst) →
      P (start + 1) arguments parameters afterFirst later suffix →
      P start (argument :: arguments) (parameter :: parameters) origins
        (first.map (fun entry =>
          {entry with site := entry.site.wrapApplication declaration label allArguments start}) ++ later) suffix)
    (start : Nat) (arguments : List Pattern) (parameters : List TermParam) (origins : List TypedOrigin)
    (entries : List OutputOrigin) (suffix : List TypedOrigin)
    (accepted : readArguments language bound declaration label allArguments start arguments parameters origins =
      some (entries,suffix)) : P start arguments parameters origins entries suffix := by
  induction arguments generalizing parameters start origins entries suffix with
  | nil =>
      cases parameters with
      | nil =>
          simp only [readArguments,Option.some.injEq,Prod.mk.injEq] at accepted
          obtain ⟨rfl,rfl⟩ := accepted
          exact empty _ _
      | cons parameter parameters => simp only [readArguments] at accepted; cases accepted
  | cons argument arguments recurse =>
      cases parameters with
      | nil => simp only [readArguments] at accepted; cases accepted
      | cons parameter parameters =>
          cases representation : matchesParameterRepresentation? parameter argument with
          | false => simp only [readArguments,representation] at accepted; cases accepted
          | true =>
              simp only [readArguments,representation,↓reduceIte] at accepted
              cases expectedRead : parameterType? parameter with
              | none => simp only [expectedRead,Option.bind_eq_bind,Option.bind_none] at accepted; cases accepted
              | some expected =>
                  simp only [expectedRead,Option.bind_eq_bind,Option.bind_some,
                    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
                  obtain ⟨⟨first,afterFirst⟩,firstRead,⟨⟨later,last⟩,laterRead,finished⟩⟩ := accepted
                  obtain ⟨rfl,rfl⟩ := Prod.mk.inj finished
                  exact step _ _ _ _ _ _ _ _ _ _ _ representation expectedRead firstRead
                    (recurse _ _ _ _ _ laterRead)

/-- Collection rows have a fixed element type. The motive receives their
exact ordered output sites and remaining source occurrences. -/
@[elab_as_elim]
private theorem readElements_induct (language : LanguageDef) (bound : List TypeExpr)
    (element : TypeExpr) (frame : TypingFrame) (kind : CollType) (allElements : List Pattern)
    (P : (start : Nat) → List Pattern → List TypedOrigin → List OutputOrigin → List TypedOrigin → Prop)
    (empty : ∀ start origins, P start [] origins [] origins)
    (step : ∀ start item elements origins first afterFirst later suffix,
      readAt language bound element item origins = some (first,afterFirst) →
      P (start + 1) elements afterFirst later suffix →
      P start (item :: elements) origins
        (first.map (fun entry =>
          {entry with site := entry.site.wrapCollection frame kind allElements start}) ++ later) suffix)
    (start : Nat) (elements : List Pattern) (origins : List TypedOrigin)
    (entries : List OutputOrigin) (suffix : List TypedOrigin)
    (accepted : readElements language bound element frame kind allElements start elements origins =
      some (entries,suffix)) : P start elements origins entries suffix := by
  induction elements generalizing start origins entries suffix with
  | nil =>
      simp only [readElements,Option.some.injEq,Prod.mk.injEq] at accepted
      obtain ⟨rfl,rfl⟩ := accepted
      exact empty _ _
  | cons item elements recurse =>
      simp only [readElements,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
      obtain ⟨⟨first,afterFirst⟩,firstRead,⟨⟨later,last⟩,laterRead,finished⟩⟩ := accepted
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj finished
      exact step _ _ _ _ _ _ _ _ firstRead (recurse _ _ _ _ laterRead)

private theorem wrapped_origins (wrap : SiteData → SiteData) (entries : List OutputOrigin) :
    (entries.map (fun entry => {entry with site := wrap entry.site})).map OutputOrigin.origin =
      entries.map OutputOrigin.origin := by
  simp only [List.map_map]
  rfl

private theorem wrapped_append_account (wrap : SiteData → SiteData)
    {first later : List OutputOrigin} {origins afterFirst suffix : List TypedOrigin}
    (head : first.map OutputOrigin.origin ++ afterFirst = origins)
    (tail : later.map OutputOrigin.origin ++ suffix = afterFirst) :
    ((first.map (fun entry : OutputOrigin => {entry with site := wrap entry.site}) ++ later).map OutputOrigin.origin) ++
      suffix = origins := by
  rw [List.map_append,wrapped_origins,List.append_assoc,tail,head]

private theorem readArguments_account_of (language : LanguageDef) (bound : List TypeExpr)
    (declaration : Nat) (label : String) (allArguments : List Pattern) (arguments : List Pattern) :
    ∀ (parameterRows : List TermParam) (start : Nat) (origins : List TypedOrigin)
      (entries : List OutputOrigin) (suffix : List TypedOrigin),
      (∀ argument ∈ arguments, ∀ expected origins entries suffix,
        readAt language bound expected argument origins = some (entries,suffix) →
          entries.map OutputOrigin.origin ++ suffix = origins) →
      readArguments language bound declaration label allArguments start arguments parameterRows origins = some (entries,suffix) →
      entries.map OutputOrigin.origin ++ suffix = origins := by
  intro parameters start origins entries suffix each accepted
  revert each
  refine readArguments_induct language bound declaration label allArguments _ ?_ ?_
    start arguments parameters origins entries suffix accepted
  · intro _ _ _
    rfl
  · intro _ argument _ _ _ expected origins first afterFirst _ _ _ _ firstRead recurse each
    exact wrapped_append_account _ (each argument (.head _) expected origins first afterFirst firstRead)
      (recurse (fun item member => each item (.tail _ member)))

private theorem readElements_account_of (language : LanguageDef) (bound : List TypeExpr)
    (element : TypeExpr) (frame : TypingFrame) (kind : CollType) (allElements : List Pattern) (elements : List Pattern) :
    ∀ (start : Nat) (origins : List TypedOrigin) (entries : List OutputOrigin) (suffix : List TypedOrigin),
      (∀ item ∈ elements, ∀ origins entries suffix,
        readAt language bound element item origins = some (entries,suffix) →
          entries.map OutputOrigin.origin ++ suffix = origins) →
      readElements language bound element frame kind allElements start elements origins = some (entries,suffix) →
      entries.map OutputOrigin.origin ++ suffix = origins := by
  intro start origins entries suffix each accepted
  revert each
  refine readElements_induct language bound element frame kind allElements _ ?_ ?_
    start elements origins entries suffix accepted
  · intro _ _ _
    rfl
  · intro _ item _ origins first afterFirst _ _ firstRead recurse each
    exact wrapped_append_account _ (each item (.head _) origins first afterFirst firstRead)
      (recurse (fun value member => each value (.tail _ member)))

private theorem after_root_account {root : OutputOrigin} {head : TypedOrigin}
    {children entries : List OutputOrigin} {remaining suffix last : List TypedOrigin}
    (headRead : root.origin = head) (returned : (root :: children,last) = (entries,suffix))
    (bodyAccount : children.map OutputOrigin.origin ++ last = remaining) :
    entries.map OutputOrigin.origin ++ suffix = head :: remaining := by
  have entriesEq := congrArg Prod.fst returned
  have suffixEq := congrArg Prod.snd returned
  change root :: children = entries at entriesEq
  change last = suffix at suffixEq
  rw [← entriesEq,← suffixEq,List.map_cons,List.cons_append,headRead,bodyAccount]

/-- A collection read keeps the type and declaration of the actual output frame. -/
private inductive CollectionReadFrame (language : LanguageDef) (kind : CollType) (origin : TypedOrigin) :
    TypeExpr → TypingFrame → TypeExpr → Prop where
  | direct (element : TypeExpr) : CollectionReadFrame language kind origin
      (.collection kind element) (.directCollection kind) element
  | authored {declaration : Nat} {rule : GrammarRule} {parameter : String} {element : TypeExpr} :
      origin.declaration = some (declaration,rule) → language.terms[declaration]? = some rule →
      rule.bareParams = [.simple parameter (.collection kind element)] →
      CollectionReadFrame language kind origin (.base rule.category) (.authoredCollection declaration) element

/-- Exact success for a collection read, including the root, its selected
typing frame, and the ordered child read and remainder. -/
private theorem readAt_collection_eq_some_iff (language : LanguageDef) (bound : List TypeExpr)
    (expected : TypeExpr) (kind : CollType) (elements : List Pattern) (rest : Option String)
    (origin : TypedOrigin) (remaining : List TypedOrigin) (entries : List OutputOrigin)
    (suffix : List TypedOrigin) :
    readAt language bound expected (.collection kind elements rest) (origin :: remaining) = some (entries,suffix) ↔
      rest = none ∧ origin.bound = bound ∧ origin.expected = some expected ∧
      origin.source.value = .collection kind elements none ∧
      ∃ frame element children, CollectionReadFrame language kind origin expected frame element ∧
        readElements language bound element frame kind elements 0 elements remaining = some (children,suffix) ∧
        entries = ⟨origin,SiteData.here bound expected (.collection kind elements none)⟩ :: children := by
  constructor
  · intro accepted
    cases rest with
    | some restName =>
        simp only [readAt,Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ite_self] at accepted
        cases accepted
    | none =>
        simp only [readAt,Option.isNone_none,↓reduceIte] at accepted
        split at accepted
        · rename_i header
          simp only [Bool.and_eq_true,beq_iff_eq] at header
          obtain ⟨⟨sameBound,sameRole⟩,sameValue⟩ := header
          refine ⟨rfl,sameBound,sameRole,sameValue,?_⟩
          cases expected with
          | collection actual element =>
              cases same : (actual == kind) with
              | false => simp only [same] at accepted; cases accepted
              | true =>
                  have equality : actual = kind := beq_iff_eq.mp same
                  subst actual
                  simp only [same,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,
                    Option.pure_def,Option.some.injEq] at accepted
                  obtain ⟨⟨children,last⟩,read,finished⟩ := accepted
                  obtain ⟨rfl,rfl⟩ := Prod.mk.inj finished
                  exact ⟨_,_,children,.direct element,read,rfl⟩
          | base category =>
              cases atOrigin : origin.declaration with
              | none => simp only [atOrigin] at accepted; cases accepted
              | some pair =>
                  obtain ⟨declaration,rule⟩ := pair
                  simp only [atOrigin] at accepted
                  split at accepted
                  · rename_i found
                    cases readType : bareCollectionElementType? rule kind (.base category) with
                    | none => simp only [readType] at accepted; cases accepted
                    | some element =>
                        obtain ⟨resultType,parameter,bare⟩ :=
                          (bareCollectionElementType?_eq_some_iff rule kind (.base category) element).mp readType
                        have equality := TypeExpr.base.inj resultType
                        subst category
                        simp only [readType,Option.bind_eq_bind,Option.bind_eq_some_iff,
                          Option.pure_def,Option.some.injEq] at accepted
                        obtain ⟨⟨children,last⟩,read,finished⟩ := accepted
                        obtain ⟨rfl,rfl⟩ := Prod.mk.inj finished
                        exact ⟨_,_,children,.authored atOrigin (beq_iff_eq.mp found) bare,read,rfl⟩
                  · cases accepted
          | arrow _ _ | multiBinder _ =>
              cases declared : origin.declaration with
              | none => simp only [declared] at accepted; cases accepted
              | some pair =>
                  obtain ⟨declaration,rule⟩ := pair
                  simp only [declared,bareCollectionElementType?,ite_self] at accepted
                  cases accepted
        · cases accepted
  · rintro ⟨rfl,sameBound,sameRole,sameValue,frame,element,children,admitted,read,rfl⟩
    cases admitted with
    | direct =>
        simp only [readAt,sameBound,sameRole,sameValue,beq_self_eq_true,Bool.and_self,
          ↓reduceIte,Option.isNone_none,Option.bind_eq_bind,read,Option.bind_some,Option.pure_def]
    | @authored declaration rule parameter element atOrigin declared bare =>
        have readType : bareCollectionElementType? rule kind (.base rule.category) = some element :=
          (bareCollectionElementType?_eq_some_iff rule kind (.base rule.category) element).mpr ⟨rfl,parameter,bare⟩
        simp only [readAt,sameBound,sameRole,sameValue,beq_self_eq_true,Bool.and_self,
          ↓reduceIte,Option.isNone_none,atOrigin,declared,readType,Option.bind_eq_bind,
          read,Option.bind_some,Option.pure_def]

/-- Local value typing is indexed by the role and complete bound context
stored at the actual original visit. It supplies no output zipper. -/
def LocallyTyped (language : LanguageDef) (free : FreeTypeContext)
    (origins : List TypedOrigin) : Prop :=
  ∀ origin ∈ origins, ∀ expected, origin.expected = some expected →
    HasType language free origin.bound origin.source.value expected

private theorem locallyTyped_suffix {language : LanguageDef} {free : FreeTypeContext}
    {first suffix origins : List TypedOrigin}
    (account : first ++ suffix = origins) (typed : LocallyTyped language free origins) :
    LocallyTyped language free suffix := by
  intro origin member expected role
  exact typed origin (account ▸ List.mem_append_right first member) expected role

private theorem readAt_header (language : LanguageDef) (bound : List TypeExpr) (expected : TypeExpr)
    (target : Pattern) {origins : List TypedOrigin} {entries : List OutputOrigin} {suffix : List TypedOrigin}
    (accepted : readAt language bound expected target origins = some (entries,suffix)) :
    ∃ origin remaining, origins = origin :: remaining ∧
      origin.bound = bound ∧ origin.expected = some expected ∧ origin.source.value = target := by
  cases origins with
  | nil => simp only [readAt] at accepted; cases accepted
  | cons origin remaining =>
      simp only [readAt] at accepted
      split at accepted
      · rename_i header
        have parsed : origin.bound = bound ∧ origin.expected = some expected ∧ origin.source.value = target := by
          simpa only [Bool.and_eq_true,beq_iff_eq,and_assoc] using header
        exact ⟨origin,remaining,rfl,parsed⟩
      · cases accepted

/-- A successfully read subtree uses precisely the next record's local
context and role. No uniqueness of typing derivations is assumed. -/
theorem readAt_target_typed (language : LanguageDef) (free : FreeTypeContext)
    (bound : List TypeExpr) (expected : TypeExpr) (target : Pattern)
    {origins : List TypedOrigin} {entries : List OutputOrigin} {suffix : List TypedOrigin}
    (typed : LocallyTyped language free origins)
    (accepted : readAt language bound expected target origins = some (entries,suffix)) :
    HasType language free bound target expected := by
  obtain ⟨origin,remaining,rfl,boundRead,roleRead,valueRead⟩ := readAt_header language bound expected target accepted
  have localTyping := typed origin (.head _) expected roleRead
  rw [boundRead,valueRead] at localTyping
  exact localTyping

/-- Every successful read of this child consumes an ordered prefix of origins. -/
private abbrev ReadAtAccounts (language : LanguageDef) (bound : List TypeExpr)
    (target : Pattern) : Prop :=
  ∀ expected origins entries suffix,
    readAt language bound expected target origins = some (entries,suffix) →
    entries.map OutputOrigin.origin ++ suffix = origins

private theorem readArguments_target_typed
    (language : LanguageDef) (free : FreeTypeContext) (bound : List TypeExpr)
    (declaration : Nat) (label : String) (allArguments : List Pattern) (arguments : List Pattern) :
    ∀ (parameterRows : List TermParam) (start : Nat) (origins : List TypedOrigin)
      (entries : List OutputOrigin) (suffix : List TypedOrigin),
      (∀ argument ∈ arguments, ReadAtAccounts language bound argument) →
      LocallyTyped language free origins →
      readArguments language bound declaration label allArguments start arguments parameterRows origins = some (entries,suffix) →
      ArgumentsHaveTypes language free bound arguments parameterRows := by
  intro parameters start origins entries suffix childAccount typed accepted
  revert childAccount typed
  refine readArguments_induct language bound declaration label allArguments _ ?_ ?_
    start arguments parameters origins entries suffix accepted
  · intro _ _ _ _
    exact .nil
  · intro _ argument _ parameter _ expected origins first afterFirst _ _ representation parameterRead firstRead recurse childAccount typed
    have consumed := childAccount argument (.head _) expected origins first afterFirst firstRead
    exact .cons ((matchesParameterRepresentation?_eq_true_iff parameter argument).mp representation)
      parameterRead (readAt_target_typed language free bound expected argument typed firstRead)
      (recurse (fun other member => childAccount other (.tail _ member))
        (locallyTyped_suffix consumed typed))

private theorem readElements_target_typed
    (language : LanguageDef) (free : FreeTypeContext) (bound : List TypeExpr)
    (element : TypeExpr) (frame : TypingFrame) (kind : CollType) (allElements : List Pattern) (elements : List Pattern) :
    ∀ (start : Nat) (origins : List TypedOrigin) (entries : List OutputOrigin) (suffix : List TypedOrigin),
      (∀ item ∈ elements, ReadAtAccounts language bound item) →
      LocallyTyped language free origins →
      readElements language bound element frame kind allElements start elements origins = some (entries,suffix) →
      ElementsHaveType language free bound elements element := by
  intro start origins entries suffix childAccount typed accepted
  revert childAccount typed
  refine readElements_induct language bound element frame kind allElements _ ?_ ?_
    start elements origins entries suffix accepted
  · intro _ _ _ _
    exact .nil bound element
  · intro _ item _ origins first afterFirst _ _ firstRead recurse childAccount typed
    have consumed := childAccount item (.head _) element origins first afterFirst firstRead
    exact .cons (readAt_target_typed language free bound element item typed firstRead)
      (recurse (fun other member => childAccount other (.tail _ member))
        (locallyTyped_suffix consumed typed))

/-- The actual normalization trace supplies local typing for every survivor
from its independently typed original visit and the checked role reducer. -/
theorem reduceAtTagged_survivors_locallyTyped
    {laws : List Laws} {language : LanguageDef}
    (checked : checkBareHomogeneous laws language = true)
    (domains : List TypeExpr) (free : FreeTypeContext) (source : Pattern)
    {bound : List TypeExpr} {expected : TypeExpr}
    (sourceTyped : HasType language free bound source expected)
    (object : isObjectPattern source = true) :
    LocallyTyped language free
      (reduceAtTagged laws domains language free bound source expected).survivors := by
  intro origin member role roleRead
  have account := reduceAtTagged_source_account laws domains language free source bound expected
  have visited : origin ∈ (reduceAtTagged laws domains language free bound source expected).visited :=
    account.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ member))
  obtain ⟨actual,actualRead,originalTyped,valueRead,_⟩ :=
    reduceAtTagged_visits_typedAt laws domains language free source sourceTyped object origin visited
  have actualEq : actual = role := Option.some.inj (actualRead.symm.trans roleRead)
  subst actual
  have normalized := reduceAt_hasType checked domains origin.source.original originalTyped.focus_typed
  rw [← valueRead] at normalized
  exact normalized

open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence

/-- Local readback metadata relates the output focus to its unchanged
original visit. It does not identify the two structural addresses. -/
def HeaderMatches (entry : OutputOrigin) : Prop :=
  entry.site.focus = entry.origin.source.value ∧
  entry.site.focusBound = entry.origin.bound ∧
  entry.origin.expected = some entry.site.focusType

/-- Output support uses the existing independently licensed typed-site
judgment, including its declaration positions and complete binder context. -/
def Supported (language : LanguageDef) (free : FreeTypeContext) (bound : List TypeExpr)
    (expected : TypeExpr) (target : Pattern) (entry : OutputOrigin) : Prop :=
  Licensed language free OperationalPermissions.all bound expected target entry.site ∧ HeaderMatches entry

private theorem suffix_head {α : Type} {all : List α} {start : Nat} {head : α} {tail : List α}
    (remaining : all.drop start = head :: tail) : all[start]? = some head := by
  have atZero := congrArg (fun items => items[0]?) remaining
  simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using atZero

private theorem suffix_tail {α : Type} {all : List α} {start : Nat} {head : α} {tail : List α}
    (remaining : all.drop start = head :: tail) : all.drop (start + 1) = tail := by
  have afterHead := congrArg (List.drop 1) remaining
  simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using afterHead

private theorem object_at_row {rows : List Pattern} {index : Nat} {item : Pattern}
    (objects : isObjectPatternList rows = true) (atIndex : rows[index]? = some item) :
    isObjectPattern item = true := by
  simp only [CanonicalBags.isObjectPatternList_eq_all,List.all_eq_true] at objects
  exact objects item (List.mem_of_getElem? atIndex)

private theorem readArguments_supported_of
    (language : LanguageDef) (free : FreeTypeContext) (bound : List TypeExpr)
    (declaration : Nat) (label : String) (allArguments : List Pattern) (allParameters : List TermParam)
    (parentType : TypeExpr) (parent : Pattern)
    (objects : isObjectPatternList allArguments = true)
    (outer : ∀ index argument parameter expected inner,
      allArguments[index]? = some argument → allParameters[index]? = some parameter →
      parameterType? parameter = some expected →
      Licensed language free OperationalPermissions.all bound expected argument inner →
      Licensed language free OperationalPermissions.all bound parentType parent
        (inner.wrapApplication declaration label allArguments index))
    (arguments : List Pattern) :
    ∀ (parameterRows : List TermParam) (start : Nat) (origins : List TypedOrigin)
      (entries : List OutputOrigin) (suffix : List TypedOrigin),
      allArguments.drop start = arguments → allParameters.drop start = parameterRows →
      (∀ argument ∈ arguments, ReadAtAccounts language bound argument) →
      (∀ argument ∈ arguments, ∀ expected origins entries suffix,
        isObjectPattern argument = true → LocallyTyped language free origins →
        readAt language bound expected argument origins = some (entries,suffix) →
        ∀ entry ∈ entries, Supported language free bound expected argument entry) →
      LocallyTyped language free origins →
      readArguments language bound declaration label allArguments start arguments parameterRows origins = some (entries,suffix) →
      ∀ entry ∈ entries, Supported language free bound parentType parent entry := by
  intro parameters start origins entries suffix argumentSuffix parameterSuffix childAccount each typed accepted
  revert argumentSuffix parameterSuffix childAccount each typed
  refine readArguments_induct language bound declaration label allArguments _ ?_ ?_
    start arguments parameters origins entries suffix accepted
  · intro _ _ _ _ _ _ _ entry member
    cases member
  · intro start argument _ parameter _ expected origins first afterFirst _ _ _ parameterRead firstRead recurse
      argumentSuffix parameterSuffix childAccount each typed entry member
    rcases List.mem_append.mp member with inFirst | inLater
    · obtain ⟨child,childMember,rfl⟩ := List.mem_map.mp inFirst
      have atArgument := suffix_head argumentSuffix
      have atParameter := suffix_head parameterSuffix
      obtain ⟨licensed,metadata⟩ := each argument (.head _) expected origins first afterFirst
        (object_at_row objects atArgument) typed firstRead child childMember
      exact ⟨outer start argument parameter expected child.site atArgument atParameter parameterRead licensed,metadata⟩
    · have consumed := childAccount argument (.head _) expected origins first afterFirst firstRead
      exact recurse (suffix_tail argumentSuffix) (suffix_tail parameterSuffix)
        (fun other member => childAccount other (.tail _ member))
        (fun item itemMember => each item (.tail _ itemMember))
        (locallyTyped_suffix consumed typed) entry inLater

private theorem readElements_supported_of
    (language : LanguageDef) (free : FreeTypeContext) (bound : List TypeExpr)
    (element : TypeExpr) (frame : TypingFrame) (kind : CollType) (allElements : List Pattern)
    (parentType : TypeExpr) (parent : Pattern)
    (objects : isObjectPatternList allElements = true)
    (outer : ∀ index item inner, allElements[index]? = some item →
      Licensed language free OperationalPermissions.all bound element item inner →
      Licensed language free OperationalPermissions.all bound parentType parent
        (inner.wrapCollection frame kind allElements index))
    (elements : List Pattern) :
    ∀ (start : Nat) (origins : List TypedOrigin) (entries : List OutputOrigin) (suffix : List TypedOrigin),
      allElements.drop start = elements →
      (∀ item ∈ elements, ReadAtAccounts language bound item) →
      (∀ item ∈ elements, ∀ origins entries suffix,
        isObjectPattern item = true → LocallyTyped language free origins →
        readAt language bound element item origins = some (entries,suffix) →
        ∀ entry ∈ entries, Supported language free bound element item entry) →
      LocallyTyped language free origins →
      readElements language bound element frame kind allElements start elements origins = some (entries,suffix) →
      ∀ entry ∈ entries, Supported language free bound parentType parent entry := by
  intro start origins entries suffix elementSuffix childAccount each typed accepted
  revert elementSuffix childAccount each typed
  refine readElements_induct language bound element frame kind allElements _ ?_ ?_
    start elements origins entries suffix accepted
  · intro _ _ _ _ _ _ entry member
    cases member
  · intro start item _ origins first afterFirst _ _ firstRead recurse elementSuffix childAccount each typed entry member
    rcases List.mem_append.mp member with inFirst | inLater
    · obtain ⟨child,childMember,rfl⟩ := List.mem_map.mp inFirst
      have atItem := suffix_head elementSuffix
      obtain ⟨licensed,metadata⟩ := each item (.head _) origins first afterFirst
        (object_at_row objects atItem) typed firstRead child childMember
      exact ⟨outer start item child.site atItem licensed,metadata⟩
    · have consumed := childAccount item (.head _) element origins first afterFirst firstRead
      exact recurse (suffix_tail elementSuffix)
        (fun other member => childAccount other (.tail _ member))
        (fun item member => each item (.tail _ member))
        (locallyTyped_suffix consumed typed) entry inLater

private theorem after_root_supported
    {language : LanguageDef} {free : FreeTypeContext} {bound : List TypeExpr}
    {expected : TypeExpr} {target : Pattern} {root : OutputOrigin}
    {children entries : List OutputOrigin} {last suffix : List TypedOrigin}
    (returned : (root :: children,last) = (entries,suffix))
    (rootSupported : Supported language free bound expected target root)
    (childrenSupported : ∀ entry ∈ children, Supported language free bound expected target entry) :
    ∀ entry ∈ entries, Supported language free bound expected target entry := by
  have entriesEq := congrArg Prod.fst returned
  intro entry member
  change root :: children = entries at entriesEq
  rw [← entriesEq] at member
  rcases List.mem_cons.mp member with rfl | inChildren
  · exact rootSupported
  · exact childrenSupported entry inChildren



private theorem readAt_head_supported
    (language : LanguageDef) (free : FreeTypeContext) (bound : List TypeExpr) (expected : TypeExpr)
    (target : Pattern) (origin : TypedOrigin) (remaining : List TypedOrigin)
    {entries : List OutputOrigin} {suffix : List TypedOrigin}
    (object : isObjectPattern target = true)
    (typed : LocallyTyped language free (origin :: remaining))
    (accepted : readAt language bound expected target (origin :: remaining) = some (entries,suffix)) :
    Supported language free bound expected target ⟨origin,SiteData.here bound expected target⟩ := by
  obtain ⟨head,tail,heads,boundRead,roleRead,valueRead⟩ := readAt_header language bound expected target accepted
  have headEq := (List.cons.inj heads).1
  subst head
  have localTyping := typed origin (.head _) expected roleRead
  rw [boundRead,valueRead] at localTyping
  exact ⟨.here rfl object localTyping,valueRead.symm,boundRead.symm,roleRead⟩

private theorem CollectionReadFrame.license_child {language : LanguageDef} {kind : CollType}
    {origin : TypedOrigin} {expected element : TypeExpr} {frame : TypingFrame}
    (admitted : CollectionReadFrame language kind origin expected frame element)
    (free : FreeTypeContext) (bound : List TypeExpr) (elements : List Pattern)
    (typed : ElementsHaveType language free bound elements element)
    (objects : isObjectPatternList elements = true) :
    ∀ index item inner, elements[index]? = some item →
      Licensed language free OperationalPermissions.all bound element item inner →
      Licensed language free OperationalPermissions.all bound expected (.collection kind elements none)
        (inner.wrapCollection frame kind elements index) := by
  intro index item inner selected licensed
  have permitted : kind ∈ OperationalPermissions.all.collectionKinds := by
    cases kind <;> simp [OperationalPermissions.all]
  cases admitted with
  | direct => exact .directCollection permitted typed objects selected licensed
  | authored _ declared bare =>
      exact .authoredCollection (List.mk_mem_zipIdx_iff_getElem?.mpr declared)
        bare permitted typed objects selected licensed

/-- One induction gives both the ordered account and the licensed output sites.
The account holds for every accepted read. Licensing also needs an object
pattern and independently typed original visits. -/
private theorem readAt_observations (language : LanguageDef) (target : Pattern) :
    ∀ (bound : List TypeExpr) (expected : TypeExpr) (origins : List TypedOrigin)
      (entries : List OutputOrigin) (suffix : List TypedOrigin),
      readAt language bound expected target origins = some (entries,suffix) →
      (entries.map OutputOrigin.origin ++ suffix = origins) ∧
      ∀ (free : FreeTypeContext), isObjectPattern target = true → LocallyTyped language free origins →
        ∀ entry ∈ entries, Supported language free bound expected target entry := by
  induction target using Pattern.inductionOn with
  | hbvar index | hfvar identifier =>
      intro bound expected origins entries suffix accepted
      cases origins with
      | nil => simp only [readAt] at accepted; cases accepted
      | cons origin remaining =>
          have rootSupported := fun free object typed =>
            readAt_head_supported language free bound expected _ origin remaining object typed accepted
          simp only [readAt] at accepted
          split at accepted
          · have returned := Option.some.inj accepted
            exact ⟨after_root_account rfl returned rfl, fun free object typed =>
              after_root_supported returned (rootSupported free object typed) (by intro _ member; cases member)⟩
          · cases accepted
  | happly label arguments recurse =>
      intro bound expected origins entries suffix accepted
      cases origins with
      | nil => simp only [readAt] at accepted; cases accepted
      | cons origin remaining =>
          have rootSupported := fun free object typed =>
            readAt_head_supported language free bound expected _ origin remaining object typed accepted
          simp only [readAt] at accepted
          split at accepted
          · cases declarationRead : origin.declaration with
            | none => simp only [declarationRead] at accepted; cases accepted
            | some pair =>
                obtain ⟨declaration,rule⟩ := pair
                simp only [declarationRead] at accepted
                split at accepted
                · rename_i rowChecked
                  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at rowChecked
                  obtain ⟨⟨⟨declared,labelEq⟩,expectedEq⟩,notBare⟩ := rowChecked
                  subst label
                  subst expected
                  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
                  obtain ⟨⟨children,last⟩,childRead,returned⟩ := accepted
                  have childAccount : ∀ argument ∈ arguments, ReadAtAccounts language bound argument :=
                    fun argument member expected origins entries suffix read =>
                      (recurse argument member bound expected origins entries suffix read).1
                  have account := readArguments_account_of language bound declaration rule.label arguments arguments
                    rule.params 0 remaining children last childAccount childRead
                  refine ⟨after_root_account rfl returned account, ?_⟩
                  intro free object typed
                  have remainingTyped := locallyTyped_suffix (first := [origin]) rfl typed
                  have ordinary : ¬ UsesBareCollection rule :=
                    fun bare => Bool.false_ne_true (notBare.symm.trans ((usesBareCollection?_eq_true_iff rule).mpr bare))
                  have argumentsTyped := readArguments_target_typed language free bound declaration rule.label
                    arguments arguments rule.params 0 remaining children last childAccount remainingTyped childRead
                  have childrenSupported := readArguments_supported_of language free bound declaration rule.label
                    arguments rule.params (.base rule.category) (.apply rule.label arguments)
                    (by simpa only [isObjectPattern] using object)
                    (fun index argument parameter parameterType inner selected selectedParameter parameterRead licensed =>
                      .application (List.mk_mem_zipIdx_iff_getElem?.mpr declared) ordinary argumentsTyped
                        (by simpa only [isObjectPattern] using object)
                        selected selectedParameter parameterRead (.inl rfl) licensed)
                    arguments rule.params 0 remaining children last rfl rfl childAccount
                    (fun argument member expected origins entries suffix object typed read =>
                      (recurse argument member bound expected origins entries suffix read).2 free object typed)
                    remainingTyped childRead
                  exact after_root_supported returned (rootSupported free object typed) childrenSupported
                · cases accepted
          · cases accepted
  | hlambda display body recurse =>
      intro bound expected origins entries suffix accepted
      cases origins with
      | nil => simp only [readAt] at accepted; cases accepted
      | cons origin remaining =>
          have rootSupported := fun free object typed =>
            readAt_head_supported language free bound expected _ origin remaining object typed accepted
          simp only [readAt] at accepted
          split at accepted
          · cases expected with
            | arrow domain codomain =>
                simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
                obtain ⟨⟨children,last⟩,childRead,returned⟩ := accepted
                have observed := recurse (domain :: bound) codomain remaining children last childRead
                refine ⟨after_root_account rfl returned (by rw [wrapped_origins]; exact observed.1), ?_⟩
                intro free object typed
                apply after_root_supported returned (rootSupported free object typed)
                intro entry member
                obtain ⟨child,childMember,rfl⟩ := List.mem_map.mp member
                obtain ⟨licensed,metadata⟩ := observed.2 free (by simpa only [isObjectPattern] using object)
                  (locallyTyped_suffix (first := [origin]) rfl typed) child childMember
                exact ⟨.lambda rfl licensed,metadata⟩
            | base category => cases accepted
            | collection kind element => cases accepted
            | multiBinder domain => cases accepted
          · cases accepted
  | hmultiLambda arity displays body recurse =>
      intro bound expected origins entries suffix accepted
      cases origins with
      | nil => simp only [readAt] at accepted; cases accepted
      | cons origin remaining =>
          have rootSupported := fun free object typed =>
            readAt_head_supported language free bound expected _ origin remaining object typed accepted
          simp only [readAt] at accepted
          split at accepted
          · cases expected with
            | arrow domain codomain =>
                cases domain with
                | multiBinder domain =>
                    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
                    obtain ⟨⟨children,last⟩,childRead,returned⟩ := accepted
                    have observed := recurse (List.replicate arity domain ++ bound) codomain remaining children last childRead
                    refine ⟨after_root_account rfl returned (by rw [wrapped_origins]; exact observed.1), ?_⟩
                    intro free object typed
                    apply after_root_supported returned (rootSupported free object typed)
                    intro entry member
                    obtain ⟨child,childMember,rfl⟩ := List.mem_map.mp member
                    obtain ⟨licensed,metadata⟩ := observed.2 free (by simpa only [isObjectPattern] using object)
                      (locallyTyped_suffix (first := [origin]) rfl typed) child childMember
                    exact ⟨.multiLambda rfl licensed,metadata⟩
                | base category => cases accepted
                | collection kind element => cases accepted
                | arrow first second => cases accepted
            | base category => cases accepted
            | collection kind element => cases accepted
            | multiBinder domain => cases accepted
          · cases accepted
  | hsubst body replacement bodyIH replacementIH =>
      intro bound expected origins entries suffix accepted
      cases origins <;> simp only [readAt,ite_self] at accepted <;> cases accepted
  | hcollection kind elements rest recurse =>
      intro bound expected origins entries suffix accepted
      cases origins with
      | nil => simp only [readAt] at accepted; cases accepted
      | cons origin remaining =>
          obtain ⟨rfl,_,_,_,frame,element,children,admitted,childRead,rfl⟩ :=
            (readAt_collection_eq_some_iff language bound expected kind elements rest
              origin remaining entries suffix).mp accepted
          have childAccount : ∀ item ∈ elements, ReadAtAccounts language bound item :=
            fun item member expected origins entries suffix read =>
              (recurse item member bound expected origins entries suffix read).1
          have account := readElements_account_of language bound element frame kind elements elements
            0 remaining children suffix (fun item member => childAccount item member element) childRead
          refine ⟨after_root_account rfl rfl account, ?_⟩
          intro free object typed
          have rootSupported := readAt_head_supported language free bound expected
            (.collection kind elements none) origin remaining object typed accepted
          have remainingTyped := locallyTyped_suffix (first := [origin]) rfl typed
          have objects : isObjectPatternList elements = true := by
            simpa only [isObjectPattern,Option.isNone_none,Bool.true_and] using object
          have childrenTyped := readElements_target_typed language free bound element frame
            kind elements elements 0 remaining children suffix childAccount remainingTyped childRead
          have liftChild := admitted.license_child free bound elements childrenTyped objects
          exact after_root_supported (suffix := suffix) rfl rootSupported
            (readElements_supported_of language free bound element frame kind elements expected
              (.collection kind elements none) objects liftChild elements 0 remaining children suffix rfl childAccount
              (fun item member origins entries suffix object typed read =>
                (recurse item member bound element origins entries suffix read).2 free object typed)
              remainingTyped childRead)

/-- Every successful subtree read consumes exactly its original prefix.
Neither missing entries nor equal values allow a source visit to be reused. -/
theorem readAt_account (language : LanguageDef) (target : Pattern) :
    ∀ (bound : List TypeExpr) (expected : TypeExpr) (origins : List TypedOrigin)
      (entries : List OutputOrigin) (suffix : List TypedOrigin),
      readAt language bound expected target origins = some (entries,suffix) →
        entries.map OutputOrigin.origin ++ suffix = origins := by
  intro bound expected origins entries suffix accepted
  exact (readAt_observations language target bound expected origins entries suffix accepted).1

/-- A complete read returns exactly the entries of a subtree read with no suffix. -/
private theorem readOutput_eq_some_iff (language : LanguageDef) (bound : List TypeExpr)
    (expected : TypeExpr) (trace : TaggedReduction) (entries : List OutputOrigin) :
    readOutput language bound expected trace = some entries ↔
      readAt language bound expected trace.target trace.survivors = some (entries,[]) := by
  constructor
  · intro accepted
    simp only [readOutput,Option.bind_eq_bind,Option.bind_eq_some_iff] at accepted
    obtain ⟨⟨actual,suffix⟩,read,finished⟩ := accepted
    cases suffix with
    | nil =>
        simp only [List.isEmpty_nil,↓reduceIte,Option.some.injEq] at finished
        subst entries
        exact read
    | cons head tail => simp only [List.isEmpty_cons] at finished; cases finished
  · intro read
    simp only [readOutput,read,Option.bind_eq_bind,Option.bind_some,List.isEmpty_nil,↓reduceIte]

/-- A complete readout accounts for the entire supplied survivor stream,
with no hidden suffix and no origin reconstructed from equal output values. -/
theorem readOutput_account (language : LanguageDef) (bound : List TypeExpr) (expected : TypeExpr)
    (trace : TaggedReduction) (entries : List OutputOrigin)
    (accepted : readOutput language bound expected trace = some entries) :
    entries.map OutputOrigin.origin = trace.survivors := by
  have read := (readOutput_eq_some_iff language bound expected trace entries).mp accepted
  simpa only [List.append_nil] using
    readAt_account language trace.target bound expected trace.survivors entries [] read

/-- The finite completed readout carries the complete original survivor
account, and the removed units/carriers remain separate administrations. -/
theorem readOutput_original_account
    (laws : List Laws) (domains : List TypeExpr) (language : LanguageDef)
    (free : FreeTypeContext) (source : Pattern) (bound : List TypeExpr) (expected : TypeExpr)
    (entries : List OutputOrigin)
    (accepted : readOutput language bound expected
      (reduceAtTagged laws domains language free bound source expected) = some entries) :
    let trace := reduceAtTagged laws domains language free bound source expected
    trace.visited.Perm
      (entries.map OutputOrigin.origin ++ trace.unitRemovals.map AlgebraAdministration.origin ++
        trace.carrierRemovals.map AlgebraAdministration.origin) ∧
    ((entries.map OutputOrigin.origin ++ trace.unitRemovals.map AlgebraAdministration.origin ++
      trace.carrierRemovals.map AlgebraAdministration.origin).map
        (fun origin => origin.source.address)).Nodup ∧
    (∀ entry ∈ entries, TypedOrigin.Rooted source entry.origin) := by
  dsimp only
  have readAccount := readOutput_account language bound expected _ entries accepted
  obtain ⟨partition,distinct,rooted⟩ := reduceAtTagged_original_partition laws domains language free source bound expected
  refine ⟨?_,?_,?_⟩
  · simpa only [TaggedReduction.partition,← readAccount] using partition
  · simpa only [TaggedReduction.partition,← readAccount] using distinct
  · intro entry member
    apply rooted entry.origin
    apply List.mem_append_left
    apply List.mem_append_left
    rw [← readAccount]
    exact List.mem_map.mpr ⟨entry,member,rfl⟩

/-- The finite reader constructs existing licensed output sites from exact
recorded roles. Its declaration checks and representation checks are used
in the proof; no arbitrary typing derivation is identified with a stored row. -/
theorem readAt_supported (language : LanguageDef) (free : FreeTypeContext) (target : Pattern) :
    ∀ (bound : List TypeExpr) (expected : TypeExpr) (origins : List TypedOrigin)
      (entries : List OutputOrigin) (suffix : List TypedOrigin),
      isObjectPattern target = true → LocallyTyped language free origins →
      readAt language bound expected target origins = some (entries,suffix) →
      ∀ entry ∈ entries, Supported language free bound expected target entry := by
  intro bound expected origins entries suffix object typed accepted
  exact (readAt_observations language target bound expected origins entries suffix accepted).2 free object typed

/-- Successful complete readout yields actual licensed output occurrences,
not just endpoint typings. Structural permission remains independently
selectable by a caller after this all-context readout. -/
theorem readOutput_supported (language : LanguageDef) (free : FreeTypeContext)
    (bound : List TypeExpr) (expected : TypeExpr) (trace : TaggedReduction)
    (entries : List OutputOrigin) (object : isObjectPattern trace.target = true)
    (typed : LocallyTyped language free trace.survivors)
    (accepted : readOutput language bound expected trace = some entries) :
    ∀ entry ∈ entries, Supported language free bound expected trace.target entry := by
  have read := (readOutput_eq_some_iff language bound expected trace entries).mp accepted
  exact readAt_supported language free trace.target bound expected trace.survivors entries [] object typed read

/-- The source-normalization path earns object formation and the original
visits earn local value typing. The reader then transports every returned
survivor to its actual normalized output zipper and exact typed frames. -/
theorem reduceAtTagged_readOutput_supported
    {laws : List Laws} {language : LanguageDef} {relEnv : Engine.RelationEnv}
    (checked : checkBareHomogeneous laws language = true) (authorized : SourceAlgebras laws language)
    (discipline : ReferenceStep.EquationDiscipline) (domains : List TypeExpr) (free : FreeTypeContext)
    (source : Pattern) {bound : List TypeExpr} {expected : TypeExpr}
    (good : OpenPatternWellSorted language free bound expected source)
    (entries : List OutputOrigin)
    (accepted : readOutput language bound expected
      (reduceAtTagged laws domains language free bound source expected) = some entries) :
    ∀ entry ∈ entries, Supported language free bound expected
      (reduceAtTagged laws domains language free bound source expected).target entry := by
  have path := TypedPaths.reduceAtTagged_typed_equivalent (relEnv := relEnv)
    checked authorized discipline domains free source good
  have formed := path.formed_right (TypedPaths.formed_iff_open.mpr good)
  exact readOutput_supported language free bound expected _ entries formed.object
    (reduceAtTagged_survivors_locallyTyped checked domains free source good.1 good.2.2.1) accepted

/-- Capturing a successfully read output focus keeps its recorded role and
full sorted binder prefix. This reads an actual inverse success and does
not claim that all authored equations preserve inverse-recovery success. -/
theorem reduceAtTagged_readOutput_capture
    {laws : List Laws} {language : LanguageDef} {relEnv : Engine.RelationEnv}
    (checked : checkBareHomogeneous laws language = true) (authorized : SourceAlgebras laws language)
    (discipline : ReferenceStep.EquationDiscipline) (domains : List TypeExpr) (free : FreeTypeContext)
    (source : Pattern) {bound : List TypeExpr} {expected : TypeExpr}
    (good : OpenPatternWellSorted language free bound expected source)
    (entries : List OutputOrigin)
    (accepted : readOutput language bound expected
      (reduceAtTagged laws domains language free bound source expected) = some entries)
    {entry : OutputOrigin} (member : entry ∈ entries) :
    ∃ locals, entry.site.focusBound = locals ++ bound ∧
      Admissible language free entry.site.focusBound entry.site.focusType entry.site.focus ∧
      ∀ (dependencies : List TypeExpr) (arguments : List Pattern) (indices : List Nat) (value : RuleBinding.ContextualValue),
        RuleBinding.variableSpine? locals.length arguments = some indices →
        RestAwareTyping.PartialSortedSpine dependencies locals indices →
        RuleBinding.recoverValue? dependencies bound.length locals.length arguments entry.site.focus = some value →
          value.dependencies = dependencies ∧ value.ambient = bound.length ∧
          Admissible language free (dependencies ++ bound) entry.site.focusType value.body := by
  obtain ⟨licensed,metadata⟩ := reduceAtTagged_readOutput_supported (relEnv := relEnv)
    checked authorized discipline domains free source good entries accepted entry member
  have readAccount := readOutput_account language bound expected _ entries accepted
  have survivor : entry.origin ∈ (reduceAtTagged laws domains language free bound source expected).survivors := by
    rw [← readAccount]
    exact List.mem_map.mpr ⟨entry,member,rfl⟩
  have account := reduceAtTagged_source_account laws domains language free source bound expected
  have visited : entry.origin ∈ (reduceAtTagged laws domains language free bound source expected).visited :=
    account.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ survivor))
  obtain ⟨role,locals,roleRead,boundRead,valueGood,inverse⟩ :=
    reduceAtTagged_visit_capture_readout (relEnv := relEnv) checked authorized discipline domains free source good visited
  have sameRole : role = entry.site.focusType := Option.some.inj (roleRead.symm.trans metadata.2.2)
  subst role
  refine ⟨locals,?_,?_,?_⟩
  · exact metadata.2.1.trans boundRead
  · rw [metadata.1,metadata.2.1,boundRead]
    exact valueGood
  · intro dependencies arguments indices value spineCheck spine recovered
    exact inverse dependencies arguments indices value spineCheck spine (by simpa only [metadata.1] using recovered)


end Mettapedia.GSLT.LanguageDef.BagNormalForm.WithAuthoredEquations.AlgebraFocus.RoleAwareReadout.OutputSites
