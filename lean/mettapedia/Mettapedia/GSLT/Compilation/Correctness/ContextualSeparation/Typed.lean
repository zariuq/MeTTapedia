module

public import Mettapedia.OSLF.MeTTaIL.DerivedContexts
public import Mettapedia.OSLF.MeTTaIL.ScopedPattern
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.GSLT.LanguageDef.ClosedSchemaInstantiation

/-!
# Typed one-hole contexts of a presentation

A **program** of a sort is an object pattern typed at the sort by the constructor declarations,
under no free variable and no binder (`Program`). It is ground (`Program.ground`), and being a
program is decidable (`checkProgram_iff`).

A **typed context** is checked from the root (`checkContext`). Every frame on the path to the
hole is a slot of a declared constructor: a simple argument, a binder body (one binder per
level of a telescope), an element of a collection argument, or an element of a constructor whose
only parameter is a collection, at any position. Every other argument of a frame is an object
pattern typed at its slot sort under the binders above it, so it may use a name bound on the
path to the hole and nothing else. The check is executable, and

* typed contexts take programs to programs (`checkContext_program`);
* they are closed under composition (`checkContext_comp`), since a check survives unused outer
  binders (`checkContext_weaken`).

**Binders.** Eliminating a binder level in a plugged state is eliminating it in the context and
in the program at the depth of the hole (`instantiate_fill`), substitution nodes on the path
included. A program has no loose index, so the context's binders never reach it: plugging
commutes with binder instantiation (`instantiate_fill_program`). An open program is captured
(`captured_hole`), and it is not a program (`captured_not_program`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Typed

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVarAt
  liftBVars_eq_self_of_isWellScopedAt instantiateBVarAt_eq_self_of_isWellScopedAt)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm (argumentsHaveTypes_join isObjectPatternList_iff)

variable {lang : LanguageDef.Source}

/-! ## Programs -/

/-- **A program of a sort**: an object pattern typed at the sort with no free variable and no
binder in scope. -/
def Program (lang : LanguageDef.Source) (sort : String) (p : Pattern) : Prop :=
  isObjectPattern p = true ∧ HasType lang FreeTypeContext.empty [] p (.base sort)

/-- A program is ground: no free variable, no collection rest and no loose index. -/
theorem Program.ground {sort : String} {p : Pattern} (program : Program lang sort p) :
    p.isGround = true :=
  HasType.empty_isGroundAt program.2 program.1 program.2.isWellScopedAt

/-- The executable test for being a program. -/
def checkProgram (lang : LanguageDef.Source) (sort : String) (p : Pattern) : Bool :=
  isObjectPattern p && checkHasType lang FreeTypeContext.empty [] p (.base sort)

theorem checkProgram_iff {sort : String} {p : Pattern} :
    checkProgram lang sort p = true ↔ Program lang sort p := by
  unfold checkProgram Program
  rw [Bool.and_eq_true]
  exact ⟨fun ⟨object, checked⟩ => ⟨object, checkHasType_sound checked⟩,
    fun ⟨object, typed⟩ => ⟨object, checkHasType_complete_of_object typed object⟩⟩

instance (sort : String) (p : Pattern) : Decidable (Program lang sort p) :=
  decidable_of_iff _ checkProgram_iff

/-! ## Unused outer binders -/

/-- Typing survives binders added outside the scope of a pattern. -/
theorem weaken {Γ Δ : List TypeExpr} {p : Pattern} {t : TypeExpr}
    (typed : HasType lang FreeTypeContext.empty Γ p t) :
    HasType lang FreeTypeContext.empty (Γ ++ Δ) p t := by
  have typed' : HasType lang FreeTypeContext.empty (Γ ++ []) p t := by
    rw [List.append_nil]
    exact typed
  have lifted := HasType.liftBVars_insert (inserted := Δ) typed'
  rw [List.append_nil, liftBVars_eq_self_of_isWellScopedAt typed.isWellScopedAt] at lifted
  exact lifted

theorem weaken_arguments {Γ Δ : List TypeExpr} :
    ∀ {args : List Pattern} {params : List TermParam},
      ArgumentsHaveTypes lang FreeTypeContext.empty Γ args params →
        ArgumentsHaveTypes lang FreeTypeContext.empty (Γ ++ Δ) args params
  | _, _, .nil => .nil
  | _, _, .cons representation expected argument rest =>
      .cons representation expected (weaken argument) (weaken_arguments rest)

theorem weaken_elements {Γ Δ : List TypeExpr} {t : TypeExpr} :
    ∀ {elems : List Pattern},
      ElementsHaveType lang FreeTypeContext.empty Γ elems t →
        ElementsHaveType lang FreeTypeContext.empty (Γ ++ Δ) elems t
  | _, .nil _ _ => .nil _ _
  | _, .cons head rest => .cons (weaken head) (weaken_elements rest)

theorem weaken_checkArguments {Γ Δ : List TypeExpr} {args : List Pattern}
    {params : List TermParam} (objects : isObjectPatternList args = true)
    (checked : checkArgumentsHaveTypes lang FreeTypeContext.empty Γ args params = true) :
    checkArgumentsHaveTypes lang FreeTypeContext.empty (Γ ++ Δ) args params = true :=
  checkArgumentsHaveTypes_complete_of_objects
    (weaken_arguments (checkArgumentsHaveTypes_sound_of
      (fun _ _ _ argument => checkHasType_sound argument) checked)) objects

theorem weaken_checkElements {Γ Δ : List TypeExpr} {elems : List Pattern} {t : TypeExpr}
    (objects : isObjectPatternList elems = true)
    (checked : checkElementsHaveType lang FreeTypeContext.empty Γ elems t = true) :
    checkElementsHaveType lang FreeTypeContext.empty (Γ ++ Δ) elems t = true :=
  checkElementsHaveType_complete_of_objects
    (weaken_elements (checkElementsHaveType_sound checked)) objects

/-! ## Typed contexts -/

/-- The element type of a collection type of the given kind. -/
def directElement : TypeExpr → CollType → Option TypeExpr
  | .collection actual element, kind => if actual = kind then some element else none
  | _, _ => none

theorem directElement_eq_some {expected element : TypeExpr} {kind : CollType}
    (same : directElement expected kind = some element) :
    expected = .collection kind element := by
  cases expected with
  | collection actual element' =>
      simp only [directElement] at same
      split at same
      · rename_i equal
        simp only [Option.some.injEq] at same
        rw [equal, same]
      · exact absurd same (by simp)
  | _ => simp [directElement] at same

/-- **Typed one-hole contexts, checked from the root.** `checkContext lang Γ hole expected c`:
the hole takes programs of sort `hole`, the context has type `expected` under the binders `Γ`,
every frame on the path is a slot of a declared constructor, and every other argument is an
object pattern typed at its slot under the binders above it. -/
def checkContext (lang : LanguageDef.Source) :
    List TypeExpr → String → TypeExpr → OneHoleContext → Bool
  | _, hole, expected, .hole => expected == .base hole
  | Γ, hole, expected, .apply label before inner after =>
      lang.terms.any fun rule =>
        expected == .base rule.category && rule.label == label && !usesBareCollection? rule &&
          isObjectPatternList before && isObjectPatternList after &&
          checkArgumentsHaveTypes lang FreeTypeContext.empty Γ before
            (rule.params.take before.length) &&
          checkArgumentsHaveTypes lang FreeTypeContext.empty Γ after
            (rule.params.drop (before.length + 1)) &&
          match rule.params[before.length]? with
          | some param =>
              match parameterType? param with
              | some slot => checkContext lang Γ hole slot inner
              | none => false
          | none => false
  | Γ, hole, expected, .lambda _ inner =>
      match expected with
      | .arrow (.base binder) body => checkContext lang (.base binder :: Γ) hole body inner
      | _ => false
  | Γ, hole, expected, .collection kind before inner after rest =>
      rest.isNone && isObjectPatternList before && isObjectPatternList after &&
        ((match directElement expected kind with
          | some element =>
              checkElementsHaveType lang FreeTypeContext.empty Γ before element &&
                checkElementsHaveType lang FreeTypeContext.empty Γ after element &&
                checkContext lang Γ hole element inner
          | none => false) ||
        lang.terms.any fun rule =>
          match bareCollectionElementType? rule kind expected with
          | some element =>
              checkElementsHaveType lang FreeTypeContext.empty Γ before element &&
                checkElementsHaveType lang FreeTypeContext.empty Γ after element &&
                checkContext lang Γ hole element inner
          | none => false)
  | _, _, _, _ => false

/-- A context checked at an arrow type is a binder. -/
theorem checkContext_arrow {Γ : List TypeExpr} {hole : String} {domain codomain : TypeExpr} :
    ∀ {c : OneHoleContext}, checkContext lang Γ hole (.arrow domain codomain) c = true →
      ∃ name inner, c = .lambda name inner
  | .hole, checked => by simp [checkContext] at checked
  | .apply _ _ _ _, checked => by
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨_, _, h⟩ := checked
      exact absurd h.1.1.1.1.1.1.1 (by simp)
  | .lambda name inner, _ => ⟨name, inner, rfl⟩
  | .multiLambda _ _ _, checked => by simp [checkContext] at checked
  | .substBody _ _, checked => by simp [checkContext] at checked
  | .substReplacement _ _, checked => by simp [checkContext] at checked
  | .collection _ _ _ _ _, checked => by
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at checked
      obtain ⟨_, direct | ⟨rule, _, found⟩⟩ := checked
      · simp [directElement] at direct
      · split at found
        · rename_i element same
          obtain ⟨wrong, _⟩ := (bareCollectionElementType?_eq_some_iff ..).mp same
          exact absurd wrong (by simp)
        · exact absurd found (by simp)

theorem split_at {l : List TermParam} {k : Nat} {x : TermParam} (h : l[k]? = some x) :
    l = l.take k ++ x :: l.drop (k + 1) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]

/-- The hole's argument matches its parameter's representation. -/
theorem representation_of_check {Γ : List TypeExpr} {hole : String} {param : TermParam}
    {slot : TypeExpr} {inner : OneHoleContext} (p : Pattern)
    (slotType : parameterType? param = some slot)
    (checked : checkContext lang Γ hole slot inner = true) :
    MatchesParameterRepresentation param (inner.fill p) := by
  cases param with
  | simple => trivial
  | abstractionNamed binderName bodyName type =>
      cases type with
      | base sort =>
          simp only [parameterType?, Option.some.injEq] at slotType
          subst slotType
          obtain ⟨name, body, rfl⟩ := checkContext_arrow checked
          trivial
      | arrow domain codomain =>
          simp only [parameterType?, Option.some.injEq] at slotType
          subst slotType
          obtain ⟨name, body, rfl⟩ := checkContext_arrow checked
          trivial
      | _ => simp [parameterType?] at slotType
  | multiAbstractionNamed binderNames bodyName type =>
      exfalso
      have shape : ∃ d c, slot = .arrow (.multiBinder d) c := by
        cases type with
        | base sort =>
            simp only [parameterType?, Option.some.injEq] at slotType
            exact ⟨_, _, slotType.symm⟩
        | arrow domain codomain =>
            cases domain with
            | multiBinder d =>
                simp only [parameterType?, Option.some.injEq] at slotType
                exact ⟨_, _, slotType.symm⟩
            | _ => simp [parameterType?] at slotType
        | _ => simp [parameterType?] at slotType
      obtain ⟨d, c, rfl⟩ := shape
      obtain ⟨name, body, rfl⟩ := checkContext_arrow checked
      simp [checkContext] at checked

/-- **Typed contexts take programs to typed object patterns** under the binders of their root. -/
theorem checkContext_fill {hole : String} {p : Pattern} (program : Program lang hole p) :
    ∀ (c : OneHoleContext) {Γ : List TypeExpr} {expected : TypeExpr},
      checkContext lang Γ hole expected c = true →
        HasType lang FreeTypeContext.empty Γ (c.fill p) expected ∧
          isObjectPattern (c.fill p) = true := by
  intro c
  induction c with
  | hole =>
      intro Γ expected checked
      simp only [checkContext, beq_iff_eq] at checked
      subst checked
      exact ⟨program.2.weakenEmptyBound Γ, program.1⟩
  | apply label before inner after ih =>
      intro Γ expected checked
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at checked
      obtain ⟨rule, member, ⟨⟨⟨⟨⟨⟨⟨sort, labelled⟩, notBare⟩, objBefore⟩, objAfter⟩,
        beforeChecked⟩, afterChecked⟩, slotChecked⟩⟩ := checked
      split at slotChecked
      · rename_i param found
        split at slotChecked
        · rename_i slot slotType
          obtain ⟨typed, object⟩ := ih slotChecked
          have shape := split_at found
          subst sort labelled
          refine ⟨?_, ?_⟩
          · apply HasType.constructor member
            · intro bare
              rw [← usesBareCollection?_eq_true_iff] at bare
              rw [bare] at notBare
              exact Bool.noConfusion notBare
            · rw [shape]
              exact argumentsHaveTypes_join (representation_of_check p slotType slotChecked)
                slotType typed
                (checkArgumentsHaveTypes_sound_of
                  (fun _ _ _ argument => checkHasType_sound argument) afterChecked)
                (checkArgumentsHaveTypes_sound_of
                  (fun _ _ _ argument => checkHasType_sound argument) beforeChecked)
          · simp only [OneHoleContext.fill, isObjectPattern, isObjectPatternList_iff,
              List.mem_append, List.mem_cons] at objBefore objAfter ⊢
            rintro q (inBefore | rfl | inAfter)
            · exact objBefore q inBefore
            · exact object
            · exact objAfter q inAfter
        · exact absurd slotChecked (by simp)
      · exact absurd slotChecked (by simp)
  | lambda name inner ih =>
      intro Γ expected checked
      simp only [checkContext] at checked
      split at checked
      · rename_i binder body
        obtain ⟨typed, object⟩ := ih checked
        exact ⟨HasType.lambda typed, object⟩
      · exact absurd checked (by simp)
  | multiLambda _ _ _ _ =>
      intro Γ expected checked
      simp [checkContext] at checked
  | substBody _ _ _ =>
      intro Γ expected checked
      simp [checkContext] at checked
  | substReplacement _ _ _ =>
      intro Γ expected checked
      simp [checkContext] at checked
  | collection kind before inner after rest ih =>
      intro Γ expected checked
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at checked
      obtain ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, direct | ⟨rule, member, found⟩⟩ := checked
      · cases same : directElement expected kind with
        | none =>
            rw [same] at direct
            exact absurd direct (by simp)
        | some element =>
            rw [same] at direct
            simp only [Bool.and_eq_true] at direct
            obtain ⟨⟨beforeChecked, afterChecked⟩, innerChecked⟩ := direct
            obtain ⟨typed, object⟩ := ih innerChecked
            rw [directElement_eq_some same]
            refine ⟨?_, ?_⟩
            · exact HasType.collection
                (ElementsHaveType.append (checkElementsHaveType_sound beforeChecked)
                  (.cons typed (checkElementsHaveType_sound afterChecked)))
            · simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true,
                isObjectPatternList_iff, List.mem_append, List.mem_cons] at objBefore objAfter ⊢
              refine ⟨restNone, ?_⟩
              rintro q (inBefore | rfl | inAfter)
              · exact objBefore q inBefore
              · exact object
              · exact objAfter q inAfter
      · split at found
        · rename_i element same
          simp only [Bool.and_eq_true] at found
          obtain ⟨⟨beforeChecked, afterChecked⟩, innerChecked⟩ := found
          obtain ⟨typed, object⟩ := ih innerChecked
          obtain ⟨rfl, name, shape⟩ := (bareCollectionElementType?_eq_some_iff ..).mp same
          refine ⟨?_, ?_⟩
          · exact HasType.collectionConstructor member shape
              (ElementsHaveType.append (checkElementsHaveType_sound beforeChecked)
                (.cons typed (checkElementsHaveType_sound afterChecked)))
          · simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true,
              isObjectPatternList_iff, List.mem_append, List.mem_cons] at objBefore objAfter ⊢
            refine ⟨restNone, ?_⟩
            rintro q (inBefore | rfl | inAfter)
            · exact objBefore q inBefore
            · exact object
            · exact objAfter q inAfter
        · exact absurd found (by simp)

/-- **Typed contexts take programs to programs.** -/
theorem checkContext_program {hole result : String} {c : OneHoleContext} {p : Pattern}
    (checked : checkContext lang [] hole (.base result) c = true) (program : Program lang hole p) :
    Program lang result (c.fill p) :=
  let filled := checkContext_fill program c checked
  ⟨filled.2, filled.1⟩

/-- **A check survives unused outer binders.** -/
theorem checkContext_weaken {Δ : List TypeExpr} :
    ∀ (c : OneHoleContext) {Γ : List TypeExpr} {hole : String} {expected : TypeExpr},
      checkContext lang Γ hole expected c = true →
        checkContext lang (Γ ++ Δ) hole expected c = true := by
  intro c
  induction c with
  | hole =>
      intro Γ hole expected checked
      simpa [checkContext] using checked
  | apply label before inner after ih =>
      intro Γ hole expected checked
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true] at checked ⊢
      obtain ⟨rule, member, ⟨⟨⟨⟨⟨⟨⟨sort, labelled⟩, notBare⟩, objBefore⟩, objAfter⟩,
        beforeChecked⟩, afterChecked⟩, slotChecked⟩⟩ := checked
      refine ⟨rule, member, ⟨⟨⟨⟨⟨⟨⟨sort, labelled⟩, notBare⟩, objBefore⟩, objAfter⟩,
        weaken_checkArguments objBefore beforeChecked⟩,
        weaken_checkArguments objAfter afterChecked⟩, ?_⟩⟩
      split at slotChecked
      · rename_i param found
        split at slotChecked
        · rename_i slot slotType
          simpa [found, slotType] using ih slotChecked
        · exact absurd slotChecked (by simp)
      · exact absurd slotChecked (by simp)
  | lambda name inner ih =>
      intro Γ hole expected checked
      simp only [checkContext] at checked ⊢
      split at checked
      · exact ih checked
      · exact absurd checked (by simp)
  | multiLambda _ _ _ _ =>
      intro Γ hole expected checked
      simp [checkContext] at checked
  | substBody _ _ _ =>
      intro Γ hole expected checked
      simp [checkContext] at checked
  | substReplacement _ _ _ =>
      intro Γ hole expected checked
      simp [checkContext] at checked
  | collection kind before inner after rest ih =>
      intro Γ hole expected checked
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at checked ⊢
      obtain ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, direct | ⟨rule, member, found⟩⟩ := checked
      · refine ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, .inl ?_⟩
        cases same : directElement expected kind with
        | none =>
            rw [same] at direct
            exact absurd direct (by simp)
        | some element =>
            rw [same] at direct
            simp only [Bool.and_eq_true] at direct ⊢
            obtain ⟨⟨beforeChecked, afterChecked⟩, innerChecked⟩ := direct
            exact ⟨⟨weaken_checkElements objBefore beforeChecked,
              weaken_checkElements objAfter afterChecked⟩, ih innerChecked⟩
      · refine ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, .inr ⟨rule, member, ?_⟩⟩
        split at found
        · rename_i element same
          simp only [Bool.and_eq_true] at found ⊢
          obtain ⟨⟨beforeChecked, afterChecked⟩, innerChecked⟩ := found
          exact ⟨⟨weaken_checkElements objBefore beforeChecked,
            weaken_checkElements objAfter afterChecked⟩, ih innerChecked⟩
        · exact absurd found (by simp)

/-- **Typed contexts compose.** -/
theorem checkContext_comp {hole middle : String} {d : OneHoleContext}
    (inner : checkContext lang [] hole (.base middle) d = true) :
    ∀ (c : OneHoleContext) {Γ : List TypeExpr} {expected : TypeExpr},
      checkContext lang Γ middle expected c = true →
        checkContext lang Γ hole expected (c.comp d) = true := by
  intro c
  induction c with
  | hole =>
      intro Γ expected checked
      simp only [checkContext, beq_iff_eq] at checked
      subst checked
      simpa [OneHoleContext.comp] using checkContext_weaken (Δ := Γ) d inner
  | apply label before c after ih =>
      intro Γ expected checked
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, OneHoleContext.comp] at checked ⊢
      obtain ⟨rule, member, ⟨⟨⟨⟨⟨⟨⟨sort, labelled⟩, notBare⟩, objBefore⟩, objAfter⟩,
        beforeChecked⟩, afterChecked⟩, slotChecked⟩⟩ := checked
      refine ⟨rule, member, ⟨⟨⟨⟨⟨⟨⟨sort, labelled⟩, notBare⟩, objBefore⟩, objAfter⟩,
        beforeChecked⟩, afterChecked⟩, ?_⟩⟩
      split at slotChecked
      · rename_i param found
        split at slotChecked
        · rename_i slot slotType
          simpa [found, slotType] using ih slotChecked
        · exact absurd slotChecked (by simp)
      · exact absurd slotChecked (by simp)
  | lambda name c ih =>
      intro Γ expected checked
      simp only [checkContext, OneHoleContext.comp] at checked ⊢
      split at checked
      · exact ih checked
      · exact absurd checked (by simp)
  | multiLambda _ _ _ _ =>
      intro Γ expected checked
      simp [checkContext] at checked
  | substBody _ _ _ =>
      intro Γ expected checked
      simp [checkContext] at checked
  | substReplacement _ _ _ =>
      intro Γ expected checked
      simp [checkContext] at checked
  | collection kind before c after rest ih =>
      intro Γ expected checked
      simp only [checkContext, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        OneHoleContext.comp] at checked ⊢
      obtain ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, direct | ⟨rule, member, found⟩⟩ := checked
      · refine ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, .inl ?_⟩
        cases same : directElement expected kind with
        | none =>
            rw [same] at direct
            exact absurd direct (by simp)
        | some element =>
            rw [same] at direct
            simp only [Bool.and_eq_true] at direct ⊢
            obtain ⟨⟨beforeChecked, afterChecked⟩, innerChecked⟩ := direct
            exact ⟨⟨beforeChecked, afterChecked⟩, ih innerChecked⟩
      · refine ⟨⟨⟨restNone, objBefore⟩, objAfter⟩, .inr ⟨rule, member, ?_⟩⟩
        split at found
        · rename_i element same
          simp only [Bool.and_eq_true] at found ⊢
          obtain ⟨⟨beforeChecked, afterChecked⟩, innerChecked⟩ := found
          exact ⟨⟨beforeChecked, afterChecked⟩, ih innerChecked⟩
        · exact absurd found (by simp)

/-! ## Binder instantiation and capture -/

/-- Binder instantiation in a context: the level at `depth` is eliminated in every other
argument, and the depth advances under the binders on the path to the hole. -/
def instantiateContext (depth : Nat) (replacement : Pattern) : OneHoleContext → OneHoleContext
  | .hole => .hole
  | .apply c before inner after =>
      .apply c (before.map (instantiateBVarAt depth replacement))
        (instantiateContext depth replacement inner)
        (after.map (instantiateBVarAt depth replacement))
  | .lambda name inner => .lambda name (instantiateContext (depth + 1) replacement inner)
  | .multiLambda k names inner =>
      .multiLambda k names (instantiateContext (depth + k) replacement inner)
  | .substBody inner r =>
      .substBody (instantiateContext (depth + 1) replacement inner)
        (instantiateBVarAt depth replacement r)
  | .substReplacement body inner =>
      .substReplacement (instantiateBVarAt (depth + 1) replacement body)
        (instantiateContext depth replacement inner)
  | .collection kind before inner after rest =>
      .collection kind (before.map (instantiateBVarAt depth replacement))
        (instantiateContext depth replacement inner)
        (after.map (instantiateBVarAt depth replacement)) rest

/-- The binder levels between the root and the hole. -/
def holeDepth : OneHoleContext → Nat
  | .hole => 0
  | .apply _ _ inner _ => holeDepth inner
  | .lambda _ inner => holeDepth inner + 1
  | .multiLambda k _ inner => holeDepth inner + k
  | .substBody inner _ => holeDepth inner + 1
  | .substReplacement _ inner => holeDepth inner
  | .collection _ _ inner _ _ => holeDepth inner

/-- **Instantiation of a plugged state** is instantiation of the context, with the program
instantiated at the depth of the hole. -/
theorem instantiate_fill (replacement : Pattern) :
    ∀ (c : OneHoleContext) (depth : Nat) (p : Pattern),
      instantiateBVarAt depth replacement (c.fill p) =
        (instantiateContext depth replacement c).fill
          (instantiateBVarAt (depth + holeDepth c) replacement p) := by
  intro c
  induction c with
  | hole => intro depth p; rfl
  | apply label before inner after ih =>
      intro depth p
      simp only [OneHoleContext.fill, instantiateContext, holeDepth, instantiateBVarAt,
        List.map_append, List.map_cons, ih]
  | lambda name inner ih =>
      intro depth p
      simp only [OneHoleContext.fill, instantiateContext, holeDepth, instantiateBVarAt, ih]
      rw [show depth + 1 + holeDepth inner = depth + (holeDepth inner + 1) by omega]
  | multiLambda k names inner ih =>
      intro depth p
      simp only [OneHoleContext.fill, instantiateContext, holeDepth, instantiateBVarAt, ih]
      rw [show depth + k + holeDepth inner = depth + (holeDepth inner + k) by omega]
  | substBody inner r ih =>
      intro depth p
      simp only [OneHoleContext.fill, instantiateContext, holeDepth, instantiateBVarAt, ih]
      rw [show depth + 1 + holeDepth inner = depth + (holeDepth inner + 1) by omega]
  | substReplacement body inner ih =>
      intro depth p
      simp only [OneHoleContext.fill, instantiateContext, holeDepth, instantiateBVarAt, ih]
  | collection kind before inner after rest ih =>
      intro depth p
      simp only [OneHoleContext.fill, instantiateContext, holeDepth, instantiateBVarAt,
        List.map_append, List.map_cons, ih]

/-- A program has no loose index at any depth. -/
theorem Program.scoped {sort : String} {p : Pattern} (program : Program lang sort p) (depth : Nat) :
    p.isWellScopedAt depth = true :=
  Mettapedia.OSLF.MeTTaIL.ScopedPattern.isWellScopedAt_mono program.2.isWellScopedAt
    (Nat.zero_le depth)

/-- **A program is never captured**: instantiating a binder of the plugged state instantiates
the context alone. -/
theorem instantiate_fill_program {sort : String} {p : Pattern} (program : Program lang sort p)
    (replacement : Pattern) (c : OneHoleContext) (depth : Nat) :
    instantiateBVarAt depth replacement (c.fill p) =
      (instantiateContext depth replacement c).fill p := by
  rw [instantiate_fill, instantiateBVarAt_eq_self_of_isWellScopedAt (program.scoped _)]

/-- **A deliberately captured hole**: an open pattern plugged under a binder has its loose index
bound by the context. -/
theorem captured_hole :
    (OneHoleContext.lambda none .hole).fill (.bvar 0) = .lambda none (.bvar 0) ∧
      (Pattern.bvar 0).isWellScopedAt 0 = false ∧
      (Pattern.lambda none (.bvar 0)).isWellScopedAt 0 = true :=
  ⟨rfl, rfl, rfl⟩

/-- The captured pattern is no program of any sort. -/
theorem captured_not_program (sort : String) : ¬ Program lang sort (.bvar 0) := by
  rintro ⟨-, typed⟩
  cases typed with
  | bvar lookup => simp at lookup

/-! ## Examples in the reflective calculus -/

namespace Examples

/-- The input `@0?.{0}`: a constructor applied to a quoted zero and a binder body. -/
def partner : Pattern :=
  .apply "PInput" [.apply "NQuote" [.apply "PZero" []], .lambda none (.apply "PZero" [])]

/-- **A typed context**: the hole beside the partner in a parallel composition. -/
theorem beside_partner :
    checkContext rhoCalc [] "Proc" (.base "Proc") (.collection .hashBag [] .hole [partner] none) =
      true := by
  decide

/-- **A filler may use a name bound on the path to the hole**: under the input's binder, the
remainder drops the received name. -/
theorem uses_bound_name :
    checkContext rhoCalc [] "Proc" (.base "Proc")
      (.apply "PInput" [.apply "NQuote" [.apply "PZero" []]]
        (.lambda none (.collection .hashBag [] .hole [.apply "PDrop" [.bvar 0]] none)) []) =
      true := by
  decide

/-- **Not typed**: the same remainder outside any binder has a loose index. -/
theorem loose_name :
    checkContext rhoCalc [] "Proc" (.base "Proc")
      (.collection .hashBag [] .hole [.apply "PDrop" [.bvar 0]] none) = false := by
  decide

/-- **Not typed**: a free variable in a filler. -/
theorem free_filler :
    checkContext rhoCalc [] "Proc" (.base "Proc")
      (.collection .hashBag [] .hole [.fvar "x"] none) = false := by
  decide

/-- **Not typed**: a process hole in a name slot. -/
theorem wrong_slot :
    checkContext rhoCalc [] "Proc" (.base "Proc") (.apply "PDrop" [] .hole []) = false := by
  decide

/-- **Not typed**: a binder slot filled without a binder. -/
theorem binder_slot_without_binder :
    checkContext rhoCalc [] "Proc" (.base "Proc")
      (.apply "PInput" [.apply "NQuote" [.apply "PZero" []]] .hole []) = false := by
  decide

/-- A presentation with a binder telescope, a collection beside another parameter and an
ordered collection without collection laws. -/
def shapes : LanguageDef.Source where
  name := "Shapes"
  types := ["Proc", "Name"]
  terms := [
    { label := "Nil", category := "Proc", params := [], syntaxPattern := [] },
    { label := "A", category := "Name", params := [], syntaxPattern := [] },
    { label := "Out", category := "Proc", params := [.simple "x" (.base "Name")],
      syntaxPattern := [] },
    { label := "Two", category := "Proc",
      params := [.abstractionNamed none "body"
        (.arrow (.base "Name") (.arrow (.base "Name") (.base "Proc")))],
      syntaxPattern := [] },
    { label := "Tag", category := "Proc",
      params := [.simple "x" (.base "Name"), .simple "ps" (.collection .hashBag (.base "Proc"))],
      syntaxPattern := [] },
    { label := "Seq", category := "Proc",
      params := [.simple "ps" (.collection .vec (.base "Proc"))], syntaxPattern := [] }]
  equations := []
  rewrites := []

/-- **A binder telescope**: the hole under both binders, beside a filler that uses the outer
name. -/
theorem telescope :
    checkContext shapes [] "Proc" (.base "Proc")
      (.apply "Two" [] (.lambda none (.lambda none
        (.collection .vec [.apply "Out" [.bvar 1]] .hole [] none))) []) = true := by
  decide

/-- **A collection beside another parameter**: the hole among the elements of the bag. -/
theorem collection_argument :
    checkContext shapes [] "Proc" (.base "Proc")
      (.apply "Tag" [.apply "A" []] (.collection .hashBag [] .hole [.apply "Nil" []] none) []) =
      true := by
  decide

/-- **Any position of an ordered collection**: the hole second. -/
theorem second_position :
    checkContext shapes [] "Proc" (.base "Proc")
      (.collection .vec [.apply "Nil" []] .hole [] none) = true := by
  decide

/-- **Not typed**: a collection of the wrong kind in the bag slot. -/
theorem wrong_collection_kind :
    checkContext shapes [] "Proc" (.base "Proc")
      (.apply "Tag" [.apply "A" []] (.collection .vec [] .hole [] none) []) = false := by
  decide

end Examples

#print axioms Examples.beside_partner
#print axioms Examples.uses_bound_name
#print axioms Examples.telescope
#print axioms Examples.collection_argument
#print axioms checkProgram_iff
#print axioms checkContext_fill
#print axioms checkContext_program
#print axioms checkContext_weaken
#print axioms checkContext_comp
#print axioms instantiate_fill
#print axioms instantiate_fill_program
#print axioms captured_not_program

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Typed
