module

public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.MeTTaIL.RuleBinding
public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
public import Mettapedia.OSLF.MeTTaIL.CollectionMatching
public import Mettapedia.OSLF.MeTTaIL.CollectionSelectionCanonical
public import Mettapedia.OSLF.MeTTaIL.CanonicalBags
public import Mettapedia.OSLF.MeTTaIL.CanonicalRenaming
public import Mettapedia.OSLF.MeTTaIL.ContextSubstitution

/-!
# Scoped Collection Rest Patterns Below a Binder

This module defines and proves the metatheory of single-rest collection
patterns `...rest[k₁, …, kₙ]` occurring below `depth` local binders across all
three collection kinds (`CollType.vec`, `CollType.hashBag`, `CollType.hashSet`).

## Architecture

- **Rest specification (`ScopedRest`)**: a collection carries at most one rest
  metavariable `...name[arguments]` with declared dependency sorts
  `dependencies`. Admissibility at local depth `depth` (`ScopedRest.validAt`)
  requires an injective spine of local bound variables
  (`RuleBinding.variableSpine? depth arguments = some indices`, all `< depth`,
  pairwise distinct) matching `dependencies.length`. Setting
  `dependencies = []` and `arguments = []` yields a closed rest `...name` that
  refuses any residual element mentioning a local binder `< depth`.
- **Post-lowering canonical recovery (`recoverRest?`)**: recovery lowers each
  residual element via `RuleBinding.recoveryAssignment`, checks exact
  round-trip on the unarranged list (rejecting unselected local binders), and
  canonicalizes the recovered element list **after** lowering via
  `CanonicalBags.arrange kind`:
  - `.vec`: preserves exact positional order without sorting;
  - `.hashBag`: sorts by `PatternLexOrder.sortLex`, preserving multiplicity;
  - `.hashSet`: sorts and deduplicates, matching membership equality.
  Canonicalizing after lowering is required because order-reversing spines such
  as `...rest[bvar 1, bvar 0]` swap de Bruijn indices and can unsort a
  pre-sorted bag.
- **Uniform single-collection matching (`MatchesScopedRest`,
  `matchScopedCollection`)**: combines `CanonicalBags.Presents kind`
  decomposition (including idempotent copy-retention for `.hashSet` over the
  deduplicated carrier via `CollectionSelection.kindAllocations`) with
  `CollectionMatching.Rows` and `recoverRest?`.
- **Match-as-Instance contract (`InstantiatesScopedRest`,
  `matchesScopedRest_instance_sound`, `matchesScopedRest_instance_complete`)**:
  every match of a scoped collection pattern instantiates to a presentation of
  the target collection, and conversely every well-scoped assignment whose
  instantiated pattern presents the target is found up to `arrange kind` on the
  rest value. Both directions are instantiated directly on single-rest scope
  extrusion (`scopeExtrusion_iff_instance`) and scoped `COMM`
  (`scopedComm_iff_instance`).
- **Outer-substitution stability (`outerBVarSubst`, `outerFVarSubst`)**:
  ambient `bvar` substitution (`ContextSubstitution.lift depth σ`) and
  capture-avoiding lifted free-variable substitution (`substFVarAt depth θ`)
  both commute with `recoverRest?` and preserve `MatchesScopedRest`, including
  under idempotent set-element collapse.

## Scope Boundaries

- **Repeated rest names across collections in one LHS**:
  `ScopedRuleMatching.assign` compares post-lowering `arrange kind`-canonical
  values literally. This comparison is exact modulo the outer collection's
  `Presents kind` law and remains exact when a repeated rest holds nested
  vectors (`.vec`, whose equality is positional). It ceases to be exact when a
  repeated rest holds a nested *unordered* collection (`.hashBag` or `.hashSet`
  inside `.hashBag` or `.hashSet`), whose inner elements can reorder under
  differing binder spines; nested unordered collections inside a repeated rest
  are therefore outside the literal-comparison fragment until deep
  `CanonicalBags.canon` / `canonCompare` reconciliation is wired in. Similarly,
  in assignment transport (`mapAssignmentBVar`, `mapAssignmentFVar`),
  `restKindOf` assumes rest variable names do not alias ordinary unarranged
  element metavariables.
- **Arbitrary terms `t` in RHS `...rest[t]`**:
  LHS recovery (`recoverRest?`) requires an injective local-binder spine
  (`variableSpine?`), whereas RHS instantiation (`instantiateRest?`) delegates
  to `RuleBinding.instantiateValue?` and accepts arbitrary well-scoped object
  terms in `arguments` at any destination depth (such as `...rest[f(c)]` at
  `depth = 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedCollectionRest

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
open Mettapedia.OSLF.MeTTaIL.CollectionSelection
open Mettapedia.OSLF.MeTTaIL.CollectionMatching

/-! ## Core Definitions: Scoped Rest, Recovery, Instantiation, Matching -/

/-- A single collection rest occurrence `...name[arguments]` with declared
dependency sorts `dependencies`. When `dependencies = []` and `arguments = []`,
this represents a closed rest `...name` refusing all local binders `< depth`. -/
structure ScopedRest where
  name : String
  dependencies : List TypeExpr
  arguments : List Pattern
deriving Repr, DecidableEq

namespace ScopedRest

/-- A closed rest `...name` with no local binder dependencies. -/
def closed (name : String) : ScopedRest where
  name := name
  dependencies := []
  arguments := []

/-- Admissibility check for a rest occurrence at local binder depth `depth`:
its arguments form an injective spine of local bound variables `< depth`
whose length matches `dependencies.length`. -/
def validAt (depth : Nat) (rest : ScopedRest) : Option (List Nat) := do
  let indices ← variableSpine? depth rest.arguments
  if indices.length == rest.dependencies.length then some indices else none

end ScopedRest

/-- Instantiate a captured collection-rest contextual value at `(ambient, depth)`
with occurrence arguments `arguments`, returning its element list when the
value's body is a closed-tail collection of matching `kind` and all scope
checks pass. Arbitrary well-scoped object terms are permitted in `arguments`. -/
def instantiateRest? (kind : CollType) (value : ContextualValue)
    (ambient depth : Nat) (arguments : List Pattern) : Option (List Pattern) :=
  match value.body with
  | .collection actualKind _ none =>
      if actualKind != kind then none else
      match instantiateValue? value ambient depth arguments with
      | some (.collection _ elements none) => some elements
      | _ => none
  | _ => none

/-- Recover the canonical contextual value of a single collection rest
`...rest[arguments]` from `residual` at `(ambient, depth)`.

1. Checks well-scopedness of `residual` at `depth + ambient` and admissibility
   of `arguments` as a distinct local-binder spine via `recoverValue?`.
2. Lowers every element of `residual` via `recoveryAssignment` and checks exact
   round-trip on the unarranged list, rejecting any element mentioning an
   unselected local binder `< depth`.
3. Canonicalizes the recovered element list **after** lowering via
   `CanonicalBags.arrange kind`.
4. Verifies forward instantiation modulo `CanonicalBags.Presents kind`
   (decided by `arrange kind instantiated == arrange kind residual`). -/
def recoverRest? (kind : CollType) (dependencies : List TypeExpr)
    (ambient depth : Nat) (arguments : List Pattern) (residual : List Pattern) :
    Option ContextualValue := do
  match ← recoverValue? dependencies ambient depth arguments
      (.collection kind residual none) with
  | ⟨deps, amb, .collection actualKind rawElems none⟩ =>
      if actualKind != kind then none else
      let canonical : ContextualValue :=
        { dependencies := deps
          ambient := amb
          body := .collection kind (arrange kind rawElems) none }
      match instantiateRest? kind canonical ambient depth arguments with
      | some instantiated =>
          if arrange kind instantiated == arrange kind residual then
            some canonical
          else none
      | none => none
  | _ => none

/-- Enumerate `(selected, residual)` decompositions of `targets` for `count`
explicit element schemas according to `kind`:
- `.vec`: unique positional prefix/suffix split when `count ≤ targets.length`;
- `.hashBag`: multiset selections consuming each selected occurrence once;
- `.hashSet`: set selections over the deduplicated canonical carrier, allowing
  idempotent copy-retention of selected members in `residual`. -/
def scopedAllocations (kind : CollType) (count : Nat) (targets : List Pattern) :
    List (List Pattern × List Pattern) :=
  match kind with
  | .vec =>
      if count ≤ targets.length then
        [(targets.take count, targets.drop count)]
      else []
  | .hashBag => kindAllocations .hashBag count targets
  | .hashSet => kindAllocations .hashSet count (arrange .hashSet targets)

/-- Finish a collection match by checking an empty residual when no rest is
present, or recovering and assigning the single scoped rest otherwise. -/
def finishScopedRest? (kind : CollType) (ambient depth : Nat)
    (rest : Option ScopedRest) (initial : ScopedRuleMatching.Assignment)
    (residual : List Pattern) : Option ScopedRuleMatching.Assignment :=
  match rest with
  | none => if residual.isEmpty then some initial else none
  | some r => do
      let value ← recoverRest? kind r.dependencies ambient depth r.arguments residual
      ScopedRuleMatching.assign initial r.name value

/-- Declarative finish relation for an optional single scoped rest. -/
inductive FinishScopedRest (kind : CollType) (ambient depth : Nat) :
    Option ScopedRest → ScopedRuleMatching.Assignment → List Pattern →
    ScopedRuleMatching.Assignment → Prop where
  | closed {initial} :
      FinishScopedRest kind ambient depth none initial [] initial
  | rest {r initial residual value final} :
      recoverRest? kind r.dependencies ambient depth r.arguments residual = some value →
      ScopedRuleMatching.assign initial r.name value = some final →
      FinishScopedRest kind ambient depth (some r) initial residual final

/-- Declarative single-collection matching with explicit element schemas and at
most one scoped rest `...rest[k₁, …, kₙ]` at `(ambient, depth)`. -/
def MatchesScopedRest
    (Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop)
    (kind : CollType) (ambient depth index : Nat)
    (initial : ScopedRuleMatching.Assignment)
    (schemas : List Pattern) (rest : Option ScopedRest)
    (targets : List Pattern) (final : ScopedRuleMatching.Assignment) : Prop :=
  ∃ selected residual middle,
    Presents kind targets (selected ++ residual) ∧
    Rows Element index initial schemas selected middle ∧
    FinishScopedRest kind ambient depth rest middle residual final

/-- Executable single-collection matcher across `.vec`, `.hashBag`, and
`.hashSet` with explicit element schemas and at most one scoped rest. -/
def matchScopedCollection
    (element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      List ScopedRuleMatching.Assignment)
    (kind : CollType) (ambient depth index : Nat)
    (initial : ScopedRuleMatching.Assignment)
    (schemas : List Pattern) (rest : Option ScopedRest)
    (targets : List Pattern) : List ScopedRuleMatching.Assignment :=
  (scopedAllocations kind schemas.length targets).flatMap fun (selected, residual) =>
    (matchRows element index initial schemas selected).flatMap fun middle =>
      (finishScopedRest? kind ambient depth rest middle residual).toList

/-! ## Outer Substitutions (Ambient `bvar` and Lifted `fvar`) -/

/-- Apply an ambient `bvar` substitution `σ` below `depth` local binders,
fixing local indices `< depth` and lifting ambient images past `depth`. -/
def outerBVarSubst (depth : Nat) (σ : ContextSubstitution.Assignment)
    (pattern : Pattern) : Pattern :=
  ContextSubstitution.substitute (ContextSubstitution.lift depth σ) pattern

mutual
/-- Capture-avoiding free-variable substitution below `cutoff` local binders:
each `.fvar name` is replaced by `liftBVars 0 cutoff (θ name)`, preserving
ambient de Bruijn indices without capturing local binders. -/
def substFVarAt (cutoff : Nat) (θ : String → Pattern) : Pattern → Pattern
  | .bvar index => .bvar index
  | .fvar name => liftBVars 0 cutoff (θ name)
  | .apply ctor args => .apply ctor (substFVarAtList cutoff θ args)
  | .lambda nm body => .lambda nm (substFVarAt (cutoff + 1) θ body)
  | .multiLambda arity nms body =>
      .multiLambda arity nms (substFVarAt (cutoff + arity) θ body)
  | .subst body repl =>
      .subst (substFVarAt (cutoff + 1) θ body) (substFVarAt cutoff θ repl)
  | .collection kind elems rest =>
      .collection kind (substFVarAtList cutoff θ elems) rest

/-- Ordered list traversal for `substFVarAt`. -/
def substFVarAtList (cutoff : Nat) (θ : String → Pattern) :
    List Pattern → List Pattern
  | [] => []
  | p :: ps => substFVarAt cutoff θ p :: substFVarAtList cutoff θ ps
end

/-- Apply an outer free-variable substitution `θ` (whose images live in the
ambient context) below `depth` local binders. -/
def outerFVarSubst (depth : Nat) (θ : String → Pattern) (pattern : Pattern) :
    Pattern :=
  substFVarAt depth θ pattern

/-- Single-variable outer free-variable substitution `[name ↦ replacement]`. -/
def singleFVarSubst (name : String) (replacement : Pattern) : String → Pattern :=
  fun candidate => if candidate == name then replacement else .fvar candidate

/-- Transport a contextual value along an ambient `bvar` substitution `σ`,
re-arranging the top-level collection elements when `restKind? = some kind`. -/
def substValueBVar (restKind? : Option CollType) (ambient₂ : Nat)
    (σ : ContextSubstitution.Assignment) (value : ContextualValue) :
    ContextualValue :=
  let body' :=
    match restKind?, value.body with
    | some kind, .collection actualKind elems none =>
        if actualKind == kind then
          .collection kind
            (arrange kind (elems.map (outerBVarSubst value.dependencies.length σ)))
            none
        else outerBVarSubst value.dependencies.length σ value.body
    | _, _ => outerBVarSubst value.dependencies.length σ value.body
  { value with ambient := ambient₂, body := body' }

/-- Transport a contextual value along an outer free-variable substitution `θ`,
re-arranging the top-level collection elements when `restKind? = some kind`. -/
def substValueFVar (restKind? : Option CollType) (θ : String → Pattern)
    (value : ContextualValue) : ContextualValue :=
  let body' :=
    match restKind?, value.body with
    | some kind, .collection actualKind elems none =>
        if actualKind == kind then
          .collection kind
            (arrange kind (elems.map (outerFVarSubst value.dependencies.length θ)))
            none
        else outerFVarSubst value.dependencies.length θ value.body
    | _, _ => outerFVarSubst value.dependencies.length θ value.body
  { value with body := body' }

/-- Transport an assignment entrywise along an ambient `bvar` substitution. -/
def mapAssignmentBVar (restKindOf : String → Option CollType) (ambient₂ : Nat)
    (σ : ContextSubstitution.Assignment) (assignment : ScopedRuleMatching.Assignment) :
    ScopedRuleMatching.Assignment :=
  assignment.map fun (name, value) =>
    (name, substValueBVar (restKindOf name) ambient₂ σ value)

/-- Transport an assignment entrywise along an outer free-variable substitution. -/
def mapAssignmentFVar (restKindOf : String → Option CollType)
    (θ : String → Pattern) (assignment : ScopedRuleMatching.Assignment) :
    ScopedRuleMatching.Assignment :=
  assignment.map fun (name, value) =>
    (name, substValueFVar (restKindOf name) θ value)

/-! ## Declarative Collection-Pattern Instantiation (`compile_iff` Layer) -/

/-- Canonicalize the top-level element list of a collection-rest value for
`kind`, leaving non-matching bodies unchanged. -/
def canonRestValue (kind : CollType) (value : ContextualValue) : ContextualValue :=
  match value.body with
  | .collection actualKind elems none =>
      if actualKind == kind then
        { value with body := .collection kind (arrange kind elems) none }
      else value
  | _ => value

/-- `Extends a₁ a₂` states that every binding present in `a₁` is preserved
unchanged in `a₂`. -/
def Extends (a₁ a₂ : ScopedRuleMatching.Assignment) : Prop :=
  ∀ name value,
    ScopedRuleMatching.lookup a₁ name = some value →
    ScopedRuleMatching.lookup a₂ name = some value

/-- `SubAssignmentUpToRest kind restName? a θ` states that every binding in `a`
agrees with `θ`, identically for non-rest names and up to `canonRestValue kind`
for `restName?`. -/
def SubAssignmentUpToRest (kind : CollType) (restName? : Option String)
    (a θ : ScopedRuleMatching.Assignment) : Prop :=
  ∀ name val,
    ScopedRuleMatching.lookup a name = some val →
    ∃ θVal, ScopedRuleMatching.lookup θ name = some θVal ∧
      if restName? = some name then val = canonRestValue kind θVal
      else val = θVal

/-- Declarative instantiation of an optional single scoped rest under
assignment `θ` at `(ambient, depth)`. -/
inductive InstantiateRest (kind : CollType) (ambient depth : Nat)
    (θ : ScopedRuleMatching.Assignment) :
    Option ScopedRest → List Pattern → Prop where
  | closed :
      InstantiateRest kind ambient depth θ none []
  | rest {r : ScopedRest} {value : ContextualValue} {elems : List Pattern} :
      ScopedRuleMatching.lookup θ r.name = some value →
      value.dependencies = r.dependencies →
      instantiateRest? kind value ambient depth r.arguments = some elems →
      InstantiateRest kind ambient depth θ (some r) elems

/-- Declarative instantiation of ordered element schemas under a fixed
assignment `θ`. -/
inductive InstantiateRows
    (ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop)
    (θ : ScopedRuleMatching.Assignment) :
    Nat → List Pattern → List Pattern → Prop where
  | nil {index} : InstantiateRows ElemInst θ index [] []
  | cons {index schema schemas value values} :
      ElemInst index θ schema value →
      InstantiateRows ElemInst θ (index + 1) schemas values →
      InstantiateRows ElemInst θ index (schema :: schemas) (value :: values)

/-- A collection pattern `(kind, schemas, rest)` instantiated by `θ` at
`(ambient, depth)` presents `targets`. -/
def InstantiatesScopedRest
    (ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop)
    (kind : CollType) (ambient depth index : Nat)
    (θ : ScopedRuleMatching.Assignment)
    (schemas : List Pattern) (rest : Option ScopedRest)
    (targets : List Pattern) : Prop :=
  ∃ selected restElems,
    Presents kind targets (selected ++ restElems) ∧
    InstantiateRows ElemInst θ index schemas selected ∧
    InstantiateRest kind ambient depth θ rest restElems

/-! ## Foundational Lemmas (`Presents`, `arrange`, `instantiateRest?`) -/

private theorem presents_symm {kind : CollType} {left right : List Pattern}
    (h : Presents kind left right) : Presents kind right left := by
  cases kind with
  | vec => exact h.symm
  | hashBag => exact h.symm
  | hashSet => exact fun x => (h x).symm

private theorem presents_trans {kind : CollType} {a b c : List Pattern}
    (hab : Presents kind a b) (hbc : Presents kind b c) : Presents kind a c := by
  cases kind with
  | vec => exact hab.trans hbc
  | hashBag => exact hab.trans hbc
  | hashSet => exact fun x => (hab x).trans (hbc x)

private theorem presents_arrange (kind : CollType) (items : List Pattern) :
    Presents kind items (arrange kind items) := by
  cases kind with
  | vec => rfl
  | hashBag => exact (PatternLexOrder.sortLex_perm items).symm
  | hashSet => exact fun x => (arrange_mem x).symm

private theorem arrange_idempotent (kind : CollType) (items : List Pattern) :
    arrange kind (arrange kind items) = arrange kind items :=
  arrange_eq_of_presents (presents_symm (presents_arrange kind items))

private theorem presents_nil_iff {kind : CollType} {items : List Pattern} :
    Presents kind items [] ↔ items = [] := by
  cases kind with
  | vec => exact Iff.rfl
  | hashBag => exact List.perm_nil
  | hashSet =>
      constructor
      · intro h
        cases items with
        | nil => rfl
        | cons x xs =>
            have hmem := (h x).mp (by simp)
            simp at hmem
      · rintro rfl
        exact Presents.refl .hashSet []

/-- Characterization of `instantiateRest?` in terms of body shape, context
checks, and elementwise simultaneous substitution. -/
theorem instantiateRest?_eq_some_iff (kind : CollType) (value : ContextualValue)
    (ambient depth : Nat) (arguments elements : List Pattern) :
    instantiateRest? kind value ambient depth arguments = some elements ↔
      ∃ bodyElems,
        value.body = .collection kind bodyElems none ∧
        value.ambient = ambient ∧
        arguments.length = value.dependencies.length ∧
        (Pattern.collection kind bodyElems none).isWellScopedAt
          (value.dependencies.length + ambient) = true ∧
        (arguments.all fun a => a.isWellScopedAt (depth + ambient)) = true ∧
        bodyElems.map (ContextSubstitution.substitute
          (occurrenceAssignment value.dependencies.length depth arguments)) = elements ∧
        (Pattern.collection kind elements none).isWellScopedAt (depth + ambient) = true := by
  unfold instantiateRest?
  cases hbody : value.body with
  | collection actualKind bodyElems actualRest =>
      cases actualRest with
      | some _ => simp
      | none =>
          by_cases hkind : actualKind = kind
          · subst hkind
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro h
              cases hinst : instantiateValue? value ambient depth arguments with
              | none => simp [hinst] at h
              | some res =>
                  rw [hinst] at h
                  obtain ⟨hamb, hlen, hbodyScoped, hargsScoped, hsub, hresScoped⟩ :=
                    (instantiateValue?_eq_some_iff value ambient depth arguments res).mp hinst
                  rw [hbody] at hsub hbodyScoped
                  simp only [ContextSubstitution.substitute, substituteList_eq_map] at hsub
                  subst hsub
                  simp only [Option.some.injEq] at h
                  subst h
                  exact ⟨bodyElems, rfl, hamb, hlen, hbodyScoped, hargsScoped, rfl, hresScoped⟩
            · rintro ⟨bs, hcol, hamb, hlen, hbodyScoped, hargsScoped, hmap, hresScoped⟩
              have hEq : bs = bodyElems := by
                cases hcol
                rfl
              subst hEq
              have hinst : instantiateValue? value ambient depth arguments =
                  some (.collection actualKind elements none) := by
                apply (instantiateValue?_eq_some_iff ..).mpr
                refine ⟨hamb, hlen, hbody ▸ hbodyScoped, hargsScoped, ?_, hresScoped⟩
                rw [hbody]
                simp [ContextSubstitution.substitute, substituteList_eq_map, hmap]
              simp [hinst]
          · have hne : (actualKind != kind) = true := bne_iff_ne.mpr hkind
            simp only [hne, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
            intro _ hcol
            exact absurd (Pattern.collection.inj hcol).1 hkind
  | bvar _ => simp
  | fvar _ => simp
  | apply _ _ => simp
  | lambda _ _ => simp
  | multiLambda _ _ _ => simp
  | subst _ _ => simp

/-- Recovery succeeds only when the rest spine is valid at `depth`. -/
theorem recoverRest_validAt {kind : CollType} {dependencies : List TypeExpr}
    {ambient depth : Nat} {arguments residual : List Pattern}
    {value : ContextualValue}
    (h : recoverRest? kind dependencies ambient depth arguments residual = some value)
    (name : String) :
    ∃ indices,
      ({ name, dependencies, arguments } : ScopedRest).validAt depth = some indices := by
  unfold recoverRest? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨raw, hraw, -⟩ := h
  obtain ⟨-, -, ⟨indices, hspine, harity⟩, -⟩ := recoverValue?_instance hraw
  exact ⟨indices, by simp [ScopedRest.validAt, hspine, harity]⟩

private theorem substitute_recovery_occurrence {dependencies : List TypeExpr}
    {ambient depth : Nat} {arguments : List Pattern} {indices : List Nat}
    (hspine : variableSpine? depth arguments = some indices)
    (harity : indices.length = dependencies.length) {body : Pattern}
    (hscoped : body.isWellScopedAt (dependencies.length + ambient) = true) :
    ContextSubstitution.substitute
      (recoveryAssignment depth dependencies.length ambient indices)
      (ContextSubstitution.substitute
        (occurrenceAssignment dependencies.length depth arguments) body) = body := by
  have hrec := recoverValue?_substitute hspine harity hscoped
  unfold recoverValue? at hrec
  split at hrec
  · cases hrec
  · simp only [hspine, Option.bind_eq_bind, Option.bind_some, harity, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte] at hrec
    split at hrec
    · simp only [Option.some.injEq, ContextualValue.mk.injEq, true_and] at hrec
      exact hrec
    · cases hrec

/-! ## Core Recovery & Uniqueness Theorems (1–5) -/

/-- **Theorem 1 (Soundness / Round-trip modulo `Presents kind`)**:
every recovered rest value carries the declared context, a well-scoped
`arrange kind`-canonical body, and instantiates forward to a presentation
equivalent to `residual` under `Presents kind`. -/
theorem recoverRest_forward (kind : CollType) (dependencies : List TypeExpr)
    (ambient depth : Nat) (arguments residual : List Pattern)
    (value : ContextualValue)
    (h : recoverRest? kind dependencies ambient depth arguments residual = some value) :
    value.dependencies = dependencies ∧
    value.ambient = ambient ∧
    (∃ bodyElems,
      value.body = .collection kind bodyElems none ∧
      arrange kind bodyElems = bodyElems ∧
      value.body.isWellScopedAt (dependencies.length + ambient) = true) ∧
    (∃ instantiated,
      instantiateRest? kind value ambient depth arguments = some instantiated ∧
      Presents kind instantiated residual) := by
  unfold recoverRest? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨raw, hraw, hmatch⟩ := h
  obtain ⟨hdeps, hamb⟩ := recoverValue?_context dependencies ambient depth arguments _ raw hraw
  cases raw with
  | mk rdeps ramb rbody =>
      dsimp only at hdeps hamb
      subst hdeps
      subst hamb
      cases rbody with
      | collection actualKind rawElems actualRest =>
          cases actualRest with
          | some _ => simp at hmatch
          | none =>
              simp only at hmatch
              split at hmatch
              · cases hmatch
              · rename_i hnotNe
                have hkeq : actualKind = kind := by
                  simpa [bne_iff_ne] using hnotNe
                subst hkeq
                cases hinst : instantiateRest? actualKind
                    ⟨rdeps, ramb, .collection actualKind (arrange actualKind rawElems) none⟩
                    ramb depth arguments with
                | none => simp [hinst] at hmatch
                | some instantiated =>
                    rw [hinst] at hmatch
                    simp only at hmatch
                    split at hmatch
                    · rename_i harrEq
                      simp only [Option.some.injEq] at hmatch
                      subst hmatch
                      obtain ⟨bs, hcol, -, -, hbodyScoped, -, -, -⟩ :=
                        (instantiateRest?_eq_some_iff ..).mp hinst
                      have hbs : bs = arrange actualKind rawElems := (Pattern.collection.inj hcol).2.1.symm
                      subst hbs
                      refine ⟨rfl, rfl, ⟨arrange actualKind rawElems, rfl,
                        arrange_idempotent actualKind rawElems, hbodyScoped⟩,
                        ⟨instantiated, hinst, presents_of_arrange_eq (beq_iff_eq.mp harrEq)⟩⟩
                    · cases hmatch
      | bvar _ => simp at hmatch
      | fvar _ => simp at hmatch
      | apply _ _ => simp at hmatch
      | lambda _ _ => simp at hmatch
      | multiLambda _ _ _ => simp at hmatch
      | subst _ _ => simp at hmatch

/-- **Theorem 2 (Completeness / Exact Partial Inversion modulo `Presents kind`)**:
along a valid distinct local-binder spine, any `arrange kind`-canonical rest body
is recovered identically from any `Presents kind`-equivalent presentation of
its instantiation. -/
theorem recoverRest_complete (kind : CollType) (dependencies : List TypeExpr)
    (ambient depth : Nat) (arguments bodyElems residual : List Pattern)
    (indices : List Nat)
    (hspine : variableSpine? depth arguments = some indices)
    (harity : indices.length = dependencies.length)
    (hcanon : arrange kind bodyElems = bodyElems)
    (instantiated : List Pattern)
    (hinst : instantiateRest? kind
      ⟨dependencies, ambient, .collection kind bodyElems none⟩
      ambient depth arguments = some instantiated)
    (hpres : Presents kind instantiated residual) :
    recoverRest? kind dependencies ambient depth arguments residual =
      some ⟨dependencies, ambient, .collection kind bodyElems none⟩ := by
  obtain ⟨bs, hcol, -, -, hbodyScoped, -, hmap, -⟩ :=
    (instantiateRest?_eq_some_iff ..).mp hinst
  have hbs : bs = bodyElems := (Pattern.collection.inj hcol).2.1.symm
  subst bs
  have hbodyEach : ∀ b ∈ bodyElems, b.isWellScopedAt (dependencies.length + ambient) = true :=
    (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hbodyScoped
  let φ := occurrenceAssignment dependencies.length depth arguments
  let ρ := recoveryAssignment depth dependencies.length ambient indices
  let rawElems := residual.map (ContextSubstitution.substitute ρ)
  have hround : ∀ b ∈ bodyElems,
      ContextSubstitution.substitute ρ (ContextSubstitution.substitute φ b) = b :=
    fun b hb => substitute_recovery_occurrence hspine harity (hbodyEach b hb)
  have hrawInfo : ∀ r ∈ residual,
      (ContextSubstitution.substitute ρ r).isWellScopedAt (dependencies.length + ambient) = true ∧
      ContextSubstitution.substitute φ (ContextSubstitution.substitute ρ r) = r := by
    intro r hr
    have hrInst : r ∈ instantiated := (hpres.mem r).mpr hr
    rw [← hmap] at hrInst
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hrInst
    have hback := hround b hb
    dsimp only [φ] at hback
    exact ⟨by rw [hback]; exact hbodyEach b hb, by rw [hback]⟩
  have hrawScoped : (Pattern.collection kind rawElems none).isWellScopedAt
      (dependencies.length + ambient) = true := by
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff,
      rawElems, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun r hr => (hrawInfo r hr).1
  have hrawForward : ContextSubstitution.substitute φ (.collection kind rawElems none) =
      .collection kind residual none := by
    simp only [ContextSubstitution.substitute, substituteList_eq_map, rawElems, List.map_map]
    congr 1
    simpa only [List.map_id] using
      List.map_congr_left (f := ContextSubstitution.substitute φ ∘ ContextSubstitution.substitute ρ)
        (g := id) (fun r hr => (hrawInfo r hr).2)
  have hrawRec : recoverValue? dependencies ambient depth arguments (.collection kind residual none) =
      some ⟨dependencies, ambient, .collection kind rawElems none⟩ := by
    rw [← hrawForward]
    exact recoverValue?_substitute hspine harity hrawScoped
  have hpresRaw : Presents kind bodyElems rawElems := by
    have hmapPres : Presents kind (instantiated.map (ContextSubstitution.substitute ρ)) rawElems :=
      hpres.map (ContextSubstitution.substitute ρ)
    have hbackList : instantiated.map (ContextSubstitution.substitute ρ) = bodyElems := by
      rw [← hmap, List.map_map]
      simpa only [List.map_id] using
        List.map_congr_left (f := ContextSubstitution.substitute ρ ∘ ContextSubstitution.substitute φ)
          (g := id) hround
    rwa [hbackList] at hmapPres
  have harrEq : arrange kind rawElems = bodyElems :=
    (arrange_eq_of_presents hpresRaw).symm.trans hcanon
  unfold recoverRest?
  simp only [hrawRec, Option.bind_eq_bind, Option.bind_some, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, harrEq, hinst, arrange_eq_of_presents hpres,
    beq_self_eq_true]

/-- **Theorem 3 (Principal Uniqueness)**:
two `arrange kind`-canonical rest bodies whose forward instantiations along a
valid spine present the same collection are identical. -/
theorem recoverRest_unique (kind : CollType) (dependencies : List TypeExpr)
    (ambient depth : Nat) (arguments body₁ body₂ inst₁ inst₂ : List Pattern)
    (indices : List Nat)
    (hspine : variableSpine? depth arguments = some indices)
    (harity : indices.length = dependencies.length)
    (hcanon₁ : arrange kind body₁ = body₁)
    (hcanon₂ : arrange kind body₂ = body₂)
    (hinst₁ : instantiateRest? kind
      ⟨dependencies, ambient, .collection kind body₁ none⟩
      ambient depth arguments = some inst₁)
    (hinst₂ : instantiateRest? kind
      ⟨dependencies, ambient, .collection kind body₂ none⟩
      ambient depth arguments = some inst₂)
    (hpres : Presents kind inst₁ inst₂) :
    body₁ = body₂ := by
  have h₁ := recoverRest_complete kind dependencies ambient depth arguments
    body₁ inst₂ indices hspine harity hcanon₁ inst₁ hinst₁ hpres
  have h₂ := recoverRest_complete kind dependencies ambient depth arguments
    body₂ inst₂ indices hspine harity hcanon₂ inst₂ hinst₂ (Presents.refl kind inst₂)
  rw [h₁] at h₂
  simp only [Option.some.injEq, ContextualValue.mk.injEq, Pattern.collection.injEq,
    true_and, and_true] at h₂
  exact h₂

/-- **Theorem 4 (Invariance modulo `Presents kind`, including reversed spines)**:
equivalent residual presentations recover the exact same canonical value. -/
theorem recoverRest_presents_invariant (kind : CollType)
    (dependencies : List TypeExpr) (ambient depth : Nat)
    (arguments residual₁ residual₂ : List Pattern)
    (hpres : Presents kind residual₁ residual₂) :
    recoverRest? kind dependencies ambient depth arguments residual₁ =
      recoverRest? kind dependencies ambient depth arguments residual₂ := by
  have oneDir : ∀ (r₁ r₂ : List Pattern) (v : ContextualValue),
      Presents kind r₁ r₂ →
      recoverRest? kind dependencies ambient depth arguments r₁ = some v →
      recoverRest? kind dependencies ambient depth arguments r₂ = some v := by
    intro r₁ r₂ v hp hrec
    obtain ⟨indices, hval⟩ := recoverRest_validAt hrec ""
    unfold ScopedRest.validAt at hval
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
    obtain ⟨idx, hspine, hcheck⟩ := hval
    split at hcheck
    · rename_i harity
      simp only [Option.some.injEq] at hcheck
      subst hcheck
      obtain ⟨hdeps, hamb, ⟨bodyElems, hbody, hcanon, -⟩, ⟨inst, hinst, hinstPres⟩⟩ :=
        recoverRest_forward kind dependencies ambient depth arguments r₁ v hrec
      have hvEq : v = ⟨dependencies, ambient, .collection kind bodyElems none⟩ := by
        cases v
        simp only [ContextualValue.mk.injEq] at hdeps hamb hbody ⊢
        exact ⟨hdeps, hamb, hbody⟩
      subst hvEq
      exact recoverRest_complete kind dependencies ambient depth arguments
        bodyElems r₂ idx hspine (beq_iff_eq.mp harity) hcanon inst hinst
        (presents_trans hinstPres hp)
    · cases hcheck
  cases h₁ : recoverRest? kind dependencies ambient depth arguments residual₁ with
  | some v => exact (oneDir residual₁ residual₂ v hpres h₁).symm
  | none =>
      cases h₂ : recoverRest? kind dependencies ambient depth arguments residual₂ with
      | none => rfl
      | some v =>
          have hcontra := oneDir residual₂ residual₁ v (presents_symm hpres) h₂
          rw [h₁] at hcontra
          cases hcontra

private theorem freeIn_bvar_iff {i j : Nat} : FreeIn i (.bvar j) ↔ i = j :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .bvar i⟩

private theorem not_freeIn_substitute_occurrence {n depth : Nat}
    {arguments : List Pattern} {indices : List Nat}
    (hspine : variableSpine? depth arguments = some indices)
    (harity : indices.length = n)
    {binder : Nat} (hbelow : binder < depth) (hnot : binder ∉ indices)
    (body : Pattern) :
    ∀ cutoff,
      ¬ FreeIn (binder + cutoff)
        (ContextSubstitution.substitute
          (ContextSubstitution.lift cutoff (occurrenceAssignment n depth arguments))
          body) := by
  obtain ⟨rfl, hindicesBelow, -⟩ := RuleBinding.variableSpine?_arguments hspine
  induction body using Pattern.inductionOn with
  | hbvar idx =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute, ContextSubstitution.lift] at hfree
      split at hfree
      · rename_i hlt
        cases hfree
        omega
      · simp only [occurrenceAssignment] at hfree
        split at hfree
        · rename_i hge hdep
          have hwithin : idx - cutoff < indices.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hwithin] at hfree
          simp only [Option.map_some, Option.getD_some, liftBVars, Nat.zero_le,
            ↓reduceIte] at hfree
          have hEq : binder = indices[idx - cutoff] := by
            have := freeIn_bvar_iff.mp hfree
            omega
          exact hnot (hEq ▸ List.getElem_mem hwithin)
        · simp only [liftBVars, Nat.zero_le, ↓reduceIte] at hfree
          have := freeIn_bvar_iff.mp hfree
          omega
  | hfvar _ =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute] at hfree
      cases hfree
  | happly ctor args ih =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute, substituteList_eq_map] at hfree
      cases hfree with
      | apply hmem harg =>
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
          exact ih a ha cutoff harg
  | hlambda nm inner ih =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute, lift_lift] at hfree
      cases hfree with
      | lambda hinner =>
          exact ih (cutoff + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 cutoff] using hinner)
  | hmultiLambda arity nms inner ih =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute, lift_lift] at hfree
      cases hfree with
      | multiLambda hinner =>
          exact ih (cutoff + arity) (by simpa [Nat.add_assoc, Nat.add_comm arity cutoff] using hinner)
  | hsubst inner repl ihBody ihRepl =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute, lift_lift] at hfree
      cases hfree with
      | substBody hinner =>
          exact ihBody (cutoff + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 cutoff] using hinner)
      | substReplacement hrepl =>
          exact ihRepl cutoff hrepl
  | hcollection k elems r ih =>
      intro cutoff hfree
      simp only [ContextSubstitution.substitute, substituteList_eq_map] at hfree
      cases hfree with
      | element hmem helem =>
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
          exact ih e he cutoff helem

/-- **Theorem 5 (Unselected local binder refusal, specializing to closed rest)**:
any residual element mentioning a local binder `< depth` outside `indices`
causes `recoverRest?` to return `none`. -/
theorem recoverRest_rejects_unselected_binder (kind : CollType)
    (dependencies : List TypeExpr) (ambient depth : Nat)
    (arguments residual : List Pattern) (indices : List Nat)
    (elem : Pattern) (binder : Nat)
    (hspine : variableSpine? depth arguments = some indices)
    (hmem : elem ∈ residual) (hbelow : binder < depth)
    (hnot : binder ∉ indices) (hfree : FreeIn binder elem) :
    recoverRest? kind dependencies ambient depth arguments residual = none := by
  cases hrec : recoverRest? kind dependencies ambient depth arguments residual with
  | none => rfl
  | some value =>
      exfalso
      obtain ⟨hdeps, -, ⟨bodyElems, hbody, -, -⟩, ⟨inst, hinst, hpres⟩⟩ :=
        recoverRest_forward kind dependencies ambient depth arguments residual value hrec
      obtain ⟨bs, hcol, -, hlen, -, -, hmap, -⟩ :=
        (instantiateRest?_eq_some_iff ..).mp hinst
      have helemInst : elem ∈ inst := (hpres.mem elem).mpr hmem
      rw [← hmap] at helemInst
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp helemInst
      have harity : indices.length = value.dependencies.length := by
        obtain ⟨rfl, -, -⟩ := RuleBinding.variableSpine?_arguments hspine
        simpa [List.length_map] using hlen
      have hcontra := not_freeIn_substitute_occurrence hspine harity hbelow hnot b 0
      simp only [Nat.add_zero, lift_zero] at hcontra
      exact hcontra hfree

/-! ## Uniform Collection Matcher Exactness (Theorem 6) -/

private theorem scopedAllocations_present_exact (kind : CollType)
    (targets selected residual : List Pattern) :
    (∃ actual, (selected, actual) ∈ scopedAllocations kind selected.length targets ∧
      Presents kind actual residual) ↔
      Presents kind targets (selected ++ residual) := by
  cases kind with
  | vec =>
      simp only [scopedAllocations, Presents]
      constructor
      · rintro ⟨actual, hmem, rfl⟩
        split at hmem
        · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨hsel, hact⟩ := hmem
          rw [hsel, hact, List.take_append_drop]
        · cases hmem
      · intro heq
        have hle : selected.length ≤ targets.length := by
          rw [heq, List.length_append]
          omega
        refine ⟨residual, ?_, rfl⟩
        simp only [hle, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
        rw [heq]
        exact ⟨List.take_left.symm, List.drop_left.symm⟩
  | hashBag =>
      exact allocations_present_exact (kind := .hashBag) (by decide) (by intro h; cases h)
  | hashSet =>
      have hcanon := allocations_present_exact (kind := .hashSet)
        (items := arrange .hashSet targets) (selected := selected) (rest := residual)
        (by decide) (fun _ => canonical_set_distinct targets)
      simpa only [scopedAllocations] using
        hcanon.trans ⟨fun h => presents_trans (presents_arrange .hashSet targets) h,
          fun h => presents_trans (presents_symm (presents_arrange .hashSet targets)) h⟩

private theorem finishScopedRest?_exact (kind : CollType) (ambient depth : Nat)
    (rest : Option ScopedRest) (initial final : ScopedRuleMatching.Assignment)
    (residual : List Pattern) :
    final ∈ (finishScopedRest? kind ambient depth rest initial residual).toList ↔
      FinishScopedRest kind ambient depth rest initial residual final := by
  cases rest with
  | none =>
      simp only [finishScopedRest?, Option.mem_toList]
      constructor
      · intro h
        split at h
        · rename_i hempty
          have hnil : residual = [] := List.isEmpty_iff.mp hempty
          subst hnil
          simp only [Option.some.injEq] at h
          subst h
          exact .closed
        · cases h
      · intro h
        cases h
        simp
  | some r =>
      simp only [finishScopedRest?, Option.mem_toList, Option.bind_eq_bind,
        Option.bind_eq_some_iff]
      constructor
      · rintro ⟨value, hrec, hassign⟩
        exact .rest hrec hassign
      · intro h
        cases h with
        | rest hrec hassign => exact ⟨_, hrec, hassign⟩

private theorem finishScopedRest_presents_congr {kind : CollType}
    {ambient depth : Nat} {rest : Option ScopedRest}
    {initial final : ScopedRuleMatching.Assignment} {r₁ r₂ : List Pattern}
    (hpres : Presents kind r₁ r₂) :
    FinishScopedRest kind ambient depth rest initial r₁ final ↔
      FinishScopedRest kind ambient depth rest initial r₂ final := by
  cases rest with
  | none =>
      constructor <;> intro h <;> cases h
      · have hnil : r₂ = [] := presents_nil_iff.mp (presents_symm hpres)
        subst hnil
        exact .closed
      · have hnil : r₁ = [] := presents_nil_iff.mp hpres
        subst hnil
        exact .closed
  | some r =>
      have heq := recoverRest_presents_invariant kind r.dependencies ambient depth
        r.arguments r₁ r₂ hpres
      constructor <;> intro h <;> cases h with
      | rest hrec hassign => exact .rest (heq ▸ hrec) hassign

/-- **Theorem 6 (Matcher Soundness and Completeness Across All Three Kinds)**:
`matchScopedCollection` enumerates precisely the assignments admitted by
`MatchesScopedRest` for `.vec`, `.hashBag`, and `.hashSet`, with no `Nodup`
precondition on `targets`. -/
theorem matchScopedCollection_exact
    {Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop}
    {element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      List ScopedRuleMatching.Assignment}
    (elementExact : ∀ i init schema target fin,
      fin ∈ element i init schema target ↔ Element i init schema target fin)
    (kind : CollType) (ambient depth index : Nat)
    (initial final : ScopedRuleMatching.Assignment)
    (schemas targets : List Pattern) (rest : Option ScopedRest) :
    final ∈ matchScopedCollection element kind ambient depth index initial schemas rest targets ↔
      MatchesScopedRest Element kind ambient depth index initial schemas rest targets final := by
  simp only [matchScopedCollection, List.mem_flatMap, MatchesScopedRest]
  constructor
  · rintro ⟨⟨selected, actual⟩, halloc, middle, hrows, hfin⟩
    have hrowsRel := (matchRows_exact elementExact ..).mp hrows
    have hlen := hrowsRel.length
    have hpres : Presents kind targets (selected ++ actual) :=
      (scopedAllocations_present_exact kind targets selected actual).mp
        ⟨actual, by simpa only [hlen] using halloc, Presents.refl kind actual⟩
    exact ⟨selected, actual, middle, hpres, hrowsRel,
      (finishScopedRest?_exact ..).mp hfin⟩
  · rintro ⟨selected, residual, middle, hpres, hrowsRel, hfin⟩
    obtain ⟨actual, halloc, hactPres⟩ :=
      (scopedAllocations_present_exact kind targets selected residual).mpr hpres
    have hlen := hrowsRel.length
    refine ⟨(selected, actual), by simpa only [hlen] using halloc, middle,
      (matchRows_exact elementExact ..).mpr hrowsRel, ?_⟩
    exact (finishScopedRest?_exact ..).mpr
      ((finishScopedRest_presents_congr hactPres).mpr hfin)

/-! ## Outer-Substitution Stability Theorems (7–10) -/

private theorem substitute_occurrence_liftBVars (n depth : Nat)
    (arguments : List Pattern) (pattern : Pattern) :
    ∀ cutoff,
      ContextSubstitution.substitute
        (ContextSubstitution.lift cutoff (occurrenceAssignment n depth arguments))
        (liftBVars cutoff n pattern) =
      liftBVars cutoff depth pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar idx =>
      intro cutoff
      by_cases hge : idx ≥ cutoff
      · have hge' : ¬ idx + n < cutoff := by omega
        have hnotDep : ¬ idx + n - cutoff < n := by omega
        simp only [liftBVars, hge, ↓reduceIte, ContextSubstitution.substitute,
          ContextSubstitution.lift, hge', occurrenceAssignment, hnotDep,
          Nat.zero_le]
        congr 1
        omega
      · have hlt : idx < cutoff := by omega
        simp [liftBVars, hge, ContextSubstitution.substitute,
          ContextSubstitution.lift, hlt]
  | hfvar _ => intro _; rfl
  | happly ctor args ih =>
      intro cutoff
      simp only [liftBVars, liftBVarsList_eq_map, ContextSubstitution.substitute,
        substituteList_eq_map, List.map_map]
      exact congrArg (Pattern.apply ctor)
        (List.map_congr_left fun p hp => ih p hp cutoff)
  | hlambda nm body ih =>
      intro cutoff
      simp only [liftBVars, ContextSubstitution.substitute, lift_lift]
      exact congrArg (Pattern.lambda nm) (by simpa [Nat.add_comm] using ih (cutoff + 1))
  | hmultiLambda arity nms body ih =>
      intro cutoff
      simp only [liftBVars, ContextSubstitution.substitute, lift_lift]
      exact congrArg (Pattern.multiLambda arity nms)
        (by simpa [Nat.add_comm] using ih (cutoff + arity))
  | hsubst body repl ihBody ihRepl =>
      intro cutoff
      simp only [liftBVars, ContextSubstitution.substitute, lift_lift]
      exact congrArg₂ Pattern.subst
        (by simpa [Nat.add_comm] using ihBody (cutoff + 1)) (ihRepl cutoff)
  | hcollection k elems r ih =>
      intro cutoff
      simp only [liftBVars, liftBVarsList_eq_map, ContextSubstitution.substitute,
        substituteList_eq_map, List.map_map]
      exact congrArg (fun xs => Pattern.collection k xs r)
        (List.map_congr_left fun p hp => ih p hp cutoff)

private theorem outerBVarSubst_substitute_occurrence {n depth : Nat}
    {arguments : List Pattern} {indices : List Nat}
    (hspine : variableSpine? depth arguments = some indices)
    (harity : indices.length = n) (σ : ContextSubstitution.Assignment)
    (body : Pattern) :
    outerBVarSubst depth σ
      (ContextSubstitution.substitute (occurrenceAssignment n depth arguments) body) =
      ContextSubstitution.substitute (occurrenceAssignment n depth arguments)
        (outerBVarSubst n σ body) := by
  obtain ⟨rfl, hbelow, -⟩ := RuleBinding.variableSpine?_arguments hspine
  unfold outerBVarSubst
  rw [substitute_comp, substitute_comp]
  congr 1
  funext idx
  by_cases hdep : idx < n
  · have hwithin : idx < indices.length := by omega
    have hidxBelow : indices[idx] < depth := hbelow _ (List.getElem_mem hwithin)
    simp only [occurrenceAssignment, hdep, ↓reduceIte, ContextSubstitution.lift,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hwithin,
      Option.map_some, Option.getD_some, ContextSubstitution.substitute, hidxBelow]
  · have hge : ¬ depth + (idx - n) < depth := by omega
    have hsub : depth + (idx - n) - depth = idx - n := by omega
    simp only [occurrenceAssignment, hdep, ↓reduceIte, ContextSubstitution.lift,
      ContextSubstitution.substitute, hge, hsub]
    simpa only [lift_zero] using
      (substitute_occurrence_liftBVars n depth (indices.map Pattern.bvar) (σ (idx - n)) 0).symm

/-- **Theorem 7 (Outer ambient `bvar` substitution commutation for `recoverRest?`)**:
recovering after lifting an ambient substitution `σ` equals lifting `σ` into
the recovered body and re-arranging via `arrange kind`. -/
theorem recoverRest_outerBVarSubst (kind : CollType)
    (dependencies : List TypeExpr) (ambient₁ ambient₂ depth : Nat)
    (arguments residual bodyElems : List Pattern)
    (σ : ContextSubstitution.Assignment)
    (hσ : WellScopedAssignment ambient₁ ambient₂ σ)
    (hrec : recoverRest? kind dependencies ambient₁ depth arguments residual =
      some ⟨dependencies, ambient₁, .collection kind bodyElems none⟩) :
    recoverRest? kind dependencies ambient₂ depth arguments
      (residual.map (outerBVarSubst depth σ)) =
      some ⟨dependencies, ambient₂,
        .collection kind
          (arrange kind (bodyElems.map (outerBVarSubst dependencies.length σ)))
          none⟩ := by
  obtain ⟨indices, hval⟩ := recoverRest_validAt hrec ""
  unfold ScopedRest.validAt at hval
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨idx, hspine, hcheck⟩ := hval
  split at hcheck
  · rename_i harityB
    have harity : idx.length = dependencies.length := beq_iff_eq.mp harityB
    obtain ⟨-, -, ⟨bs, hcol, -, hbodyScoped⟩, ⟨inst, hinst, hpres⟩⟩ :=
      recoverRest_forward kind dependencies ambient₁ depth arguments residual _ hrec
    have hbs : bs = bodyElems := (Pattern.collection.inj hcol).2.1.symm
    subst bs
    obtain ⟨bs', hcol', -, hlen, -, -, hmap, -⟩ :=
      (instantiateRest?_eq_some_iff ..).mp hinst
    have hbs' : bs' = bodyElems := (Pattern.collection.inj hcol').2.1.symm
    subst bs'
    obtain ⟨hargEq, hbelow, -⟩ := RuleBinding.variableSpine?_arguments hspine
    let φ := occurrenceAssignment dependencies.length depth arguments
    let bodyElems' := arrange kind (bodyElems.map (outerBVarSubst dependencies.length σ))
    let inst' := bodyElems'.map (ContextSubstitution.substitute φ)
    have hbodyEach : ∀ b ∈ bodyElems, b.isWellScopedAt (dependencies.length + ambient₁) = true :=
      (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hbodyScoped
    have hσDep : WellScopedAssignment (dependencies.length + ambient₁)
        (dependencies.length + ambient₂) (ContextSubstitution.lift dependencies.length σ) := by
      simpa only [Nat.add_comm] using hσ.lift dependencies.length
    have hbodyElems'Scoped : (Pattern.collection kind bodyElems' none).isWellScopedAt
        (dependencies.length + ambient₂) = true := by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
      intro e he
      have heMap : e ∈ bodyElems.map (outerBVarSubst dependencies.length σ) :=
        (arrange_mem e).mp he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp heMap
      exact substitute_wellScoped hσDep (hbodyEach b hb)
    have hargsScoped₂ : (arguments.all fun a => a.isWellScopedAt (depth + ambient₂)) = true := by
      rw [hargEq]
      simp only [List.all_map, List.all_eq_true, Function.comp_apply, Pattern.isWellScopedAt,
        decide_eq_true_eq]
      intro i hi
      have := hbelow i hi
      omega
    have hφScoped : WellScopedAssignment (dependencies.length + ambient₂)
        (depth + ambient₂) φ := by
      intro i hi
      simp only [φ, occurrenceAssignment]
      split
      · rename_i hdep
        have hwithin : i < idx.length := by omega
        rw [hargEq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hwithin]
        simp only [Option.map_some, Option.getD_some, Pattern.isWellScopedAt, decide_eq_true_eq]
        have := hbelow _ (List.getElem_mem hwithin)
        omega
      · simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
        omega
    have hinst'Scoped : (Pattern.collection kind inst' none).isWellScopedAt
        (depth + ambient₂) = true := by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff,
        inst', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hE := (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hbodyElems'Scoped
      exact fun e he => substitute_wellScoped hφScoped (hE e he)
    have hinst' : instantiateRest? kind
        ⟨dependencies, ambient₂, .collection kind bodyElems' none⟩
        ambient₂ depth arguments = some inst' := by
      apply (instantiateRest?_eq_some_iff ..).mpr
      exact ⟨bodyElems', rfl, rfl, hlen, hbodyElems'Scoped, hargsScoped₂, rfl, hinst'Scoped⟩
    have hcommList : (bodyElems.map (outerBVarSubst dependencies.length σ)).map
        (ContextSubstitution.substitute φ) =
        inst.map (outerBVarSubst depth σ) := by
      rw [← hmap, List.map_map, List.map_map]
      exact List.map_congr_left fun b _ =>
        (outerBVarSubst_substitute_occurrence hspine harity σ b).symm
    have hpresInst' : Presents kind inst' (residual.map (outerBVarSubst depth σ)) := by
      have h1 : Presents kind inst'
          ((bodyElems.map (outerBVarSubst dependencies.length σ)).map
            (ContextSubstitution.substitute φ)) :=
        (presents_symm (presents_arrange kind _)).map (ContextSubstitution.substitute φ)
      rw [hcommList] at h1
      exact presents_trans h1 (hpres.map (outerBVarSubst depth σ))
    exact recoverRest_complete kind dependencies ambient₂ depth arguments
      bodyElems' (residual.map (outerBVarSubst depth σ)) idx hspine harity
      (arrange_idempotent kind _) inst' hinst' hpresInst'
  · cases hcheck

private theorem substFVarAtList_eq_map (cutoff : Nat) (θ : String → Pattern) :
    ∀ ps, substFVarAtList cutoff θ ps = ps.map (substFVarAt cutoff θ)
  | [] => rfl
  | p :: ps => by simp only [substFVarAtList, List.map_cons, substFVarAtList_eq_map cutoff θ ps]

private theorem substFVarAt_wellScoped {ambient : Nat} {θ : String → Pattern}
    (hθ : ∀ x, (θ x).isWellScopedAt ambient = true) (pattern : Pattern) :
    ∀ cutoff,
      pattern.isWellScopedAt (cutoff + ambient) = true →
      (substFVarAt cutoff θ pattern).isWellScopedAt (cutoff + ambient) = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar idx => intro cutoff h; exact h
  | hfvar x =>
      intro cutoff _
      have hshifted := Substitution.liftBVars_isWellScopedAt (ambient := ambient)
        (cutoff := 0) (shift := cutoff) (pattern := θ x)
        (by simpa only [Nat.add_zero] using hθ x)
      simpa only [substFVarAt, Nat.add_zero, Nat.add_comm] using hshifted
  | happly ctor args ih =>
      intro cutoff h
      simp only [substFVarAt, substFVarAtList_eq_map, Pattern.isWellScopedAt,
        ScopedPattern.isWellScopedListAt_eq_true_iff, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h ⊢
      exact fun a ha => ih a ha cutoff (h a ha)
  | hlambda nm body ih =>
      intro cutoff h
      simp only [substFVarAt, Pattern.isWellScopedAt] at h ⊢
      simpa [Nat.add_right_comm] using ih (cutoff + 1) (by simpa [Nat.add_right_comm] using h)
  | hmultiLambda arity nms body ih =>
      intro cutoff h
      simp only [substFVarAt, Pattern.isWellScopedAt] at h ⊢
      simpa [Nat.add_right_comm] using ih (cutoff + arity) (by simpa [Nat.add_right_comm] using h)
  | hsubst body repl ihBody ihRepl =>
      intro cutoff h
      simp only [substFVarAt, Pattern.isWellScopedAt, Bool.and_eq_true] at h ⊢
      exact ⟨by simpa [Nat.add_right_comm] using ihBody (cutoff + 1) (by simpa [Nat.add_right_comm] using h.1),
        ihRepl cutoff h.2⟩
  | hcollection k elems r ih =>
      intro cutoff h
      simp only [substFVarAt, substFVarAtList_eq_map, Pattern.isWellScopedAt,
        ScopedPattern.isWellScopedListAt_eq_true_iff, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h ⊢
      exact fun e he => ih e he cutoff (h e he)

private theorem substFVarAt_substitute_occurrence {n depth : Nat}
    {arguments : List Pattern} {indices : List Nat}
    (hspine : variableSpine? depth arguments = some indices)
    (harity : indices.length = n) (θ : String → Pattern) (body : Pattern) :
    ∀ cutoff,
      substFVarAt (depth + cutoff) θ
        (ContextSubstitution.substitute
          (ContextSubstitution.lift cutoff (occurrenceAssignment n depth arguments)) body) =
      ContextSubstitution.substitute
        (ContextSubstitution.lift cutoff (occurrenceAssignment n depth arguments))
        (substFVarAt (n + cutoff) θ body) := by
  obtain ⟨rfl, -, -⟩ := RuleBinding.variableSpine?_arguments hspine
  induction body using Pattern.inductionOn with
  | hbvar idx =>
      intro cutoff
      simp only [ContextSubstitution.substitute, ContextSubstitution.lift, substFVarAt]
      split
      · rfl
      · simp only [occurrenceAssignment]
        split
        · rename_i hge hdep
          have hwithin : idx - cutoff < indices.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hwithin]
          simp [liftBVars, substFVarAt]
        · simp [liftBVars, substFVarAt]
  | hfvar x =>
      intro cutoff
      simp only [ContextSubstitution.substitute, substFVarAt]
      have hsplitN : liftBVars 0 (n + cutoff) (θ x) =
          liftBVars cutoff n (liftBVars 0 cutoff (θ x)) := by
        simpa only [Nat.zero_add, Nat.add_zero, Nat.add_comm] using
          (liftBVars_after_insert (θ x) 0 cutoff n).symm
      have hsplitD : liftBVars 0 (depth + cutoff) (θ x) =
          liftBVars cutoff depth (liftBVars 0 cutoff (θ x)) := by
        simpa only [Nat.zero_add, Nat.add_zero, Nat.add_comm] using
          (liftBVars_after_insert (θ x) 0 cutoff depth).symm
      rw [hsplitN, hsplitD, substitute_occurrence_liftBVars]
  | happly ctor args ih =>
      intro cutoff
      simp only [ContextSubstitution.substitute, substituteList_eq_map,
        substFVarAt, substFVarAtList_eq_map, List.map_map]
      exact congrArg (Pattern.apply ctor)
        (List.map_congr_left fun a ha => ih a ha cutoff)
  | hlambda nm inner ih =>
      intro cutoff
      simp only [ContextSubstitution.substitute, substFVarAt, lift_lift]
      exact congrArg (Pattern.lambda nm)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 cutoff] using ih (cutoff + 1))
  | hmultiLambda arity nms inner ih =>
      intro cutoff
      simp only [ContextSubstitution.substitute, substFVarAt, lift_lift]
      exact congrArg (Pattern.multiLambda arity nms)
        (by simpa [Nat.add_assoc, Nat.add_comm arity cutoff] using ih (cutoff + arity))
  | hsubst inner repl ihBody ihRepl =>
      intro cutoff
      simp only [ContextSubstitution.substitute, substFVarAt, lift_lift]
      exact congrArg₂ Pattern.subst
        (by simpa [Nat.add_assoc, Nat.add_comm 1 cutoff] using ihBody (cutoff + 1))
        (ihRepl cutoff)
  | hcollection k elems r ih =>
      intro cutoff
      simp only [ContextSubstitution.substitute, substituteList_eq_map,
        substFVarAt, substFVarAtList_eq_map, List.map_map]
      exact congrArg (fun xs => Pattern.collection k xs r)
        (List.map_congr_left fun e he => ih e he cutoff)

/-- **Theorem 8 (Outer free-variable substitution commutation for `recoverRest?`)**:
recovering after capture-avoiding `outerFVarSubst depth θ` equals applying
`outerFVarSubst dependencies.length θ` to the recovered body and re-arranging
via `arrange kind`. -/
theorem recoverRest_outerFVarSubst (kind : CollType)
    (dependencies : List TypeExpr) (ambient depth : Nat)
    (arguments residual bodyElems : List Pattern)
    (θ : String → Pattern)
    (hθ : ∀ x, (θ x).isWellScopedAt ambient = true)
    (hrec : recoverRest? kind dependencies ambient depth arguments residual =
      some ⟨dependencies, ambient, .collection kind bodyElems none⟩) :
    recoverRest? kind dependencies ambient depth arguments
      (residual.map (outerFVarSubst depth θ)) =
      some ⟨dependencies, ambient,
        .collection kind
          (arrange kind (bodyElems.map (outerFVarSubst dependencies.length θ)))
          none⟩ := by
  obtain ⟨indices, hval⟩ := recoverRest_validAt hrec ""
  unfold ScopedRest.validAt at hval
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
  obtain ⟨idx, hspine, hcheck⟩ := hval
  split at hcheck
  · rename_i harityB
    have harity : idx.length = dependencies.length := beq_iff_eq.mp harityB
    obtain ⟨-, -, ⟨bs, hcol, -, hbodyScoped⟩, ⟨inst, hinst, hpres⟩⟩ :=
      recoverRest_forward kind dependencies ambient depth arguments residual _ hrec
    have hbs : bs = bodyElems := (Pattern.collection.inj hcol).2.1.symm
    subst bs
    obtain ⟨bs', hcol', -, hlen, -, hargsScoped, hmap, -⟩ :=
      (instantiateRest?_eq_some_iff ..).mp hinst
    have hbs' : bs' = bodyElems := (Pattern.collection.inj hcol').2.1.symm
    subst bs'
    obtain ⟨hargEq, hbelow, -⟩ := RuleBinding.variableSpine?_arguments hspine
    let φ := occurrenceAssignment dependencies.length depth arguments
    let bodyElems' := arrange kind (bodyElems.map (outerFVarSubst dependencies.length θ))
    let inst' := bodyElems'.map (ContextSubstitution.substitute φ)
    have hbodyEach : ∀ b ∈ bodyElems, b.isWellScopedAt (dependencies.length + ambient) = true :=
      (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hbodyScoped
    have hbodyElems'Scoped : (Pattern.collection kind bodyElems' none).isWellScopedAt
        (dependencies.length + ambient) = true := by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
      intro e he
      have heMap : e ∈ bodyElems.map (outerFVarSubst dependencies.length θ) :=
        (arrange_mem e).mp he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp heMap
      exact substFVarAt_wellScoped hθ b dependencies.length (hbodyEach b hb)
    have hφScoped : WellScopedAssignment (dependencies.length + ambient)
        (depth + ambient) φ := by
      intro i hi
      simp only [φ, occurrenceAssignment]
      split
      · rename_i hdep
        have hwithin : i < idx.length := by omega
        rw [hargEq, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hwithin]
        simp only [Option.map_some, Option.getD_some, Pattern.isWellScopedAt, decide_eq_true_eq]
        have := hbelow _ (List.getElem_mem hwithin)
        omega
      · simp only [Pattern.isWellScopedAt, decide_eq_true_eq]
        omega
    have hinst'Scoped : (Pattern.collection kind inst' none).isWellScopedAt
        (depth + ambient) = true := by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff,
        inst', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      have hE := (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hbodyElems'Scoped
      exact fun e he => substitute_wellScoped hφScoped (hE e he)
    have hinst' : instantiateRest? kind
        ⟨dependencies, ambient, .collection kind bodyElems' none⟩
        ambient depth arguments = some inst' := by
      apply (instantiateRest?_eq_some_iff ..).mpr
      exact ⟨bodyElems', rfl, rfl, hlen, hbodyElems'Scoped, hargsScoped, rfl, hinst'Scoped⟩
    have hcommList : (bodyElems.map (outerFVarSubst dependencies.length θ)).map
        (ContextSubstitution.substitute φ) =
        inst.map (outerFVarSubst depth θ) := by
      rw [← hmap, List.map_map, List.map_map]
      exact List.map_congr_left fun b _ => by
        dsimp only [Function.comp_apply, outerFVarSubst, φ]
        simpa only [Nat.add_zero, lift_zero] using
          (substFVarAt_substitute_occurrence hspine harity θ b 0).symm
    have hpresInst' : Presents kind inst' (residual.map (outerFVarSubst depth θ)) := by
      have h1 : Presents kind inst'
          ((bodyElems.map (outerFVarSubst dependencies.length θ)).map
            (ContextSubstitution.substitute φ)) :=
        (presents_symm (presents_arrange kind _)).map (ContextSubstitution.substitute φ)
      rw [hcommList] at h1
      exact presents_trans h1 (hpres.map (outerFVarSubst depth θ))
    exact recoverRest_complete kind dependencies ambient depth arguments
      bodyElems' (residual.map (outerFVarSubst depth θ)) idx hspine harity
      (arrange_idempotent kind _) inst' hinst' hpresInst'
  · cases hcheck

private theorem lookup_cons_eq (name : String) (v : ContextualValue)
    (a : ScopedRuleMatching.Assignment) :
    ScopedRuleMatching.lookup ((name, v) :: a) name = some v := by
  simp [ScopedRuleMatching.lookup]

private theorem lookup_cons_ne {n₁ n₂ : String} (hne : n₁ ≠ n₂)
    (v : ContextualValue) (a : ScopedRuleMatching.Assignment) :
    ScopedRuleMatching.lookup ((n₁, v) :: a) n₂ = ScopedRuleMatching.lookup a n₂ := by
  unfold ScopedRuleMatching.lookup
  have h : (n₁ == n₂) = false := beq_false_of_ne hne
  rw [List.find?_cons_of_neg (by simp [h])]

private theorem lookup_map_assignment (f : String → ContextualValue → ContextualValue)
    (a : ScopedRuleMatching.Assignment) (name : String) :
    ScopedRuleMatching.lookup (a.map fun e => (e.1, f e.1 e.2)) name =
      (ScopedRuleMatching.lookup a name).map (f name) := by
  induction a with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, val⟩
      simp only [List.map_cons]
      by_cases h : key = name
      · subst h
        rw [lookup_cons_eq, lookup_cons_eq]
        rfl
      · rw [lookup_cons_ne h, lookup_cons_ne h]
        exact ih

private theorem assign_map_assignment (f : String → ContextualValue → ContextualValue)
    {initial final : ScopedRuleMatching.Assignment} {name : String} {value : ContextualValue}
    (h : ScopedRuleMatching.assign initial name value = some final) :
    ScopedRuleMatching.assign (initial.map fun e => (e.1, f e.1 e.2)) name (f name value) =
      some (final.map fun e => (e.1, f e.1 e.2)) := by
  unfold ScopedRuleMatching.assign at h ⊢
  rw [lookup_map_assignment]
  cases hfind : ScopedRuleMatching.lookup initial name with
  | none =>
      rw [hfind] at h
      simp only [Option.some.injEq] at h
      subst h
      rfl
  | some prior =>
      rw [hfind] at h
      simp only [Option.map_some]
      by_cases heq : prior = value
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
        rw [h]
      · simp [heq] at h

private theorem rows_map_transport
    {E₁ E₂ : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop}
    {transport : ScopedRuleMatching.Assignment → ScopedRuleMatching.Assignment}
    {sub : Pattern → Pattern}
    (hElem : ∀ i a₁ schema target a₂,
      E₁ i a₁ schema target a₂ → E₂ i (transport a₁) schema (sub target) (transport a₂))
    {index : Nat} {initial final : ScopedRuleMatching.Assignment}
    {schemas selected : List Pattern}
    (hrows : Rows E₁ index initial schemas selected final) :
    Rows E₂ index (transport initial) schemas (selected.map sub) (transport final) := by
  induction hrows with
  | nil => exact .nil
  | cons head _ ih => exact .cons (hElem _ _ _ _ _ head) ih

/-- **Theorem 9 (Collection-level ambient `bvar` substitution stability)**:
`MatchesScopedRest` is preserved by `outerBVarSubst depth σ` across all three
collection kinds, including under idempotent set-element collapse. -/
theorem matchesScopedRest_outerBVarSubst
    (Element : Nat → Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop)
    (kind : CollType) (ambient₁ ambient₂ depth index : Nat)
    (σ : ContextSubstitution.Assignment)
    (restKindOf : String → Option CollType)
    (initial final : ScopedRuleMatching.Assignment)
    (schemas targets : List Pattern) (rest : Option ScopedRest)
    (hσ : WellScopedAssignment ambient₁ ambient₂ σ)
    (hRestKind : ∀ r, rest = some r → restKindOf r.name = some kind)
    (hElem : ∀ i a₁ schema target a₂,
      Element ambient₁ i a₁ schema target a₂ →
      Element ambient₂ i (mapAssignmentBVar restKindOf ambient₂ σ a₁)
        schema (outerBVarSubst depth σ target)
        (mapAssignmentBVar restKindOf ambient₂ σ a₂))
    (hMatch : MatchesScopedRest (Element ambient₁) kind ambient₁ depth index
      initial schemas rest targets final) :
    MatchesScopedRest (Element ambient₂) kind ambient₂ depth index
      (mapAssignmentBVar restKindOf ambient₂ σ initial)
      schemas rest (targets.map (outerBVarSubst depth σ))
      (mapAssignmentBVar restKindOf ambient₂ σ final) := by
  obtain ⟨selected, residual, middle, hpres, hrows, hfin⟩ := hMatch
  refine ⟨selected.map (outerBVarSubst depth σ), residual.map (outerBVarSubst depth σ),
    mapAssignmentBVar restKindOf ambient₂ σ middle,
    by simpa only [List.map_append] using hpres.map (outerBVarSubst depth σ),
    rows_map_transport hElem hrows, ?_⟩
  cases hfin with
  | closed => exact .closed
  | @rest r _ _ value _ hrec hassign =>
      obtain ⟨hdeps, hamb, ⟨bodyElems, hbody, -, -⟩, -⟩ :=
        recoverRest_forward kind r.dependencies ambient₁ depth r.arguments residual value hrec
      have hvEq : value = ⟨r.dependencies, ambient₁, .collection kind bodyElems none⟩ := by
        cases value
        simp only [ContextualValue.mk.injEq] at hdeps hamb hbody ⊢
        exact ⟨hdeps, hamb, hbody⟩
      subst hvEq
      have hrec' := recoverRest_outerBVarSubst kind r.dependencies ambient₁ ambient₂ depth
        r.arguments residual bodyElems σ hσ hrec
      have hsubVal : substValueBVar (restKindOf r.name) ambient₂ σ
          ⟨r.dependencies, ambient₁, .collection kind bodyElems none⟩ =
          ⟨r.dependencies, ambient₂, .collection kind
            (arrange kind (bodyElems.map (outerBVarSubst r.dependencies.length σ))) none⟩ := by
        simp [substValueBVar, hRestKind r rfl]
      refine .rest (hsubVal ▸ hrec') ?_
      exact assign_map_assignment (fun nm v => substValueBVar (restKindOf nm) ambient₂ σ v) hassign

/-- **Theorem 10 (Collection-level outer `fvar` substitution stability)**:
`MatchesScopedRest` is preserved by capture-avoiding `outerFVarSubst depth θ`
across all three collection kinds, including under idempotent set collapse. -/
theorem matchesScopedRest_outerFVarSubst
    (Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop)
    (kind : CollType) (ambient depth index : Nat)
    (θ : String → Pattern)
    (restKindOf : String → Option CollType)
    (initial final : ScopedRuleMatching.Assignment)
    (schemas targets : List Pattern) (rest : Option ScopedRest)
    (hθ : ∀ x, (θ x).isWellScopedAt ambient = true)
    (hRestKind : ∀ r, rest = some r → restKindOf r.name = some kind)
    (hElem : ∀ i a₁ schema target a₂,
      Element i a₁ schema target a₂ →
      Element i (mapAssignmentFVar restKindOf θ a₁)
        schema (outerFVarSubst depth θ target)
        (mapAssignmentFVar restKindOf θ a₂))
    (hMatch : MatchesScopedRest Element kind ambient depth index
      initial schemas rest targets final) :
    MatchesScopedRest Element kind ambient depth index
      (mapAssignmentFVar restKindOf θ initial)
      schemas rest (targets.map (outerFVarSubst depth θ))
      (mapAssignmentFVar restKindOf θ final) := by
  obtain ⟨selected, residual, middle, hpres, hrows, hfin⟩ := hMatch
  refine ⟨selected.map (outerFVarSubst depth θ), residual.map (outerFVarSubst depth θ),
    mapAssignmentFVar restKindOf θ middle,
    by simpa only [List.map_append] using hpres.map (outerFVarSubst depth θ),
    rows_map_transport hElem hrows, ?_⟩
  cases hfin with
  | closed => exact .closed
  | @rest r _ _ value _ hrec hassign =>
      obtain ⟨hdeps, hamb, ⟨bodyElems, hbody, -, -⟩, -⟩ :=
        recoverRest_forward kind r.dependencies ambient depth r.arguments residual value hrec
      have hvEq : value = ⟨r.dependencies, ambient, .collection kind bodyElems none⟩ := by
        cases value
        simp only [ContextualValue.mk.injEq] at hdeps hamb hbody ⊢
        exact ⟨hdeps, hamb, hbody⟩
      subst hvEq
      have hrec' := recoverRest_outerFVarSubst kind r.dependencies ambient depth
        r.arguments residual bodyElems θ hθ hrec
      have hsubVal : substValueFVar (restKindOf r.name) θ
          ⟨r.dependencies, ambient, .collection kind bodyElems none⟩ =
          ⟨r.dependencies, ambient, .collection kind
            (arrange kind (bodyElems.map (outerFVarSubst r.dependencies.length θ))) none⟩ := by
        simp [substValueFVar, hRestKind r rfl]
      refine .rest (hsubVal ▸ hrec') ?_
      exact assign_map_assignment (fun nm v => substValueFVar (restKindOf nm) θ v) hassign

/-! ## Match-as-Instance Soundness & Completeness (`compile_iff` Foundation) -/

theorem extends_refl (a : ScopedRuleMatching.Assignment) : Extends a a :=
  fun _ _ h => h

theorem extends_trans {a₁ a₂ a₃ : ScopedRuleMatching.Assignment}
    (h₁₂ : Extends a₁ a₂) (h₂₃ : Extends a₂ a₃) : Extends a₁ a₃ :=
  fun nm v h => h₂₃ nm v (h₁₂ nm v h)

theorem assign_extends {initial final : ScopedRuleMatching.Assignment}
    {name : String} {value : ContextualValue}
    (h : ScopedRuleMatching.assign initial name value = some final) :
    Extends initial final ∧ ScopedRuleMatching.lookup final name = some value := by
  unfold ScopedRuleMatching.assign at h
  cases hfind : ScopedRuleMatching.lookup initial name with
  | none =>
      rw [hfind] at h
      simp only [Option.some.injEq] at h
      subst h
      constructor
      · intro nm v hnm
        by_cases heq : nm = name
        · subst heq
          rw [hfind] at hnm
          cases hnm
        · rw [lookup_cons_ne (Ne.symm heq)]
          exact hnm
      · exact lookup_cons_eq name value initial
  | some prior =>
      rw [hfind] at h
      by_cases heq : prior = value
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨extends_refl _, hfind⟩
      · simp [heq] at h

private theorem instantiateRows_mono
    {ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop}
    (hMono : ∀ i a₁ a₂ schema target, Extends a₁ a₂ →
      ElemInst i a₁ schema target → ElemInst i a₂ schema target)
    {a₁ a₂ : ScopedRuleMatching.Assignment} (hext : Extends a₁ a₂)
    {index : Nat} {schemas selected : List Pattern}
    (h : InstantiateRows ElemInst a₁ index schemas selected) :
    InstantiateRows ElemInst a₂ index schemas selected := by
  induction h with
  | nil => exact .nil
  | cons head _ ih => exact .cons (hMono _ _ _ _ _ hext head) ih

private theorem rows_instance_sound
    {Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop}
    {ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop}
    (hSound : ∀ i a₁ schema target a₂,
      Element i a₁ schema target a₂ → Extends a₁ a₂ ∧ ElemInst i a₂ schema target)
    (hMono : ∀ i a₁ a₂ schema target, Extends a₁ a₂ →
      ElemInst i a₁ schema target → ElemInst i a₂ schema target)
    {index : Nat} {initial final : ScopedRuleMatching.Assignment}
    {schemas selected : List Pattern}
    (hrows : Rows Element index initial schemas selected final) :
    Extends initial final ∧ InstantiateRows ElemInst final index schemas selected := by
  induction hrows with
  | nil => exact ⟨extends_refl _, .nil⟩
  | cons head _ ih =>
      obtain ⟨hextHead, hinstHead⟩ := hSound _ _ _ _ _ head
      obtain ⟨hextTail, hinstTail⟩ := ih
      exact ⟨extends_trans hextHead hextTail,
        .cons (hMono _ _ _ _ _ hextTail hinstHead) hinstTail⟩

/-- **Match-as-Instance Soundness**:
every assignment produced by `MatchesScopedRest` extends `initial` and
instantiates the collection pattern `(kind, schemas, rest)` to a presentation
of `targets`. -/
theorem matchesScopedRest_instance_sound
    {Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop}
    {ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop}
    {kind : CollType} {ambient depth index : Nat}
    {initial final : ScopedRuleMatching.Assignment}
    {schemas targets : List Pattern} {rest : Option ScopedRest}
    (hElemSound : ∀ i a₁ schema target a₂,
      Element i a₁ schema target a₂ → Extends a₁ a₂ ∧ ElemInst i a₂ schema target)
    (hElemMono : ∀ i a₁ a₂ schema target, Extends a₁ a₂ →
      ElemInst i a₁ schema target → ElemInst i a₂ schema target)
    (hMatch : MatchesScopedRest Element kind ambient depth index initial schemas rest targets final) :
    Extends initial final ∧
    InstantiatesScopedRest ElemInst kind ambient depth index final schemas rest targets := by
  obtain ⟨selected, residual, middle, hpres, hrows, hfin⟩ := hMatch
  obtain ⟨hextMid, hinstMid⟩ := rows_instance_sound hElemSound hElemMono hrows
  cases hfin with
  | closed =>
      exact ⟨hextMid, selected, [], hpres, hinstMid, .closed⟩
  | @rest r _ _ value _ hrec hassign =>
      obtain ⟨hextFin, hlookup⟩ := assign_extends hassign
      obtain ⟨hdeps, -, -, ⟨inst, hinst, hinstPres⟩⟩ :=
        recoverRest_forward kind r.dependencies ambient depth r.arguments residual value hrec
      have hpresInst : Presents kind targets (selected ++ inst) := by
        have hsurr : Presents kind (selected ++ residual) (selected ++ inst) := by
          simpa only [List.append_nil] using
            Presents.surround (kind := kind) selected [] (presents_symm hinstPres)
        exact presents_trans hpres hsurr
      exact ⟨extends_trans hextMid hextFin, selected, inst, hpresInst,
        instantiateRows_mono hElemMono hextFin hinstMid,
        .rest hlookup hdeps hinst⟩

private theorem rows_instance_complete
    {Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop}
    {ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop}
    {boundNames : Nat → Pattern → List String}
    {kind : CollType} {restName? : Option String} {θ : ScopedRuleMatching.Assignment}
    (hElemComplete : ∀ i a schema target,
      SubAssignmentUpToRest kind restName? a θ →
      ElemInst i θ schema target →
      ∃ a', Element i a schema target a' ∧
        Extends a a' ∧
        SubAssignmentUpToRest kind restName? a' θ ∧
        ∀ name ∈ boundNames i schema, (ScopedRuleMatching.lookup a' name).isSome)
    {index : Nat} {schemas selected : List Pattern}
    (hInst : InstantiateRows ElemInst θ index schemas selected)
    {initial : ScopedRuleMatching.Assignment}
    (hSub : SubAssignmentUpToRest kind restName? initial θ) :
    ∃ middle,
      Rows Element index initial schemas selected middle ∧
      Extends initial middle ∧
      SubAssignmentUpToRest kind restName? middle θ ∧
      ∀ (i : Nat) (h : i < schemas.length) (name : String),
        name ∈ boundNames (index + i) schemas[i] →
        (ScopedRuleMatching.lookup middle name).isSome := by
  induction hInst generalizing initial with
  | nil =>
      exact ⟨initial, .nil, extends_refl _, hSub, fun i hi => by simp at hi⟩
  | @cons idx schema schemas val vals hHead _ ih =>
      obtain ⟨a₁, hElem₁, hext₁, hSub₁, hBound₁⟩ := hElemComplete idx initial schema val hSub hHead
      obtain ⟨middle, hRowsTail, hextTail, hSubTail, hBoundTail⟩ := ih hSub₁
      refine ⟨middle, .cons hElem₁ hRowsTail, extends_trans hext₁ hextTail, hSubTail, ?_⟩
      intro i hi name hname
      cases i with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero] at hname
          have hsome := hBound₁ name hname
          cases hlu : ScopedRuleMatching.lookup a₁ name with
          | none => simp [hlu] at hsome
          | some v => simp [hextTail name v hlu]
      | succ j =>
          have hj : j < schemas.length := Nat.lt_of_succ_lt_succ hi
          have hname' : name ∈ boundNames ((idx + 1) + j) schemas[j] := by
            simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getElem_cons_succ] using hname
          exact hBoundTail j hj name hname'

/-- **Match-as-Instance Completeness**:
for every assignment `θ` whose instantiated collection pattern presents
`targets` (with declared rest context and valid local-binder spine), matching
finds `final` extending `initial`, agreeing identically with `θ` on every
non-rest bound pattern name, and matching `θ`'s rest value up to
`canonRestValue kind` (exact equality whenever `θ`'s rest value is already
`arrange kind`-canonical). -/
theorem matchesScopedRest_instance_complete
    {Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop}
    {ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop}
    {boundNames : Nat → Pattern → List String}
    {kind : CollType} {ambient depth index : Nat}
    {initial θ : ScopedRuleMatching.Assignment}
    {schemas targets : List Pattern} {rest : Option ScopedRest}
    (hValidRest : ∀ r, rest = some r → ∃ indices, r.validAt depth = some indices)
    (hInitSub : SubAssignmentUpToRest kind (rest.map (·.name)) initial θ)
    (hElemComplete : ∀ i a schema target,
      SubAssignmentUpToRest kind (rest.map (·.name)) a θ →
      ElemInst i θ schema target →
      ∃ a', Element i a schema target a' ∧
        Extends a a' ∧
        SubAssignmentUpToRest kind (rest.map (·.name)) a' θ ∧
        ∀ name ∈ boundNames i schema, (ScopedRuleMatching.lookup a' name).isSome)
    (hInst : InstantiatesScopedRest ElemInst kind ambient depth index θ
      schemas rest targets) :
    ∃ final,
      MatchesScopedRest Element kind ambient depth index initial schemas rest targets final ∧
      Extends initial final ∧
      SubAssignmentUpToRest kind (rest.map (·.name)) final θ ∧
      (∀ (i : Nat) (h : i < schemas.length) (name : String),
        name ∈ boundNames (index + i) schemas[i] →
        rest.map (·.name) ≠ some name →
        ScopedRuleMatching.lookup final name = ScopedRuleMatching.lookup θ name) ∧
      (∀ r θVal,
        rest = some r →
        ScopedRuleMatching.lookup θ r.name = some θVal →
        ScopedRuleMatching.lookup final r.name = some (canonRestValue kind θVal)) := by
  obtain ⟨selected, restElems, hpres, hinstRows, hinstRest⟩ := hInst
  obtain ⟨middle, hrows, hextMid, hsubMid, hboundMid⟩ :=
    rows_instance_complete hElemComplete hinstRows hInitSub
  cases hinstRest with
  | closed =>
      refine ⟨middle, ⟨selected, [], middle, hpres, hrows, .closed⟩, hextMid, hsubMid, ?_, ?_⟩
      · intro i hi name hname _
        have hsome := hboundMid i hi name hname
        cases hlu : ScopedRuleMatching.lookup middle name with
        | none => simp [hlu] at hsome
        | some v =>
            obtain ⟨θv, hθlu, heq⟩ := hsubMid name v hlu
            simp only [Option.map_none, reduceCtorEq, ↓reduceIte] at heq
            rw [heq, hθlu]
      · intro _ _ hnone
        cases hnone
  | @rest r value _ hθlu hdeps hinstVal =>
      obtain ⟨indices, hval⟩ := hValidRest r rfl
      unfold ScopedRest.validAt at hval
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hval
      obtain ⟨idx, hspine, hcheck⟩ := hval
      split at hcheck
      · rename_i harityB
        have harity : idx.length = r.dependencies.length := beq_iff_eq.mp harityB
        obtain ⟨bodyElems, hbody, hamb, hlen, hbodyScoped, hargsScoped, hmap, hresScoped⟩ :=
          (instantiateRest?_eq_some_iff ..).mp hinstVal
        have hvEq : value = ⟨r.dependencies, ambient, .collection kind bodyElems none⟩ := by
          cases value
          simp only [ContextualValue.mk.injEq] at hdeps hamb hbody ⊢
          exact ⟨hdeps, hamb, hbody⟩
        have hcanonValEq : canonRestValue kind value =
            ⟨r.dependencies, ambient, .collection kind (arrange kind bodyElems) none⟩ := by
          rw [hvEq]
          simp [canonRestValue]
        let φ := occurrenceAssignment r.dependencies.length depth r.arguments
        let canonBody := arrange kind bodyElems
        let canonInst := canonBody.map (ContextSubstitution.substitute φ)
        have hbodyEach : ∀ b ∈ bodyElems, b.isWellScopedAt (r.dependencies.length + ambient) = true := by
          rw [hdeps] at hbodyScoped
          exact (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hbodyScoped
        have hcanonBodyScoped : (Pattern.collection kind canonBody none).isWellScopedAt
            (r.dependencies.length + ambient) = true := by
          simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
          exact fun e he => hbodyEach e ((arrange_mem e).mp he)
        have hresEach : ∀ e ∈ restElems, e.isWellScopedAt (depth + ambient) = true :=
          (ScopedPattern.isWellScopedListAt_eq_true_iff _ _).mp hresScoped
        have hcanonInstPres : Presents kind canonInst restElems := by
          have h1 : Presents kind canonBody bodyElems :=
            presents_symm (presents_arrange kind bodyElems)
          rw [← hmap, hdeps]
          exact h1.map (ContextSubstitution.substitute φ)
        have hcanonInstScoped : (Pattern.collection kind canonInst none).isWellScopedAt
            (depth + ambient) = true := by
          simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
          exact fun e he => hresEach e ((hcanonInstPres.mem e).mp he)
        have hcanonInstOk : instantiateRest? kind
            ⟨r.dependencies, ambient, .collection kind canonBody none⟩
            ambient depth r.arguments = some canonInst := by
          apply (instantiateRest?_eq_some_iff ..).mpr
          exact ⟨canonBody, rfl, rfl, hdeps ▸ hlen, hcanonBodyScoped, hargsScoped, rfl, hcanonInstScoped⟩
        have hrec : recoverRest? kind r.dependencies ambient depth r.arguments restElems =
            some (canonRestValue kind value) := by
          rw [hcanonValEq]
          exact recoverRest_complete kind r.dependencies ambient depth r.arguments
            canonBody restElems idx hspine harity (arrange_idempotent kind bodyElems)
            canonInst hcanonInstOk hcanonInstPres
        have hassignEx : ∃ final,
            ScopedRuleMatching.assign middle r.name (canonRestValue kind value) = some final ∧
            SubAssignmentUpToRest kind (some r.name) final θ := by
          unfold ScopedRuleMatching.assign
          cases hfind : ScopedRuleMatching.lookup middle r.name with
          | none =>
              refine ⟨(r.name, canonRestValue kind value) :: middle, rfl, ?_⟩
              intro nm val hnm
              by_cases hnmEq : nm = r.name
              · subst hnmEq
                rw [lookup_cons_eq, Option.some.injEq] at hnm
                subst hnm
                exact ⟨value, hθlu, by simp⟩
              · rw [lookup_cons_ne (Ne.symm hnmEq)] at hnm
                exact hsubMid nm val hnm
          | some prior =>
              obtain ⟨θv, hθv, hpriorEq⟩ := hsubMid r.name prior hfind
              rw [hθlu, Option.some.injEq] at hθv
              subst hθv
              simp only [Option.map_some, ↓reduceIte] at hpriorEq
              subst hpriorEq
              exact ⟨middle, by simp, hsubMid⟩
        obtain ⟨final, hassign, hsubFin⟩ := hassignEx
        obtain ⟨hextFin, hfinRest⟩ := assign_extends hassign
        refine ⟨final, ⟨selected, restElems, middle, hpres, hrows, .rest hrec hassign⟩,
          extends_trans hextMid hextFin, hsubFin, ?_, ?_⟩
        · intro i hi name hname hneRest
          have hsome := hboundMid i hi name hname
          cases hlu : ScopedRuleMatching.lookup middle name with
          | none => simp [hlu] at hsome
          | some v =>
              have hfinLu : ScopedRuleMatching.lookup final name = some v := hextFin name v hlu
              obtain ⟨θv, hθv, heq⟩ := hsubFin name v hfinLu
              simp only [Option.map_some] at hneRest
              simp only [hneRest, ↓reduceIte] at heq
              rw [hfinLu, heq, hθv]
        · intro r' θVal hrEq hθVal
          cases hrEq
          rw [hθlu, Option.some.injEq] at hθVal
          subst hθVal
          exact hfinRest
      · cases hcheck

/-! ## Machine-Checked Controls, Separating Examples, and Rule Corollaries -/

namespace Controls

def nameTy : TypeExpr := .base "Name"
def constA : Pattern := .apply "a" []
def constB : Pattern := .apply "b" []
def constC : Pattern := .apply "c" []
def useK : Pattern := .apply "use" [.bvar 0]
def monitorK : Pattern := .apply "monitor" [.bvar 0]
def logA : Pattern := .apply "log" [constA]
def logB : Pattern := .apply "log" [constB]

def mkNew (body : Pattern) : Pattern :=
  .apply "New" [.lambda (some "k") body]

def mkPar (elems : List Pattern) : Pattern :=
  .apply "Par" [.collection .hashBag elems none]

def mkSend (chan val : Pattern) : Pattern :=
  .apply "send" [chan, val]

def mkRecv (chan body : Pattern) : Pattern :=
  .apply "recv" [chan, .lambda (some "y") body]

/-- Match a single element metavariable with explicit dependency sorts and
occurrence arguments. -/
def matchVarElem (deps : List TypeExpr) (ambient depth : Nat)
    (args : List Pattern) (_index : Nat)
    (assignment : ScopedRuleMatching.Assignment)
    (schema target : Pattern) : List ScopedRuleMatching.Assignment :=
  match schema with
  | .fvar name =>
      match recoverValue? deps ambient depth args target with
      | none => []
      | some value => (ScopedRuleMatching.assign assignment name value).toList
  | _ => []

/-- Kernel-reducible execution mirror of `CanonicalBags.arrange` used strictly
inside finite control proofs (public definitions retain `CanonicalBags.arrange`). -/
private def insertLex (x : Pattern) : List Pattern → List Pattern
  | [] => [x]
  | y :: ys =>
      if PatternLexOrder.lexLe (PatternLexOrder.ser x) (PatternLexOrder.ser y) then
        x :: y :: ys
      else
        y :: insertLex x ys

private def sortLexExec : List Pattern → List Pattern
  | [] => []
  | x :: xs => insertLex x (sortLexExec xs)

private def dedupExec : List Pattern → List Pattern
  | [] => []
  | x :: xs =>
      let rest := dedupExec xs
      if x ∈ rest then rest else x :: rest

private def arrangeExec (kind : CollType) (xs : List Pattern) : List Pattern :=
  match kind with
  | .vec => xs
  | .hashBag => sortLexExec xs
  | .hashSet => dedupExec (sortLexExec xs)

private theorem insertLex_eq (x : Pattern) :
    ∀ (ys : List Pattern),
      List.orderedInsert PatternLexOrder.PatternLe x ys = insertLex x ys
  | [] => by simp [insertLex]
  | y :: ys => by
      simp only [List.orderedInsert_cons, insertLex, insertLex_eq x ys,
        PatternLexOrder.PatternLe]

private theorem sortLex_eq_exec :
    ∀ (xs : List Pattern), PatternLexOrder.sortLex xs = sortLexExec xs
  | [] => by simp [PatternLexOrder.sortLex, sortLexExec]
  | x :: xs => by
      simp only [PatternLexOrder.sortLex, List.insertionSort_cons, sortLexExec]
      rw [show List.insertionSort PatternLexOrder.PatternLe xs = PatternLexOrder.sortLex xs from rfl,
        sortLex_eq_exec xs, insertLex_eq]

private theorem dedup_eq_dedupExec :
    ∀ (xs : List Pattern), xs.dedup = dedupExec xs
  | [] => by simp [dedupExec]
  | x :: xs => by
      have ih := dedup_eq_dedupExec xs
      simp only [dedupExec, ← ih]
      by_cases h : x ∈ xs.dedup
      · simp [h, List.dedup_cons_of_mem' h]
      · simp [h, List.dedup_cons_of_notMem' h]

private theorem arrange_eq_exec (kind : CollType) (xs : List Pattern) :
    arrange kind xs = arrangeExec kind xs := by
  cases kind with
  | vec => rfl
  | hashBag => exact sortLex_eq_exec xs
  | hashSet =>
      rw [arrange_set, arrangeExec, sortLex_eq_exec xs, dedup_eq_dedupExec]

/-! ### Part (a) Controls: Closed Rest, Vec/HashBag/HashSet, Reversed Spine, RHS Term -/

/-- Closed rest `...rest` refuses any residual mentioning local binder `k`
across `.vec`, `.hashBag`, and `.hashSet`. -/
theorem closedRest_refuses_bound_var :
    recoverRest? .vec [] 0 1 [] [useK] = none ∧
    recoverRest? .hashBag [] 0 1 [] [useK] = none ∧
    recoverRest? .hashSet [] 0 1 [] [useK] = none := by
  decide

/-- Closed rest `...rest` accepts a `k`-free residual under `depth = 1`. -/
theorem closedRest_accepts_closed_residual :
    recoverRest? .hashBag [] 0 1 [] [logA] =
      some ⟨[], 0, .collection .hashBag [logA] none⟩ := by
  simp only [recoverRest?, arrange_eq_exec]
  decide

/-- An explicit element schema `u[k]` can absorb `use(k)` so that closed
`...rest` matches the `k`-free remainder `log(a)`, whereas `[use(k), monitor(k)]`
still fails because one `k`-bearing element remains for closed `...rest`. -/
theorem closedRest_explicit_absorber_separation :
    (matchScopedCollection (matchVarElem [nameTy] 0 1 [.bvar 0])
      .hashBag 0 1 0 [] [.fvar "u"] (some (ScopedRest.closed "rest"))
      [useK, logA]).length = 1 ∧
    matchScopedCollection (matchVarElem [nameTy] 0 1 [.bvar 0])
      .hashBag 0 1 0 [] [.fvar "u"] (some (ScopedRest.closed "rest"))
      [useK, monitorK] = [] := by
  simp only [matchScopedCollection, scopedAllocations, finishScopedRest?,
    recoverRest?, arrange_eq_exec]
  decide

/-- Vector matching with open `...rest[k]` preserves exact positional order
(even when the residual `[use(k), log(b)]` is not in `sortLex` order). -/
theorem openRest_vec_preserves_order :
    let openRest : ScopedRest :=
      { name := "rest", dependencies := [nameTy], arguments := [.bvar 0] }
    matchScopedCollection (matchVarElem [nameTy] 0 1 [.bvar 0])
      .vec 0 1 0 [] [.fvar "x"] (some openRest) [constA, useK, logB] =
      [[("rest", ⟨[nameTy], 0, .collection .vec [useK, logB] none⟩),
        ("x", ⟨[nameTy], 0, constA⟩)]] ∧
    [useK, logB] ≠ arrange .hashBag [useK, logB] := by
  simp only [arrange_eq_exec]
  decide

/-- Set matching with open `...rest[k]` exposes both the consuming branch
(`rest = {}`) and the idempotent copy-retaining branch (`rest = {use(k)}`),
whereas bag matching on the same singleton yields only the consuming branch. -/
theorem openRest_hashSet_idempotent_vs_hashBag :
    let openRest : ScopedRest :=
      { name := "rest", dependencies := [nameTy], arguments := [.bvar 0] }
    let setMatches :=
      matchScopedCollection (matchVarElem [nameTy] 0 1 [.bvar 0])
        .hashSet 0 1 0 [] [.fvar "x"] (some openRest) [useK]
    let bagMatches :=
      matchScopedCollection (matchVarElem [nameTy] 0 1 [.bvar 0])
        .hashBag 0 1 0 [] [.fvar "x"] (some openRest) [useK]
    setMatches.length = 2 ∧
    bagMatches.length = 1 ∧
    setMatches =
      [ [("rest", ⟨[nameTy], 0, .collection .hashSet [] none⟩),
         ("x", ⟨[nameTy], 0, useK⟩)],
        [("rest", ⟨[nameTy], 0, .collection .hashSet [useK] none⟩),
         ("x", ⟨[nameTy], 0, useK⟩)] ] := by
  simp only [matchScopedCollection, scopedAllocations, finishScopedRest?,
    recoverRest?, arrange_eq_exec]
  decide

/-- Reversed-spine post-lowering canonicalization:
for `depth = 2`, spine `[.bvar 1, .bvar 0]`, and already-sorted residual
`[.bvar 0, .bvar 1]`, raw `recoverValue?` produces an unsorted bag
`[.bvar 1, .bvar 0]`, whereas `recoverRest?` canonicalizes after lowering to
`[.bvar 0, .bvar 1]`, agreeing with both the permuted residual and the forward
spine `[.bvar 0, .bvar 1]`. -/
theorem reversedSpine_postLowering_canonicalization :
    let revArgs : List Pattern := [.bvar 1, .bvar 0]
    let fwdArgs : List Pattern := [.bvar 0, .bvar 1]
    let residual : List Pattern := [.bvar 0, .bvar 1]
    let permuted : List Pattern := [.bvar 1, .bvar 0]
    arrange .hashBag residual = residual ∧
    recoverValue? [nameTy, nameTy] 0 2 revArgs (.collection .hashBag residual none) =
      some ⟨[nameTy, nameTy], 0, .collection .hashBag [.bvar 1, .bvar 0] none⟩ ∧
    [.bvar 1, .bvar 0] ≠ arrange .hashBag [.bvar 1, .bvar 0] ∧
    recoverRest? .hashBag [nameTy, nameTy] 0 2 revArgs residual =
      some ⟨[nameTy, nameTy], 0, .collection .hashBag [.bvar 0, .bvar 1] none⟩ ∧
    recoverRest? .hashBag [nameTy, nameTy] 0 2 revArgs residual =
      recoverRest? .hashBag [nameTy, nameTy] 0 2 revArgs permuted ∧
    recoverRest? .hashBag [nameTy, nameTy] 0 2 revArgs residual =
      recoverRest? .hashBag [nameTy, nameTy] 0 2 fwdArgs residual := by
  simp only [recoverRest?, arrange_eq_exec]
  decide

/-- RHS arbitrary-term instantiation (`...rest[f(c)]` at `depth = 0`):
capturing `...rest[k]` under `depth = 1` on `[use(k), monitor(k)]` and
instantiating on the RHS with the compound ground term `f(c)` at `depth = 0`
substitutes `f(c)` into every element of the recovered rest. -/
theorem rhs_rest_arbitrary_term_instantiation :
    let fc : Pattern := .apply "f" [constC]
    let captured := recoverRest? .hashBag [nameTy] 0 1 [.bvar 0] [useK, monitorK]
    captured.bind (fun v => instantiateRest? .hashBag v 0 0 [fc]) =
      some [.apply "use" [fc], .apply "monitor" [fc]] ∧
    (recoverRest? .vec [nameTy] 0 1 [.bvar 0] [monitorK, useK]).bind
      (fun v => instantiateRest? .vec v 0 0 [fc]) =
      some [.apply "monitor" [fc], .apply "use" [fc]] := by
  simp only [recoverRest?, arrange_eq_exec]
  decide

/-! ### Part (b) Separating Examples & Rule-Level `compile_iff` Corollaries -/

/-- Execute single-rest scope extrusion:
`New(k. Par(p, ...rest[k])) ~> Par(p, New(k. Par(...rest[k])))`
with either open `...rest[k]` (`openRest = true`) or closed `...rest`
(`openRest = false`). Here `p` has 0 binder dependencies (`k # p`). -/
def scopeExtrusionStep (openRest : Bool) (term : Pattern) : List Pattern :=
  let restSpec : ScopedRest :=
    if openRest then
      { name := "rest", dependencies := [nameTy], arguments := [.bvar 0] }
    else
      ScopedRest.closed "rest"
  let restArgs : List Pattern := if openRest then [.bvar 0] else []
  match term with
  | .apply "New" [.lambda _ (.apply "Par" [.collection .hashBag elems none])] =>
      let found :=
        matchScopedCollection (matchVarElem [] 0 1 [])
          .hashBag 0 1 0 [] [.fvar "p"] (some restSpec) elems
      found.filterMap fun assignment => do
        let pVal ← ScopedRuleMatching.lookup assignment "p"
        let rVal ← ScopedRuleMatching.lookup assignment "rest"
        let pOut ← instantiateValue? pVal 0 0 []
        let rOut ← instantiateRest? .hashBag rVal 0 1 restArgs
        some (mkPar [pOut, mkNew (mkPar rOut)])
  | _ => []

/-- Separating pair 1 (Scope Extrusion):
- On `T₁ = New(k. Par(use(k), log(a)))`: open `...rest[k]` extrudes `log(a)`
  uniquely while keeping `use(k)` inside `New(k. ...)`; closed `...rest`
  refuses `T₁` completely.
- On `T₂ = New(k. Par(log(b), log(a)))`: both open `...rest[k]` and closed
  `...rest` produce the same two extrusions. -/
theorem scopeExtrusion_separates_open_vs_closed :
    let t₁ := mkNew (mkPar [useK, logA])
    let t₂ := mkNew (mkPar [logB, logA])
    scopeExtrusionStep true t₁ = [mkPar [logA, mkNew (mkPar [useK])]] ∧
    scopeExtrusionStep false t₁ = [] ∧
    scopeExtrusionStep true t₂ =
      [mkPar [logB, mkNew (mkPar [logA])], mkPar [logA, mkNew (mkPar [logB])]] ∧
    scopeExtrusionStep false t₂ = scopeExtrusionStep true t₂ := by
  simp only [scopeExtrusionStep, matchScopedCollection, scopedAllocations,
    finishScopedRest?, recoverRest?, arrange_eq_exec]
  decide

private theorem substitute_occurrence_zero_id {depth : Nat} {p : Pattern}
    (h : p.isWellScopedAt 0 = true) :
    ContextSubstitution.substitute (occurrenceAssignment 0 depth []) p = p := by
  rw [substitute_congr_of_isWellScopedAt (second := Pattern.bvar) (fun i hi => by omega) h,
    substitute_id]

private theorem substitute_occurrence_one_id {depth : Nat} {p : Pattern}
    (h : p.isWellScopedAt 1 = true) :
    ContextSubstitution.substitute (occurrenceAssignment 1 depth [.bvar 0]) p = p := by
  rw [substitute_congr_of_isWellScopedAt (second := Pattern.bvar)
    (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl) h, substitute_id]

private theorem instantiateValue?_closed_eq {depth : Nat} {p : Pattern}
    (h : p.isWellScopedAt 0 = true) :
    instantiateValue? ⟨[], 0, p⟩ 0 depth [] = some p := by
  apply (instantiateValue?_eq_some_iff ..).mpr
  exact ⟨rfl, rfl, h, rfl, substitute_occurrence_zero_id h,
    ScopedPattern.isWellScopedAt_mono h (by omega)⟩

private theorem map_occurrence_one_id {restBody : List Pattern}
    (h : (Pattern.collection .hashBag restBody none).isWellScopedAt 1 = true) :
    restBody.map (ContextSubstitution.substitute (occurrenceAssignment 1 1 [.bvar 0])) = restBody := by
  have hEach := (ScopedPattern.isWellScopedListAt_eq_true_iff 1 restBody).mp h
  conv_rhs => rw [← List.map_id restBody]
  exact List.map_congr_left fun e he => substitute_occurrence_one_id (depth := 1) (hEach e he)

private theorem instantiateRest?_open1_eq {restBody : List Pattern}
    (h : (Pattern.collection .hashBag restBody none).isWellScopedAt 1 = true) :
    instantiateRest? .hashBag ⟨[nameTy], 0, .collection .hashBag restBody none⟩
      0 1 [.bvar 0] = some restBody := by
  apply (instantiateRest?_eq_some_iff ..).mpr
  exact ⟨restBody, rfl, rfl, rfl, h, by decide, map_occurrence_one_id h, h⟩

private theorem assign_subAssignment_nonRest {kind : CollType} {restName name : String}
    {a θ : ScopedRuleMatching.Assignment} {val : ContextualValue}
    (hneRest : restName ≠ name)
    (hsub : SubAssignmentUpToRest kind (some restName) a θ)
    (hθlu : ScopedRuleMatching.lookup θ name = some val) :
    ∃ a', ScopedRuleMatching.assign a name val = some a' ∧
      SubAssignmentUpToRest kind (some restName) a' θ := by
  unfold ScopedRuleMatching.assign
  cases hfind : ScopedRuleMatching.lookup a name with
  | none =>
      refine ⟨(name, val) :: a, rfl, ?_⟩
      intro nm v hnm
      by_cases hnmEq : nm = name
      · subst hnmEq
        rw [lookup_cons_eq, Option.some.injEq] at hnm
        subst hnm
        exact ⟨val, hθlu, by simp [hneRest]⟩
      · rw [lookup_cons_ne (Ne.symm hnmEq)] at hnm
        exact hsub nm v hnm
  | some prior =>
      obtain ⟨θv, hθv, hpriorEq⟩ := hsub name prior hfind
      rw [hθlu, Option.some.injEq] at hθv
      subst hθv
      simp only [Option.some.injEq, hneRest, ↓reduceIte] at hpriorEq
      subst hpriorEq
      exact ⟨a, by simp, hsub⟩

/-- Rule-level `compile_iff` corollary for single-rest scope extrusion, derived
directly from `matchScopedCollection_exact`, `matchesScopedRest_instance_sound`,
and `matchesScopedRest_instance_complete`:
`reduct ∈ scopeExtrusionStep true target` holds if and only if there exist
well-scoped `pBody` (depth `0`) and `restBody` (depth `1`) whose instantiated
LHS `New(k. Par(p, ...rest[k]))` presents `target` and whose instantiated RHS
`Par(p, New(k. Par(...rest[k])))` equals `reduct` (up to `arrange .hashBag`). -/
theorem scopeExtrusion_iff_instance (target reduct : Pattern) :
    reduct ∈ scopeExtrusionStep true target ↔
      ∃ (binder : Option String) (elems : List Pattern)
        (pBody : Pattern) (restBody : List Pattern),
        pBody.isWellScopedAt 0 = true ∧
        (Pattern.collection .hashBag restBody none).isWellScopedAt 1 = true ∧
        target = .apply "New" [.lambda binder
          (.apply "Par" [.collection .hashBag elems none])] ∧
        Presents .hashBag elems (pBody :: restBody) ∧
        reduct = mkPar [pBody, mkNew (mkPar (arrange .hashBag restBody))] := by
  let restSpec : ScopedRest :=
    { name := "rest", dependencies := [nameTy], arguments := [.bvar 0] }
  let elemFun := matchVarElem [] 0 1 []
  let Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop :=
    fun i a schema t a' => a' ∈ elemFun i a schema t
  let ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop :=
    fun _ θ schema t =>
      ∃ name pBody, schema = .fvar name ∧
        ScopedRuleMatching.lookup θ name = some ⟨[], 0, pBody⟩ ∧
        pBody.isWellScopedAt 0 = true ∧ t = pBody
  have hElemSound : ∀ i a₁ schema t a₂,
      Element i a₁ schema t a₂ → Extends a₁ a₂ ∧ ElemInst i a₂ schema t := by
    intro i a₁ schema t a₂ hmem
    cases schema with
    | fvar name =>
        simp only [Element, elemFun, matchVarElem] at hmem
        cases hrec : recoverValue? [] 0 1 [] t with
        | none => simp [hrec] at hmem
        | some val =>
            rw [hrec] at hmem
            simp only [Option.mem_toList] at hmem
            obtain ⟨hext, hlu⟩ := assign_extends hmem
            obtain ⟨hvalEq, hbodyScoped, -, hsub⟩ := recoverValue?_instance hrec
            have hteq : t = val.body := by
              rw [← hsub]
              exact substitute_occurrence_zero_id hbodyScoped
            refine ⟨hext, name, val.body, rfl, ?_, hbodyScoped, hteq⟩
            rwa [← hvalEq]
    | _ => simp [Element, elemFun, matchVarElem] at hmem
  have hElemMono : ∀ i a₁ a₂ schema t, Extends a₁ a₂ →
      ElemInst i a₁ schema t → ElemInst i a₂ schema t := by
    rintro i a₁ a₂ schema t hext ⟨name, pBody, hsch, hlu, hsc, ht⟩
    exact ⟨name, pBody, hsch, hext name _ hlu, hsc, ht⟩
  constructor
  · intro hstep
    cases target with
    | apply ctor args =>
        cases hctor : ctor == "New" with
        | false =>
            have hne : ctor ≠ "New" := by simpa using hctor
            simp [scopeExtrusionStep, hne] at hstep
        | true =>
            have hceq : ctor = "New" := beq_iff_eq.mp hctor
            subst hceq
            cases args with
            | cons arg tail =>
                cases tail with
                | cons _ _ => simp [scopeExtrusionStep] at hstep
                | nil =>
                    cases arg with
                    | lambda binder body =>
                        cases body with
                        | apply pctor pargs =>
                            by_cases hp : pctor = "Par"
                            · subst hp
                              cases pargs with
                              | cons parg ptail =>
                                  cases ptail with
                                  | cons _ _ => simp [scopeExtrusionStep] at hstep
                                  | nil =>
                                      cases parg with
                                      | collection kind elems restSlot =>
                                          cases kind with
                                          | hashBag =>
                                              cases restSlot with
                                              | none =>
                                                  simp only [scopeExtrusionStep, ↓reduceIte,
                                                    List.mem_filterMap, Option.bind_eq_bind,
                                                    Option.bind_eq_some_iff, Option.some.injEq] at hstep
                                                  obtain ⟨final, hfinMem, pVal, hpLu, rVal, hrLu,
                                                    pOut, hpOut, rOut, hrOut, rfl⟩ := hstep
                                                  have hmatch : MatchesScopedRest Element .hashBag 0 1 0
                                                      [] [.fvar "p"] (some restSpec) elems final :=
                                                    (matchScopedCollection_exact (fun _ _ _ _ _ => Iff.rfl)
                                                      .hashBag 0 1 0 [] final [.fvar "p"] elems (some restSpec)).mp hfinMem
                                                  obtain ⟨-, selected, restElems, hpres, hinstRows, hinstRest⟩ :=
                                                    matchesScopedRest_instance_sound hElemSound hElemMono hmatch
                                                  cases hinstRows with
                                                  | cons hHead hTail =>
                                                      cases hTail
                                                      obtain ⟨nm, pBody, hsch, hpLu', hpScoped, hpEq⟩ := hHead
                                                      rw [hpEq] at hpres
                                                      have hnm : nm = "p" := (Pattern.fvar.inj hsch).symm
                                                      subst hnm
                                                      rw [hpLu', Option.some.injEq] at hpLu
                                                      subst hpLu
                                                      have hpOutEq : pOut = pBody := by
                                                        rw [instantiateValue?_closed_eq hpScoped, Option.some.injEq] at hpOut
                                                        exact hpOut.symm
                                                      subst pOut
                                                      cases hinstRest with
                                                      | rest hrLu' hrDeps hrInst =>
                                                          rw [hrLu', Option.some.injEq] at hrLu
                                                          subst hrLu
                                                          rw [hrInst, Option.some.injEq] at hrOut
                                                          subst hrOut
                                                          obtain ⟨rBody, hrBodyEq, hrAmb, -, hrScoped, -, hrMap, -⟩ :=
                                                            (instantiateRest?_eq_some_iff ..).mp hrInst
                                                          have hfinRec : arrange .hashBag rBody = rBody := by
                                                            obtain ⟨_, _, _, _, _, hfin⟩ := hmatch
                                                            cases hfin with
                                                            | rest hrec hassign =>
                                                                obtain ⟨-, hlu⟩ := assign_extends hassign
                                                                rw [hrLu', Option.some.injEq] at hlu
                                                                subst hlu
                                                                obtain ⟨-, -, ⟨bs, hbc, hcan, -⟩, -⟩ :=
                                                                  recoverRest_forward .hashBag [nameTy] 0 1 [.bvar 0] _ _ hrec
                                                                rw [hrBodyEq, Pattern.collection.injEq] at hbc
                                                                exact hbc.2.1 ▸ hcan
                                                          have hrBodyScoped : (Pattern.collection .hashBag rBody none).isWellScopedAt 1 = true := by
                                                            simpa [restSpec, hrDeps, hrAmb] using hrScoped
                                                          have hrElemsEq : restElems = rBody := by
                                                            rw [← hrMap, hrDeps]
                                                            exact map_occurrence_one_id hrBodyScoped
                                                          rw [hrElemsEq] at hpres ⊢
                                                          refine ⟨binder, elems, pBody, rBody, hpScoped, hrBodyScoped,
                                                            rfl, hpres, ?_⟩
                                                          rw [hfinRec]
                                              | some _ => simp [scopeExtrusionStep] at hstep
                                          | vec => simp [scopeExtrusionStep] at hstep
                                          | hashSet => simp [scopeExtrusionStep] at hstep
                                      | _ => simp [scopeExtrusionStep] at hstep
                              | nil => simp [scopeExtrusionStep] at hstep
                            · simp [scopeExtrusionStep, hp] at hstep
                        | _ => simp [scopeExtrusionStep] at hstep
                    | _ => simp [scopeExtrusionStep] at hstep
            | nil => simp [scopeExtrusionStep] at hstep
    | _ => simp [scopeExtrusionStep] at hstep
  · rintro ⟨binder, elems, pBody, restBody, hpScoped, hrestScoped, rfl, hpres, rfl⟩
    let θ : ScopedRuleMatching.Assignment :=
      [("p", ⟨[], 0, pBody⟩),
       ("rest", ⟨[nameTy], 0, .collection .hashBag restBody none⟩)]
    let boundNames : Nat → Pattern → List String := fun _ _ => ["p"]
    have hValidRest : ∀ r, some restSpec = some r → ∃ indices, r.validAt 1 = some indices := by
      rintro r ⟨rfl⟩
      exact ⟨[0], by decide⟩
    have hInitSub : SubAssignmentUpToRest .hashBag (some "rest") [] θ := by
      intro _ _ h; simp [ScopedRuleMatching.lookup] at h
    have hElemComplete : ∀ i a schema t,
        SubAssignmentUpToRest .hashBag (some "rest") a θ →
        ElemInst i θ schema t →
        ∃ a', Element i a schema t a' ∧ Extends a a' ∧
          SubAssignmentUpToRest .hashBag (some "rest") a' θ ∧
          ∀ nm ∈ boundNames i schema, (ScopedRuleMatching.lookup a' nm).isSome := by
      rintro i a schema t hsub ⟨name, pb, rfl, hθlu, hpbScoped, htEq⟩
      subst t
      have hnameP : name = "p" := by
        by_cases h1 : name = "p"
        · exact h1
        · rw [lookup_cons_ne (Ne.symm h1)] at hθlu
          by_cases h2 : name = "rest"
          · subst h2
            rw [lookup_cons_eq] at hθlu
            cases hθlu
          · rw [lookup_cons_ne (Ne.symm h2)] at hθlu
            simp [ScopedRuleMatching.lookup] at hθlu
      subst hnameP
      have hrecP : recoverValue? [] 0 1 [] pb = some ⟨[], 0, pb⟩ := by
        conv_lhs => rw [← substitute_occurrence_zero_id (depth := 1) hpbScoped]
        exact recoverValue?_substitute (dependencies := []) (ambient := 0)
          (arguments := []) (depth := 1) (indices := []) (by decide) rfl
          (by simpa using hpbScoped)
      obtain ⟨a', hassign, hsub'⟩ :=
        assign_subAssignment_nonRest (by decide) hsub hθlu
      obtain ⟨hext', hlu'⟩ := assign_extends hassign
      refine ⟨a', ?_, hext', hsub', ?_⟩
      · simp only [Element, elemFun, matchVarElem, hrecP, Option.mem_toList]
        exact hassign
      · intro nm hnm
        simp only [boundNames, List.mem_singleton] at hnm
        subst hnm
        simp [hlu']
    have hθP : ScopedRuleMatching.lookup θ "p" = some ⟨[], 0, pBody⟩ :=
      lookup_cons_eq "p" _ _
    have hθRest : ScopedRuleMatching.lookup θ "rest" =
        some ⟨[nameTy], 0, .collection .hashBag restBody none⟩ := by
      rw [lookup_cons_ne (by decide), lookup_cons_eq]
    have hInst : InstantiatesScopedRest ElemInst .hashBag 0 1 0 θ
        [.fvar "p"] (some restSpec) elems := by
      refine ⟨[pBody], restBody, hpres, .cons ?_ .nil, ?_⟩
      · exact ⟨"p", pBody, rfl, hθP, hpScoped, rfl⟩
      · exact .rest hθRest rfl (instantiateRest?_open1_eq hrestScoped)
    obtain ⟨final, hMatch, -, -, hBoundP, hBoundRest⟩ :=
      matchesScopedRest_instance_complete (boundNames := boundNames)
        hValidRest hInitSub hElemComplete hInst
    have hfinMem : final ∈ matchScopedCollection elemFun .hashBag 0 1 0 []
        [.fvar "p"] (some restSpec) elems :=
      (matchScopedCollection_exact (fun _ _ _ _ _ => Iff.rfl)
        .hashBag 0 1 0 [] final [.fvar "p"] elems (some restSpec)).mpr hMatch
    have hpFin : ScopedRuleMatching.lookup final "p" = some ⟨[], 0, pBody⟩ := by
      have h := hBoundP 0 (by simp) "p" (by simp [boundNames]) (by decide)
      rwa [hθP] at h
    have hrFin : ScopedRuleMatching.lookup final "rest" =
        some ⟨[nameTy], 0, .collection .hashBag (arrange .hashBag restBody) none⟩ := by
      have h := hBoundRest restSpec ⟨[nameTy], 0, .collection .hashBag restBody none⟩
        rfl hθRest
      simpa [canonRestValue] using h
    have hArrScoped : (Pattern.collection .hashBag (arrange .hashBag restBody) none).isWellScopedAt 1 = true := by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
      have hE := (ScopedPattern.isWellScopedListAt_eq_true_iff 1 restBody).mp hrestScoped
      exact fun e he => hE e ((arrange_mem e).mp he)
    simp only [scopeExtrusionStep, ↓reduceIte, List.mem_filterMap]
    refine ⟨final, hfinMem, ?_⟩
    simp only [hpFin, hrFin, Option.bind_eq_bind, Option.bind_some,
      instantiateValue?_closed_eq hpScoped, instantiateRest?_open1_eq hArrScoped]

/-- Element matcher for the two explicit schemas of scoped `COMM`:
- index `0`: `send(k, v)` with `v` closed (`0` dependencies);
- index `1`: `recv(k, y. body[y])` with `body` depending on `y` (`1` dependency). -/
def matchCommElem (index : Nat)
    (assignment : ScopedRuleMatching.Assignment)
    (_schema target : Pattern) : List ScopedRuleMatching.Assignment :=
  match index, target with
  | 0, .apply "send" [.bvar 0, vTarget] =>
      match recoverValue? [] 0 1 [] vTarget with
      | none => []
      | some vVal => (ScopedRuleMatching.assign assignment "v" vVal).toList
  | 1, .apply "recv" [.bvar 0, .lambda _ bodyTarget] =>
      match recoverValue? [nameTy] 0 2 [.bvar 0] bodyTarget with
      | none => []
      | some bodyVal => (ScopedRuleMatching.assign assignment "body" bodyVal).toList
  | _, _ => []

/-- Execute scoped `COMM` with a single rest:
`New(k. Par(send(k, v), recv(k, y. body[y]), ...rest[k])) ~>
 New(k. Par(body[v], ...rest[k]))`. -/
def scopedCommStep (openRest : Bool) (term : Pattern) : List Pattern :=
  let restSpec : ScopedRest :=
    if openRest then
      { name := "rest", dependencies := [nameTy], arguments := [.bvar 0] }
    else
      ScopedRest.closed "rest"
  let restArgs : List Pattern := if openRest then [.bvar 0] else []
  match term with
  | .apply "New" [.lambda _ (.apply "Par" [.collection .hashBag elems none])] =>
      let found :=
        matchScopedCollection matchCommElem
          .hashBag 0 1 0 [] [.fvar "sendSlot", .fvar "recvSlot"]
          (some restSpec) elems
      found.filterMap fun assignment => do
        let vVal ← ScopedRuleMatching.lookup assignment "v"
        let bodyVal ← ScopedRuleMatching.lookup assignment "body"
        let rVal ← ScopedRuleMatching.lookup assignment "rest"
        let vAtK ← instantiateValue? vVal 0 1 []
        let bodySubst ← instantiateValue? bodyVal 0 1 [vAtK]
        let rOut ← instantiateRest? .hashBag rVal 0 1 restArgs
        some (mkNew (mkPar (bodySubst :: rOut)))
  | _ => []

/-- Separating pair 2 (Scoped `COMM` with bystander):
- With `monitor(k)` alongside `send`/`recv`, open `...rest[k]` fires `COMM`
  cleanly while closed `...rest` is completely blocked.
- With `log(a)` alongside `send`/`recv`, both open and closed rests fire
  identically. -/
theorem scopedComm_separates_open_vs_closed :
    let sendKA := mkSend (.bvar 0) constA
    let recvKY := mkRecv (.bvar 0) (.bvar 0)
    let c₁ := mkNew (mkPar [sendKA, recvKY, monitorK])
    let c₂ := mkNew (mkPar [sendKA, recvKY, logA])
    scopedCommStep true c₁ = [mkNew (mkPar [constA, monitorK])] ∧
    scopedCommStep false c₁ = [] ∧
    scopedCommStep true c₂ = [mkNew (mkPar [constA, logA])] ∧
    scopedCommStep false c₂ = [mkNew (mkPar [constA, logA])] := by
  simp only [scopedCommStep, matchScopedCollection, scopedAllocations,
    finishScopedRest?, recoverRest?, arrange_eq_exec]
  decide

private theorem instantiateValue?_comm_body {vBody body : Pattern}
    (hv : vBody.isWellScopedAt 0 = true) (hb : body.isWellScopedAt 1 = true) :
    instantiateValue? ⟨[nameTy], 0, body⟩ 0 1 [vBody] =
      some (instantiateBVar vBody body) := by
  have hv1 : vBody.isWellScopedAt 1 = true := ScopedPattern.isWellScopedAt_mono hv (by omega)
  have hsub : ContextSubstitution.substitute (occurrenceAssignment 1 1 [vBody]) body =
      instantiateBVar vBody body := by
    rw [← substitute_single_eq_instantiateBVar]
    exact substitute_congr_of_isWellScopedAt
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        rfl) hb
  have hresScoped : (instantiateBVar vBody body).isWellScopedAt 1 = true :=
    ScopedPattern.isWellScopedAt_mono
      (instantiateBVar_isWellScoped hb hv) (by omega)
  apply (instantiateValue?_eq_some_iff ..).mpr
  exact ⟨rfl, rfl, hb, by simp [hv1], hsub, hresScoped⟩

/-- Rule-level `compile_iff` corollary for scoped `COMM`, derived directly from
`matchScopedCollection_exact`, `matchesScopedRest_instance_sound`, and
`matchesScopedRest_instance_complete`:
`reduct ∈ scopedCommStep true target` holds if and only if there exist
well-scoped `vBody` (depth `0`), `body` (depth `1`), and `restBody` (depth `1`)
whose instantiated LHS `New(k. Par(send(k, v), recv(k, y. body[y]), ...rest[k]))`
presents `target` and whose instantiated RHS `New(k. Par(body[v], ...rest[k]))`
equals `reduct` (up to `arrange .hashBag`). -/
theorem scopedComm_iff_instance (target reduct : Pattern) :
    reduct ∈ scopedCommStep true target ↔
      ∃ (newBinder recvBinder : Option String) (elems : List Pattern)
        (vBody body : Pattern) (restBody : List Pattern),
        vBody.isWellScopedAt 0 = true ∧
        body.isWellScopedAt 1 = true ∧
        (Pattern.collection .hashBag restBody none).isWellScopedAt 1 = true ∧
        target = .apply "New" [.lambda newBinder
          (.apply "Par" [.collection .hashBag elems none])] ∧
        Presents .hashBag elems
          ([.apply "send" [.bvar 0, vBody],
            .apply "recv" [.bvar 0, .lambda recvBinder body]] ++ restBody) ∧
        reduct = mkNew (mkPar (instantiateBVar vBody body :: arrange .hashBag restBody)) := by
  let restSpec : ScopedRest :=
    { name := "rest", dependencies := [nameTy], arguments := [.bvar 0] }
  let Element : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern →
      ScopedRuleMatching.Assignment → Prop :=
    fun i a schema t a' => a' ∈ matchCommElem i a schema t
  let ElemInst : Nat → ScopedRuleMatching.Assignment → Pattern → Pattern → Prop :=
    fun i θ _ t =>
      match i with
      | 0 => ∃ vBody, ScopedRuleMatching.lookup θ "v" = some ⟨[], 0, vBody⟩ ∧
          vBody.isWellScopedAt 0 = true ∧ t = .apply "send" [.bvar 0, vBody]
      | 1 => ∃ body recvBinder,
          ScopedRuleMatching.lookup θ "body" = some ⟨[nameTy], 0, body⟩ ∧
          body.isWellScopedAt 1 = true ∧
          t = .apply "recv" [.bvar 0, .lambda recvBinder body]
      | _ => False
  have hElemSound : ∀ i a₁ schema t a₂,
      Element i a₁ schema t a₂ → Extends a₁ a₂ ∧ ElemInst i a₂ schema t := by
    intro i a₁ schema t a₂ hmem
    cases i with
    | zero =>
        cases t with
        | apply ctor args =>
            by_cases hsend : ctor = "send"
            · subst hsend
              cases args with
              | cons c rest =>
                  cases c with
                  | bvar idx =>
                      cases idx with
                      | zero =>
                          cases rest with
                          | cons vTarget tail =>
                              cases tail with
                              | cons _ _ => simp [Element, matchCommElem] at hmem
                              | nil =>
                                  simp only [Element, matchCommElem] at hmem
                                  cases hrec : recoverValue? [] 0 1 [] vTarget with
                                  | none => simp [hrec] at hmem
                                  | some vVal =>
                                      rw [hrec] at hmem
                                      simp only [Option.mem_toList] at hmem
                                      obtain ⟨hext, hlu⟩ := assign_extends hmem
                                      obtain ⟨hvEq, hvScoped, -, hvSub⟩ := recoverValue?_instance hrec
                                      have hvTarget : vTarget = vVal.body := by
                                        rw [← hvSub]
                                        exact substitute_occurrence_zero_id hvScoped
                                      refine ⟨hext, vVal.body, ?_, hvScoped, by rw [hvTarget]⟩
                                      rwa [← hvEq]
                          | nil => simp [Element, matchCommElem] at hmem
                      | succ _ => simp [Element, matchCommElem] at hmem
                  | _ => simp [Element, matchCommElem] at hmem
              | nil => simp [Element, matchCommElem] at hmem
            · simp [Element, matchCommElem, hsend] at hmem
        | _ => simp [Element, matchCommElem] at hmem
    | succ i' =>
        cases i' with
        | zero =>
            cases t with
            | apply ctor args =>
                by_cases hrecv : ctor = "recv"
                · subst hrecv
                  cases args with
                  | cons c rest =>
                      cases c with
                      | bvar idx =>
                          cases idx with
                          | zero =>
                              cases rest with
                              | cons lamArg tail =>
                                  cases tail with
                                  | cons _ _ => simp [Element, matchCommElem] at hmem
                                  | nil =>
                                      cases lamArg with
                                      | lambda recvBinder bodyTarget =>
                                          simp only [Element, matchCommElem] at hmem
                                          cases hrec : recoverValue? [nameTy] 0 2 [.bvar 0] bodyTarget with
                                          | none => simp [hrec] at hmem
                                          | some bodyVal =>
                                              rw [hrec] at hmem
                                              simp only [Option.mem_toList] at hmem
                                              obtain ⟨hext, hlu⟩ := assign_extends hmem
                                              obtain ⟨hbEq, hbScoped, -, hbSub⟩ := recoverValue?_instance hrec
                                              have hbTarget : bodyTarget = bodyVal.body := by
                                                rw [← hbSub]
                                                exact substitute_occurrence_one_id hbScoped
                                              refine ⟨hext, bodyVal.body, recvBinder, ?_, hbScoped,
                                                by rw [hbTarget]⟩
                                              rwa [← hbEq]
                                      | _ => simp [Element, matchCommElem] at hmem
                              | nil => simp [Element, matchCommElem] at hmem
                          | succ _ => simp [Element, matchCommElem] at hmem
                      | _ => simp [Element, matchCommElem] at hmem
                  | nil => simp [Element, matchCommElem] at hmem
                · simp [Element, matchCommElem, hrecv] at hmem
            | _ => simp [Element, matchCommElem] at hmem
        | succ _ => simp [Element, matchCommElem] at hmem
  have hElemMono : ∀ i a₁ a₂ schema t, Extends a₁ a₂ →
      ElemInst i a₁ schema t → ElemInst i a₂ schema t := by
    intro i a₁ a₂ schema t hext hinst
    cases i with
    | zero =>
        obtain ⟨vBody, hlu, hsc, ht⟩ := hinst
        exact ⟨vBody, hext "v" _ hlu, hsc, ht⟩
    | succ i' =>
        cases i' with
        | zero =>
            obtain ⟨body, rb, hlu, hsc, ht⟩ := hinst
            exact ⟨body, rb, hext "body" _ hlu, hsc, ht⟩
        | succ _ => exact hinst
  constructor
  · intro hstep
    cases target with
    | apply ctor args =>
        by_cases hnew : ctor = "New"
        · subst hnew
          cases args with
          | cons arg tail =>
              cases tail with
              | cons _ _ => simp [scopedCommStep] at hstep
              | nil =>
                  cases arg with
                  | lambda newBinder bodyPat =>
                      cases bodyPat with
                      | apply pctor pargs =>
                          by_cases hp : pctor = "Par"
                          · subst hp
                            cases pargs with
                            | cons parg ptail =>
                                cases ptail with
                                | cons _ _ => simp [scopedCommStep] at hstep
                                | nil =>
                                    cases parg with
                                    | collection kind elems restSlot =>
                                        cases kind with
                                        | hashBag =>
                                            cases restSlot with
                                            | none =>
                                                simp only [scopedCommStep, ↓reduceIte,
                                                  List.mem_filterMap, Option.bind_eq_bind,
                                                  Option.bind_eq_some_iff, Option.some.injEq] at hstep
                                                obtain ⟨final, hfinMem, vVal, hvLu, bodyVal, hbLu,
                                                  rVal, hrLu, vAtK, hvAtK, bodySubst, hbodySubst,
                                                  rOut, hrOut, rfl⟩ := hstep
                                                have hmatch : MatchesScopedRest Element .hashBag 0 1 0
                                                    [] [.fvar "sendSlot", .fvar "recvSlot"]
                                                    (some restSpec) elems final :=
                                                  (matchScopedCollection_exact (fun _ _ _ _ _ => Iff.rfl)
                                                    .hashBag 0 1 0 [] final
                                                    [.fvar "sendSlot", .fvar "recvSlot"]
                                                    elems (some restSpec)).mp hfinMem
                                                obtain ⟨-, selected, restElems, hpres, hinstRows, hinstRest⟩ :=
                                                  matchesScopedRest_instance_sound hElemSound hElemMono hmatch
                                                cases hinstRows with
                                                | cons hRow0 hRest0 =>
                                                    cases hRest0 with
                                                    | cons hRow1 hRest1 =>
                                                        cases hRest1
                                                        obtain ⟨vBody, hvLu', hvScoped, ht0⟩ := hRow0
                                                        obtain ⟨body, recvBinder, hbLu', hbScoped, ht1⟩ := hRow1
                                                        rw [ht0, ht1] at hpres
                                                        rw [hvLu', Option.some.injEq] at hvLu
                                                        subst hvLu
                                                        rw [hbLu', Option.some.injEq] at hbLu
                                                        subst hbLu
                                                        have hvAtKEq : vAtK = vBody := by
                                                          rw [instantiateValue?_closed_eq hvScoped, Option.some.injEq] at hvAtK
                                                          exact hvAtK.symm
                                                        subst vAtK
                                                        have hbSubstEq : bodySubst = instantiateBVar vBody body := by
                                                          rw [instantiateValue?_comm_body hvScoped hbScoped,
                                                            Option.some.injEq] at hbodySubst
                                                          exact hbodySubst.symm
                                                        subst hbSubstEq
                                                        cases hinstRest with
                                                        | rest hrLu' hrDeps hrInst =>
                                                            rw [hrLu', Option.some.injEq] at hrLu
                                                            subst hrLu
                                                            rw [hrInst, Option.some.injEq] at hrOut
                                                            subst hrOut
                                                            obtain ⟨rBody, hrBodyEq, hrAmb, -, hrScoped, -, hrMap, -⟩ :=
                                                              (instantiateRest?_eq_some_iff ..).mp hrInst
                                                            have hfinRec : arrange .hashBag rBody = rBody := by
                                                              obtain ⟨_, _, _, _, _, hfin⟩ := hmatch
                                                              cases hfin with
                                                              | rest hrec hassign =>
                                                                  obtain ⟨-, hlu⟩ := assign_extends hassign
                                                                  rw [hrLu', Option.some.injEq] at hlu
                                                                  subst hlu
                                                                  obtain ⟨-, -, ⟨bs, hbc, hcan, -⟩, -⟩ :=
                                                                    recoverRest_forward .hashBag [nameTy] 0 1 [.bvar 0] _ _ hrec
                                                                  rw [hrBodyEq, Pattern.collection.injEq] at hbc
                                                                  exact hbc.2.1 ▸ hcan
                                                            have hrBodyScoped : (Pattern.collection .hashBag rBody none).isWellScopedAt 1 = true := by
                                                              simpa [restSpec, hrDeps, hrAmb] using hrScoped
                                                            have hrElemsEq : restElems = rBody := by
                                                              rw [← hrMap, hrDeps]
                                                              exact map_occurrence_one_id hrBodyScoped
                                                            rw [hrElemsEq] at hpres ⊢
                                                            refine ⟨newBinder, recvBinder, elems, vBody, body, rBody,
                                                              hvScoped, hbScoped, hrBodyScoped, rfl, hpres, ?_⟩
                                                            rw [hfinRec]
                                            | some _ => simp [scopedCommStep] at hstep
                                        | vec => simp [scopedCommStep] at hstep
                                        | hashSet => simp [scopedCommStep] at hstep
                                    | _ => simp [scopedCommStep] at hstep
                            | nil => simp [scopedCommStep] at hstep
                          · simp [scopedCommStep, hp] at hstep
                      | _ => simp [scopedCommStep] at hstep
                  | _ => simp [scopedCommStep] at hstep
          | nil => simp [scopedCommStep] at hstep
        · simp [scopedCommStep, hnew] at hstep
    | _ => simp [scopedCommStep] at hstep
  · rintro ⟨newBinder, recvBinder, elems, vBody, body, restBody,
      hvScoped, hbScoped, hrestScoped, rfl, hpres, rfl⟩
    let θ : ScopedRuleMatching.Assignment :=
      [("v", ⟨[], 0, vBody⟩),
       ("body", ⟨[nameTy], 0, body⟩),
       ("rest", ⟨[nameTy], 0, .collection .hashBag restBody none⟩)]
    let boundNames : Nat → Pattern → List String :=
      fun i _ => if i == 0 then ["v"] else if i == 1 then ["body"] else []
    have hValidRest : ∀ r, some restSpec = some r → ∃ indices, r.validAt 1 = some indices := by
      rintro r ⟨rfl⟩
      exact ⟨[0], by decide⟩
    have hInitSub : SubAssignmentUpToRest .hashBag (some "rest") [] θ := by
      intro _ _ h; simp [ScopedRuleMatching.lookup] at h
    have hElemComplete : ∀ i a schema t,
        SubAssignmentUpToRest .hashBag (some "rest") a θ →
        ElemInst i θ schema t →
        ∃ a', Element i a schema t a' ∧ Extends a a' ∧
          SubAssignmentUpToRest .hashBag (some "rest") a' θ ∧
          ∀ nm ∈ boundNames i schema, (ScopedRuleMatching.lookup a' nm).isSome := by
      intro i a schema t hsub hinst
      cases i with
      | zero =>
          obtain ⟨vb, hθv, hvbScoped, ht0⟩ := hinst
          subst ht0
          have hrecV : recoverValue? [] 0 1 [] vb = some ⟨[], 0, vb⟩ := by
            conv_lhs => rw [← substitute_occurrence_zero_id (depth := 1) hvbScoped]
            exact recoverValue?_substitute (dependencies := []) (ambient := 0)
              (arguments := []) (depth := 1) (indices := []) (by decide) rfl
              (by simpa using hvbScoped)
          obtain ⟨a', hassign, hsub'⟩ :=
            assign_subAssignment_nonRest (by decide) hsub hθv
          obtain ⟨hext', hlu'⟩ := assign_extends hassign
          refine ⟨a', ?_, hext', hsub', ?_⟩
          · simp only [Element, matchCommElem, hrecV, Option.mem_toList]
            exact hassign
          · intro nm hnm
            simp only [boundNames, beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hnm
            subst hnm
            simp [hlu']
      | succ i' =>
          cases i' with
          | zero =>
              obtain ⟨bd, rb, hθb, hbdScoped, ht1⟩ := hinst
              subst ht1
              have hrecB : recoverValue? [nameTy] 0 2 [.bvar 0] bd = some ⟨[nameTy], 0, bd⟩ := by
                conv_lhs => rw [← substitute_occurrence_one_id (depth := 2) hbdScoped]
                exact recoverValue?_substitute (dependencies := [nameTy]) (ambient := 0)
                  (arguments := [.bvar 0]) (depth := 2) (indices := [0]) (by decide) rfl
                  (by simpa using hbdScoped)
              obtain ⟨a', hassign, hsub'⟩ :=
                assign_subAssignment_nonRest (by decide) hsub hθb
              obtain ⟨hext', hlu'⟩ := assign_extends hassign
              refine ⟨a', ?_, hext', hsub', ?_⟩
              · simp only [Element, matchCommElem, hrecB, Option.mem_toList]
                exact hassign
              · intro nm hnm
                have hbn : boundNames 1 schema = ["body"] := rfl
                rw [hbn, List.mem_singleton] at hnm
                subst hnm
                simp [hlu']
          | succ _ => exact False.elim hinst
    have hθV : ScopedRuleMatching.lookup θ "v" = some ⟨[], 0, vBody⟩ :=
      lookup_cons_eq "v" _ _
    have hθBody : ScopedRuleMatching.lookup θ "body" = some ⟨[nameTy], 0, body⟩ := by
      rw [lookup_cons_ne (by decide), lookup_cons_eq]
    have hθRest : ScopedRuleMatching.lookup θ "rest" =
        some ⟨[nameTy], 0, .collection .hashBag restBody none⟩ := by
      rw [lookup_cons_ne (by decide), lookup_cons_ne (by decide), lookup_cons_eq]
    have hInst : InstantiatesScopedRest ElemInst .hashBag 0 1 0 θ
        [.fvar "sendSlot", .fvar "recvSlot"] (some restSpec) elems := by
      refine ⟨[.apply "send" [.bvar 0, vBody], .apply "recv" [.bvar 0, .lambda recvBinder body]],
        restBody, hpres, .cons ?_ (.cons ?_ .nil), ?_⟩
      · exact ⟨vBody, hθV, hvScoped, rfl⟩
      · exact ⟨body, recvBinder, hθBody, hbScoped, rfl⟩
      · exact .rest hθRest rfl (instantiateRest?_open1_eq hrestScoped)
    obtain ⟨final, hMatch, -, -, hBound, hBoundRest⟩ :=
      matchesScopedRest_instance_complete (boundNames := boundNames)
        hValidRest hInitSub hElemComplete hInst
    have hfinMem : final ∈ matchScopedCollection matchCommElem .hashBag 0 1 0 []
        [.fvar "sendSlot", .fvar "recvSlot"] (some restSpec) elems :=
      (matchScopedCollection_exact (fun _ _ _ _ _ => Iff.rfl)
        .hashBag 0 1 0 [] final [.fvar "sendSlot", .fvar "recvSlot"]
        elems (some restSpec)).mpr hMatch
    have hvFin : ScopedRuleMatching.lookup final "v" = some ⟨[], 0, vBody⟩ := by
      have h := hBound 0 (by simp) "v" (by simp [boundNames]) (by decide)
      rwa [hθV] at h
    have hbFin : ScopedRuleMatching.lookup final "body" = some ⟨[nameTy], 0, body⟩ := by
      have h := hBound 1 (by simp) "body" (by simp [boundNames]) (by decide)
      rwa [hθBody] at h
    have hrFin : ScopedRuleMatching.lookup final "rest" =
        some ⟨[nameTy], 0, .collection .hashBag (arrange .hashBag restBody) none⟩ := by
      have h := hBoundRest restSpec ⟨[nameTy], 0, .collection .hashBag restBody none⟩
        rfl hθRest
      simpa [canonRestValue] using h
    have hArrScoped : (Pattern.collection .hashBag (arrange .hashBag restBody) none).isWellScopedAt 1 = true := by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
      have hE := (ScopedPattern.isWellScopedListAt_eq_true_iff 1 restBody).mp hrestScoped
      exact fun e he => hE e ((arrange_mem e).mp he)
    simp only [scopedCommStep, ↓reduceIte, List.mem_filterMap]
    refine ⟨final, hfinMem, ?_⟩
    simp only [hvFin, hbFin, hrFin, Option.bind_eq_bind, Option.bind_some,
      instantiateValue?_closed_eq hvScoped, instantiateValue?_comm_body hvScoped hbScoped,
      instantiateRest?_open1_eq hArrScoped]

/-! ### Part (c) Controls: Ambiguity & Outer-Substitution Counterexamples -/

/-- All canonical sub-collections of `[a, b]` (ordered canonically by `arrange`). -/
def canonicalSublistsAB : List (List Pattern) :=
  [[], [constA], [constB], [constA, constB]]

/-- Two rests `{...r1, ...r2[k]}` on the 2-element `k`-free bag `{a, b}` admit
`2² = 4` distinct canonical multiset partitions (exponential `2^m` in general),
`3² = 9` distinct canonical set covers (`3^m` in general), and `2 + 1 = 3`
vector splits (`m + 1` in general). -/
theorem twoRest_ambiguity_counts :
    let bagSplits :=
      canonicalSublistsAB.flatMap fun r₁ =>
        canonicalSublistsAB.filterMap fun r₂ =>
          if arrange .hashBag (r₁ ++ r₂) == arrange .hashBag [constA, constB] then
            some (r₁, r₂)
          else none
    let setSplits :=
      canonicalSublistsAB.flatMap fun r₁ =>
        canonicalSublistsAB.filterMap fun r₂ =>
          if arrange .hashSet (r₁ ++ r₂) == arrange .hashSet [constA, constB] then
            some (r₁, r₂)
          else none
    let vecSplits : List (List Pattern × List Pattern) :=
      [([], [constA, constB]), ([constA], [constB]), ([constA, constB], [])]
    bagSplits.length = 4 ∧
    setSplits.length = 9 ∧
    vecSplits.length = 3 ∧
    vecSplits.all (fun p => p.1 ++ p.2 == [constA, constB]) = true := by
  simp only [arrange_eq_exec]
  decide

/-- Repeated local binder `...rest[k, k]` fails `variableSpine?` and admits two
distinct canonical well-scoped rest values that both instantiate to `{a(k)}`. -/
theorem repeatedBinder_ambiguity :
    let args : List Pattern := [.bvar 0, .bvar 0]
    let target : List Pattern := [.apply "a" [.bvar 0]]
    let v₁ : ContextualValue :=
      ⟨[nameTy, nameTy], 0, .collection .hashBag [.apply "a" [.bvar 0]] none⟩
    let v₂ : ContextualValue :=
      ⟨[nameTy, nameTy], 0, .collection .hashBag [.apply "a" [.bvar 1]] none⟩
    variableSpine? 1 args = none ∧
    recoverRest? .hashBag [nameTy, nameTy] 0 1 args target = none ∧
    v₁ ≠ v₂ ∧
    instantiateRest? .hashBag v₁ 0 1 args = some target ∧
    instantiateRest? .hashBag v₂ 0 1 args = some target := by
  decide

/-- Non-bound arguments (`...rest[f(c)]`, `...rest[k, f(k)]`, `...rest[x]`, and
ambient `...rest[bvar 1]` at `depth = 1`) all fail `variableSpine?`; compound
arguments admit distinct well-scoped rest values instantiating to the same
target. -/
theorem nonBoundArg_ambiguity :
    let fc : Pattern := .apply "f" [constC]
    let fk : Pattern := .apply "f" [.bvar 0]
    let w₁ : ContextualValue := ⟨[nameTy], 0, .collection .hashBag [.bvar 0] none⟩
    let w₂ : ContextualValue := ⟨[nameTy], 0, .collection .hashBag [fc] none⟩
    let u₁ : ContextualValue := ⟨[nameTy, nameTy], 0, .collection .hashBag [.bvar 1] none⟩
    let u₂ : ContextualValue :=
      ⟨[nameTy, nameTy], 0, .collection .hashBag [.apply "f" [.bvar 0]] none⟩
    variableSpine? 0 [fc] = none ∧
    variableSpine? 1 [.bvar 0, fk] = none ∧
    variableSpine? 0 [.fvar "x"] = none ∧
    variableSpine? 1 [.bvar 1] = none ∧
    w₁ ≠ w₂ ∧
    instantiateRest? .hashBag w₁ 0 0 [fc] = some [fc] ∧
    instantiateRest? .hashBag w₂ 0 0 [fc] = some [fc] ∧
    u₁ ≠ u₂ ∧
    instantiateRest? .hashBag u₁ 0 1 [.bvar 0, fk] = some [fk] ∧
    instantiateRest? .hashBag u₂ 0 1 [.bvar 0, fk] = some [fk] := by
  decide

/-- Outer-substitution non-stability counterexample for an outer free-variable
argument `...rest[a]` (`a = .fvar "a"`):
under the outer substitution `θ = [y ↦ a]` (which does not even modify the
pattern argument `a`), naive free-variable abstraction (`closeFVar 0 "a"`) on
`{f(y)}` does not commute with `outerFVarSubst`:
- abstracting `"a"` before `θ` yields `[z]. {f(a)}` (constant in `z`);
- applying `θ` before abstracting `"a"` yields `[z]. {f(z)}` (dependent on `z`).
Instantiating the two recovered bodies at `c` produces distinct reducts. -/
theorem outerFVarArg_breaks_stability :
    let target : List Pattern := [.apply "f" [.fvar "y"]]
    let θ := singleFVarSubst "y" (.fvar "a")
    let abstractThenSubst : List Pattern :=
      (target.map (closeFVar 0 "a")).map (outerFVarSubst 1 θ)
    let substThenAbstract : List Pattern :=
      (target.map (outerFVarSubst 0 θ)).map (closeFVar 0 "a")
    let vBefore : ContextualValue :=
      ⟨[nameTy], 0, .collection .hashBag abstractThenSubst none⟩
    let vAfter : ContextualValue :=
      ⟨[nameTy], 0, .collection .hashBag substThenAbstract none⟩
    abstractThenSubst = [.apply "f" [.fvar "a"]] ∧
    substThenAbstract = [.apply "f" [.bvar 0]] ∧
    abstractThenSubst ≠ substThenAbstract ∧
    instantiateRest? .hashBag vBefore 0 0 [constC] = some [.apply "f" [.fvar "a"]] ∧
    instantiateRest? .hashBag vAfter 0 0 [constC] = some [.apply "f" [constC]] ∧
    instantiateRest? .hashBag vBefore 0 0 [constC] ≠
      instantiateRest? .hashBag vAfter 0 0 [constC] := by
  simp only [List.map_cons, List.map_nil, closeFVar, outerFVarSubst, substFVarAt,
    substFVarAtList, singleFVarSubst, liftBVars, beq_self_eq_true, ↓reduceIte]
  decide

/-- Positive stability controls for valid spines:
1. Ambient `bvar` swap `σ(0) = .bvar 1, σ(1) = .bvar 0` commutes with
   `recoverRest?` on a `HashBag` under a reversed local spine `[.bvar 1, .bvar 0]`.
2. Collapsing outer free-variable substitution `θ = [y ↦ x]` commutes with
   `recoverRest?` on a `HashSet` even as `[f(x), f(y)]` collapses to `[f(x)]`. -/
theorem validSpine_outerSubst_stability_controls :
    let swapSigma : ContextSubstitution.Assignment
      | 0 => .bvar 1
      | 1 => .bvar 0
      | n => .bvar n
    let bagRes : List Pattern := [.bvar 0, .bvar 2, .bvar 3]
    let bagRec := recoverRest? .hashBag [nameTy, nameTy] 2 2 [.bvar 1, .bvar 0] bagRes
    let bagSubRec :=
      recoverRest? .hashBag [nameTy, nameTy] 2 2 [.bvar 1, .bvar 0]
        (bagRes.map (outerBVarSubst 2 swapSigma))
    let thetaCollapse := singleFVarSubst "y" (.fvar "x")
    let setRes : List Pattern := [.apply "f" [.fvar "x"], .apply "f" [.fvar "y"], useK]
    let setRec := recoverRest? .hashSet [nameTy] 0 1 [.bvar 0] setRes
    let setSubRec :=
      recoverRest? .hashSet [nameTy] 0 1 [.bvar 0]
        (setRes.map (outerFVarSubst 1 thetaCollapse))
    bagRec.map (fun v => substValueBVar (some .hashBag) 2 swapSigma v) = bagSubRec ∧
    setRec.map (fun v => substValueFVar (some .hashSet) thetaCollapse v) = setSubRec := by
  simp only [recoverRest?, substValueBVar, substValueFVar, arrange_eq_exec]
  decide

end Controls

end Mettapedia.OSLF.MeTTaIL.ScopedCollectionRest
