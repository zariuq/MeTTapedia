module

public import Mathlib.Data.List.Basic
public import Mettapedia.OSLF.MeTTaIL.Syntax
public meta import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Substitution for MeTTaIL (Locally Nameless)

Substitution operations for the locally nameless Pattern representation.

**Capture-avoidance is not automatic here.**  De Bruijn indices make it automatic
only when the replacement is locally closed, and nothing in this file requires
that.  `applySubst [("x", .bvar 0)] (\lambda y. x)` returns `\lambda y. .bvar 0`,
capturing an index that was free outside the binder; `Match.applyBindings` does
the same. `ScopedSyntax` carries a scope-indexed representation with explicit
binder-preserving lifts, together with `untyped_disagrees_with_scoped`, which
exhibits this raw-helper defect against its lifted substitution. Scope indices
alone do not uniquely determine the lift.

## Key Operations

- `openBVar`: Replace BVar k with a term (enter binder scope)
- `closeFVar`: Replace FVar x with BVar k (abstract a free variable)
- `liftBVars`: Shift de Bruijn indices (move under additional binders)
- `substFVar`: Substitute a term for a free variable (metavar instantiation)
- `applySubst`: Apply a substitution environment to a pattern

## References

- Aydemir et al., "Engineering Formal Metatheory" (POPL 2008)
- `mettail-rust/macros/src/gen/term_ops/subst.rs`
-/

@[expose] public section

namespace Mettapedia.OSLF.MeTTaIL.Substitution

open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## Locally Nameless Core Operations -/

/-- Replace `BVar k` with term `u` (opening a binder scope). -/
def openBVar (k : Nat) (u : Pattern) : Pattern → Pattern
  | .bvar n => if n == k then u else .bvar n
  | .fvar x => .fvar x
  | .apply c args => .apply c (args.map (openBVar k u))
  | .lambda nm body => .lambda nm (openBVar (k + 1) u body)
  | .multiLambda n nms body => .multiLambda n nms (openBVar (k + n) u body)
  | .subst body repl => .subst (openBVar (k + 1) u body) (openBVar k u repl)
  | .collection ct elems rest =>
    .collection ct (elems.map (openBVar k u)) rest
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

/-- Replace `FVar x` with `BVar k` (abstracting a free variable). -/
def closeFVar (k : Nat) (x : String) : Pattern → Pattern
  | .bvar n => .bvar n
  | .fvar y => if y == x then .bvar k else .fvar y
  | .apply c args => .apply c (args.map (closeFVar k x))
  | .lambda nm body => .lambda nm (closeFVar (k + 1) x body)
  | .multiLambda n nms body => .multiLambda n nms (closeFVar (k + n) x body)
  | .subst body repl => .subst (closeFVar (k + 1) x body) (closeFVar k x repl)
  | .collection ct elems rest =>
    .collection ct (elems.map (closeFVar k x)) rest
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

mutual
/-- Shift bound variable indices >= `cutoff` by `shift`.

Written as a structural recursion with an explicit list traversal rather than
through `List.map`, so that the kernel reduces it: a shift is executed whenever
a rule moves a matched value across binders, and a definition the kernel cannot
unfold makes every such execution opaque to `decide`. -/
def liftBVars (cutoff shift : Nat) : Pattern → Pattern
  | .bvar n => if n >= cutoff then .bvar (n + shift) else .bvar n
  | .fvar x => .fvar x
  | .apply c args => .apply c (liftBVarsList cutoff shift args)
  | .lambda nm body => .lambda nm (liftBVars (cutoff + 1) shift body)
  | .multiLambda n nms body => .multiLambda n nms (liftBVars (cutoff + n) shift body)
  | .subst body repl =>
    .subst (liftBVars (cutoff + 1) shift body) (liftBVars cutoff shift repl)
  | .collection ct elems rest =>
    .collection ct (liftBVarsList cutoff shift elems) rest

def liftBVarsList (cutoff shift : Nat) : List Pattern → List Pattern
  | [] => []
  | p :: ps => liftBVars cutoff shift p :: liftBVarsList cutoff shift ps
end

/-- The explicit traversal is the map, so proofs written against the previous
shape are unaffected. -/
@[simp] theorem liftBVarsList_eq_map (cutoff shift : Nat) :
    ∀ (ps : List Pattern), liftBVarsList cutoff shift ps = ps.map (liftBVars cutoff shift)
  | [] => rfl
  | p :: ps => by
      simp only [liftBVarsList, List.map_cons, liftBVarsList_eq_map cutoff shift ps]

mutual
/-- **Lower the bound variables at or above `cutoff` by `shift`**: none when one of them falls among the `shift`
indices just above the cutoff, which lowering would remove. It inverts `liftBVars cutoff shift`
(`lowerBVars?_liftBVars`, `liftBVars_of_lowerBVars?`). -/
def lowerBVars? (cutoff shift : Nat) : Pattern → Option Pattern
  | .bvar index =>
      if index < cutoff then some (.bvar index)
      else if index < cutoff + shift then none
      else some (.bvar (index - shift))
  | .fvar name => some (.fvar name)
  | .apply label arguments => (lowerBVarsList? cutoff shift arguments).map (.apply label)
  | .lambda name body => (lowerBVars? (cutoff + 1) shift body).map (.lambda name)
  | .multiLambda arity names body => (lowerBVars? (cutoff + arity) shift body).map (.multiLambda arity names)
  | .subst body replacement =>
      (lowerBVars? (cutoff + 1) shift body).bind fun body' =>
        (lowerBVars? cutoff shift replacement).map (.subst body')
  | .collection kind elements rest => (lowerBVarsList? cutoff shift elements).map (.collection kind · rest)
termination_by structural pattern => pattern

/-- Lower every pattern of a list. -/
def lowerBVarsList? (cutoff shift : Nat) : List Pattern → Option (List Pattern)
  | [] => some []
  | pattern :: patterns =>
      (lowerBVars? cutoff shift pattern).bind fun first =>
        (lowerBVarsList? cutoff shift patterns).map (first :: ·)
termination_by structural patterns => patterns
end

mutual
/-- **Lowering undoes lifting.** -/
theorem lowerBVars?_liftBVars : ∀ (cutoff shift : Nat) (pattern : Pattern),
    lowerBVars? cutoff shift (liftBVars cutoff shift pattern) = some pattern
  | cutoff, shift, .bvar index => by
      by_cases above : index ≥ cutoff
      · simp only [liftBVars, above, ↓reduceIte, lowerBVars?]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
      · simp only [liftBVars, above, ↓reduceIte, lowerBVars?]
        rw [ite_eq_left (by omega)]
  | _, _, .fvar _ => rfl
  | cutoff, shift, .apply _ arguments => by
      simp only [liftBVars, lowerBVars?, lowerBVarsList?_liftBVarsList cutoff shift arguments, Option.map_some]
  | cutoff, shift, .lambda _ body => by
      simp only [liftBVars, lowerBVars?, lowerBVars?_liftBVars (cutoff + 1) shift body, Option.map_some]
  | cutoff, shift, .multiLambda arity _ body => by
      simp only [liftBVars, lowerBVars?, lowerBVars?_liftBVars (cutoff + arity) shift body, Option.map_some]
  | cutoff, shift, .subst body replacement => by
      simp only [liftBVars, lowerBVars?, lowerBVars?_liftBVars (cutoff + 1) shift body,
        lowerBVars?_liftBVars cutoff shift replacement, Option.bind_some, Option.map_some]
  | cutoff, shift, .collection _ elements _ => by
      simp only [liftBVars, lowerBVars?, lowerBVarsList?_liftBVarsList cutoff shift elements, Option.map_some]

theorem lowerBVarsList?_liftBVarsList : ∀ (cutoff shift : Nat) (patterns : List Pattern),
    lowerBVarsList? cutoff shift (liftBVarsList cutoff shift patterns) = some patterns
  | _, _, [] => rfl
  | cutoff, shift, pattern :: patterns => by
      simp only [liftBVarsList, lowerBVarsList?, lowerBVars?_liftBVars cutoff shift pattern, Option.bind_some,
        lowerBVarsList?_liftBVarsList cutoff shift patterns, Option.map_some]
end

mutual
/-- **A lowered pattern lifts back.** -/
theorem liftBVars_of_lowerBVars? : ∀ {cutoff shift : Nat} {pattern lowered : Pattern},
    lowerBVars? cutoff shift pattern = some lowered → liftBVars cutoff shift lowered = pattern
  | cutoff, shift, .bvar index, lowered, found => by
      simp only [lowerBVars?] at found
      by_cases below : index < cutoff
      · rw [ite_eq_left below] at found
        cases found
        simp only [liftBVars, ge_iff_le, ite_eq_right (Nat.not_le.mpr below)]
      · rw [ite_eq_right below] at found
        by_cases between : index < cutoff + shift
        · rw [ite_eq_left between] at found
          cases found
        · rw [ite_eq_right between] at found
          cases found
          simp only [liftBVars, ge_iff_le, ite_eq_left (show cutoff ≤ index - shift by omega)]
          congr 1
          omega
  | _, _, .fvar _, lowered, found => by
      simp only [lowerBVars?, Option.some.injEq] at found
      subst found
      rfl
  | cutoff, shift, .apply _ arguments, lowered, found => by
      simp only [lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨loweredArguments, listFound, rfl⟩ := found
      simp only [liftBVars, liftBVarsList_of_lowerBVarsList? listFound]
  | cutoff, shift, .lambda _ body, lowered, found => by
      simp only [lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨loweredBody, bodyFound, rfl⟩ := found
      simp only [liftBVars, liftBVars_of_lowerBVars? bodyFound]
  | cutoff, shift, .multiLambda _ _ body, lowered, found => by
      simp only [lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨loweredBody, bodyFound, rfl⟩ := found
      simp only [liftBVars, liftBVars_of_lowerBVars? bodyFound]
  | cutoff, shift, .subst body replacement, lowered, found => by
      simp only [lowerBVars?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨loweredBody, bodyFound, loweredReplacement, replacementFound, rfl⟩ := found
      simp only [liftBVars, liftBVars_of_lowerBVars? bodyFound, liftBVars_of_lowerBVars? replacementFound]
  | cutoff, shift, .collection _ elements _, lowered, found => by
      simp only [lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨loweredElements, listFound, rfl⟩ := found
      simp only [liftBVars, liftBVarsList_of_lowerBVarsList? listFound]

theorem liftBVarsList_of_lowerBVarsList? : ∀ {cutoff shift : Nat} {patterns lowered : List Pattern},
    lowerBVarsList? cutoff shift patterns = some lowered → liftBVarsList cutoff shift lowered = patterns
  | _, _, [], lowered, found => by
      simp only [lowerBVarsList?, Option.some.injEq] at found
      subst found
      rfl
  | cutoff, shift, pattern :: patterns, lowered, found => by
      simp only [lowerBVarsList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨first, firstFound, rest, restFound, rfl⟩ := found
      simp only [liftBVarsList, liftBVars_of_lowerBVars? firstFound, liftBVarsList_of_lowerBVarsList? restFound]
end

/-- **Lowering is lifting's partial inverse**: a pattern lowers to `lowered` exactly when it is `lowered` lifted. -/
theorem lowerBVars?_eq_some_iff {cutoff shift : Nat} {pattern lowered : Pattern} :
    lowerBVars? cutoff shift pattern = some lowered ↔ liftBVars cutoff shift lowered = pattern :=
  ⟨liftBVars_of_lowerBVars?, fun lifted => lifted ▸ lowerBVars?_liftBVars cutoff shift lowered⟩

mutual
/-- **Lowering commutes with lifting further out**: lifting at or above the lowered indices, then lowering, is lowering
then lifting at the cutoff moved down past them. -/
theorem lowerBVars?_liftBVars_above : ∀ (cutoff shift outer amount : Nat) (pattern : Pattern),
    lowerBVars? cutoff shift (liftBVars (cutoff + shift + outer) amount pattern) =
      (lowerBVars? cutoff shift pattern).map (liftBVars (cutoff + outer) amount)
  | cutoff, shift, outer, amount, .bvar index => by
      by_cases high : cutoff + shift + outer ≤ index
      · simp only [liftBVars, ge_iff_le, high, ↓reduceIte, lowerBVars?,
          show ¬ index + amount < cutoff by omega, show ¬ index + amount < cutoff + shift by omega,
          show ¬ index < cutoff by omega, show ¬ index < cutoff + shift by omega, Option.map_some,
          show cutoff + outer ≤ index - shift by omega]
        congr 2
        omega
      · simp only [liftBVars, ge_iff_le, high, ↓reduceIte, lowerBVars?]
        split_ifs <;> simp_all [liftBVars] <;> omega
  | _, _, _, _, .fvar _ => rfl
  | cutoff, shift, outer, amount, .apply _ arguments => by
      simp only [liftBVars, lowerBVars?, lowerBVarsList?_liftBVarsList_above cutoff shift outer amount arguments,
        Option.map_map]
      rfl
  | cutoff, shift, outer, amount, .lambda _ body => by
      have inner := lowerBVars?_liftBVars_above (cutoff + 1) shift outer amount body
      rw [show cutoff + 1 + shift + outer = cutoff + shift + outer + 1 by omega,
        show cutoff + 1 + outer = cutoff + outer + 1 by omega] at inner
      simp only [liftBVars, lowerBVars?, inner, Option.map_map]
      rfl
  | cutoff, shift, outer, amount, .multiLambda arity _ body => by
      have inner := lowerBVars?_liftBVars_above (cutoff + arity) shift outer amount body
      rw [show cutoff + arity + shift + outer = cutoff + shift + outer + arity by omega,
        show cutoff + arity + outer = cutoff + outer + arity by omega] at inner
      simp only [liftBVars, lowerBVars?, inner, Option.map_map]
      rfl
  | cutoff, shift, outer, amount, .subst body replacement => by
      have inner := lowerBVars?_liftBVars_above (cutoff + 1) shift outer amount body
      rw [show cutoff + 1 + shift + outer = cutoff + shift + outer + 1 by omega,
        show cutoff + 1 + outer = cutoff + outer + 1 by omega] at inner
      simp only [liftBVars, lowerBVars?, inner, lowerBVars?_liftBVars_above cutoff shift outer amount replacement]
      cases lowerBVars? (cutoff + 1) shift body <;> cases lowerBVars? cutoff shift replacement <;> rfl
  | cutoff, shift, outer, amount, .collection _ elements _ => by
      simp only [liftBVars, lowerBVars?, lowerBVarsList?_liftBVarsList_above cutoff shift outer amount elements,
        Option.map_map]
      rfl

theorem lowerBVarsList?_liftBVarsList_above : ∀ (cutoff shift outer amount : Nat) (patterns : List Pattern),
    lowerBVarsList? cutoff shift (liftBVarsList (cutoff + shift + outer) amount patterns) =
      (lowerBVarsList? cutoff shift patterns).map (liftBVarsList (cutoff + outer) amount)
  | _, _, _, _, [] => rfl
  | cutoff, shift, outer, amount, pattern :: patterns => by
      simp only [liftBVarsList, lowerBVarsList?, lowerBVars?_liftBVars_above cutoff shift outer amount pattern,
        lowerBVarsList?_liftBVarsList_above cutoff shift outer amount patterns]
      cases lowerBVars? cutoff shift pattern <;> cases lowerBVarsList? cutoff shift patterns <;> rfl
end

/-! `openBVar` is the standard locally nameless opening operation: it replaces
one index but does not remove an ambient de Bruijn level.  Executing an explicit
`Pattern.subst`, by contrast, eliminates its bound level and therefore needs
de Bruijn instantiation. -/

/-- Eliminate the bound-variable level at `depth` from `body`, replacing its
occurrences with `replacement`. Indices bound by inner binders are preserved;
the replacement is lifted when inserted under them; indices outside the
eliminated level are decremented. -/
def instantiateBVarAt (depth : Nat) (replacement : Pattern) : Pattern → Pattern
  | .bvar index =>
      if index < depth then
        .bvar index
      else if index = depth then
        liftBVars 0 depth replacement
      else
        .bvar (index - 1)
  | .fvar name => .fvar name
  | .apply constructor args =>
      .apply constructor (args.map (instantiateBVarAt depth replacement))
  | .lambda name body =>
      .lambda name (instantiateBVarAt (depth + 1) replacement body)
  | .multiLambda arity names body =>
      .multiLambda arity names
        (instantiateBVarAt (depth + arity) replacement body)
  | .subst body nestedReplacement =>
      .subst (instantiateBVarAt (depth + 1) replacement body)
        (instantiateBVarAt depth replacement nestedReplacement)
  | .collection collectionType elems rest =>
      .collection collectionType
        (elems.map (instantiateBVarAt depth replacement)) rest
termination_by body => sizeOf body
decreasing_by all_goals sizeOf_pattern_dec

/-- Execute the binder-eliminating substitution represented by
`Pattern.subst body replacement`. -/
def instantiateBVar (replacement body : Pattern) : Pattern :=
  instantiateBVarAt 0 replacement body

/-! ## Unused-binder elimination

Eta contraction removes a binder only when its bound variable is absent.
Unlike substitution, this operation has no replacement term: it fails at the
removed index and decrements every index outside that binder. -/

/-- Remove the bound-variable level at `cutoff`.  Failure means that the
removed variable occurs.  Inner binders advance the cutoff, while outer
indices are decremented exactly once. -/
def dropBVarAt? (cutoff : Nat) : Pattern → Option Pattern
  | .bvar index =>
      if index < cutoff then
        some (.bvar index)
      else if index = cutoff then
        none
      else
        some (.bvar (index - 1))
  | .fvar name => some (.fvar name)
  | .apply constructor args => do
      pure (.apply constructor (← args.mapM (dropBVarAt? cutoff)))
  | .lambda name body => do
      pure (.lambda name (← dropBVarAt? (cutoff + 1) body))
  | .multiLambda arity names body => do
      pure (.multiLambda arity names
        (← dropBVarAt? (cutoff + arity) body))
  | .subst body replacement => do
      pure (.subst (← dropBVarAt? (cutoff + 1) body)
        (← dropBVarAt? cutoff replacement))
  | .collection collectionType elems rest => do
      pure (.collection collectionType
        (← elems.mapM (dropBVarAt? cutoff)) rest)
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- Eliminate the innermost unused binder. -/
def dropBVar? (body : Pattern) : Option Pattern :=
  dropBVarAt? 0 body

section DropBVarFixtures

private def fData : Pattern := .apply "F" []

#guard dropBVar? (.bvar 0) = none
#guard dropBVar? (.bvar 1) = some (.bvar 0)
#guard dropBVar? (.apply "App" [.bvar 1, fData]) =
  some (.apply "App" [.bvar 0, fData])
#guard dropBVar? (.lambda none (.bvar 0)) =
  some (.lambda none (.bvar 0))
#guard dropBVar? (.lambda none (.bvar 1)) = none

end DropBVarFixtures

section InstantiateBVarFixtures

private def kData : Pattern := .apply "K" []

#guard decide (instantiateBVar kData (.bvar 0) = kData)
#guard decide (instantiateBVar kData (.bvar 1) = .bvar 0)
#guard decide
    (instantiateBVar (.bvar 0) (.lambda none (.bvar 1)) =
      .lambda none (.bvar 1))
#guard decide
    (instantiateBVar kData (.lambda none (.bvar 0)) =
      .lambda none (.bvar 0))

end InstantiateBVarFixtures

/-! ## Scope Preservation for Binder-Eliminating Substitution

The traversal depth of `instantiateBVarAt` counts binders between the current
node and the eliminated binder.  It is distinct from the ambient context depth
in which the whole explicit substitution occurs.  Keeping both parameters in
the statements below is what makes the results apply under `multiLambda` and
nested explicit substitutions.
-/

private theorem isGroundListAt_mem {depth : Nat} {patterns : List Pattern}
    {pattern : Pattern} (hall : Pattern.isGroundListAt depth patterns = true)
    (hmem : pattern ∈ patterns) : pattern.isGroundAt depth = true := by
  induction patterns with
  | nil => cases hmem
  | cons head tail ih =>
      simp only [Pattern.isGroundListAt, Bool.and_eq_true] at hall
      cases List.mem_cons.mp hmem with
      | inl heq => simpa only [heq] using hall.1
      | inr htail => exact ih hall.2 htail

private theorem isGroundListAt_map_of_forall {depth : Nat}
    {patterns : List Pattern} {f : Pattern → Pattern}
    (hall : ∀ pattern ∈ patterns, (f pattern).isGroundAt depth = true) :
    Pattern.isGroundListAt depth (patterns.map f) = true := by
  induction patterns with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, Pattern.isGroundListAt, Bool.and_eq_true]
      exact ⟨hall head (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun pattern hmem => hall pattern (List.mem_cons.mpr (Or.inr hmem)))⟩

private theorem isWellScopedListAt_mem {depth : Nat} {patterns : List Pattern}
    {pattern : Pattern} (hall : Pattern.isWellScopedListAt depth patterns = true)
    (hmem : pattern ∈ patterns) : pattern.isWellScopedAt depth = true := by
  induction patterns with
  | nil => cases hmem
  | cons head tail ih =>
      simp only [Pattern.isWellScopedListAt, Bool.and_eq_true] at hall
      cases List.mem_cons.mp hmem with
      | inl heq => simpa only [heq] using hall.1
      | inr htail => exact ih hall.2 htail

private theorem isWellScopedListAt_map_of_forall {depth : Nat}
    {patterns : List Pattern} {f : Pattern → Pattern}
    (hall : ∀ pattern ∈ patterns, (f pattern).isWellScopedAt depth = true) :
    Pattern.isWellScopedListAt depth (patterns.map f) = true := by
  induction patterns with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, Pattern.isWellScopedListAt, Bool.and_eq_true]
      exact ⟨hall head (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun pattern hmem => hall pattern (List.mem_cons.mpr (Or.inr hmem)))⟩

/-- Groundness includes local closure: removing free metavariables and open
collection tails strengthens, rather than replaces, the scope check. -/
theorem isWellScopedAt_of_isGroundAt {depth : Nat} {pattern : Pattern}
    (hground : pattern.isGroundAt depth = true) :
    pattern.isWellScopedAt depth = true := by
  induction pattern using Pattern.inductionOn generalizing depth with
  | hbvar _ =>
      simpa only [Pattern.isGroundAt, Pattern.isWellScopedAt] using hground
  | hfvar _ => simp only [Pattern.isWellScopedAt]
  | happly _ args ih =>
      simp only [Pattern.isGroundAt] at hground
      simp only [Pattern.isWellScopedAt]
      simpa only [List.map_id, id_eq] using
        (isWellScopedListAt_map_of_forall (depth := depth) (f := id)
          (fun argument hmem =>
            ih argument hmem (isGroundListAt_mem hground hmem)))
  | hlambda _ body ih =>
      simp only [Pattern.isGroundAt] at hground
      simp only [Pattern.isWellScopedAt]
      exact ih hground
  | hmultiLambda _ _ body ih =>
      simp only [Pattern.isGroundAt] at hground
      simp only [Pattern.isWellScopedAt]
      exact ih hground
  | hsubst body replacement ihBody ihReplacement =>
      simp only [Pattern.isGroundAt, Bool.and_eq_true] at hground
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true]
      exact ⟨ihBody hground.1, ihReplacement hground.2⟩
  | hcollection _ elements _ ih =>
      simp only [Pattern.isGroundAt, Bool.and_eq_true] at hground
      simp only [Pattern.isWellScopedAt]
      simpa only [List.map_id, id_eq] using
        (isWellScopedListAt_map_of_forall (depth := depth) (f := id)
          (fun element hmem =>
            ih element hmem (isGroundListAt_mem hground.1 hmem)))

/-- Closed executable data is locally closed at top level. -/
theorem isWellScoped_of_isGround {pattern : Pattern}
    (hground : pattern.isGround = true) : pattern.isWellScoped = true :=
  isWellScopedAt_of_isGroundAt hground

/-- Lifting at `cutoff` preserves groundness while extending the portion of the
context above that cutoff by `shift`. -/
theorem liftBVars_isGroundAt {ambient cutoff shift : Nat} {pattern : Pattern}
    (hground : pattern.isGroundAt (ambient + cutoff) = true) :
    (liftBVars cutoff shift pattern).isGroundAt
      (ambient + cutoff + shift) = true := by
  induction pattern using Pattern.inductionOn generalizing ambient cutoff with
  | hbvar index =>
      simp only [Pattern.isGroundAt] at hground
      have hindex : index < ambient + cutoff := of_decide_eq_true hground
      simp only [liftBVars]
      split
      · simp only [Pattern.isGroundAt]
        exact decide_eq_true (by omega)
      · simp only [Pattern.isGroundAt]
        exact decide_eq_true (by omega)
  | hfvar _ =>
      simpa only [liftBVars, liftBVarsList_eq_map, Pattern.isGroundAt] using hground
  | happly _ args ih =>
      simp only [liftBVars, liftBVarsList_eq_map, Pattern.isGroundAt] at hground ⊢
      exact isGroundListAt_map_of_forall fun argument hmem =>
        ih argument hmem (isGroundListAt_mem hground hmem)
  | hlambda _ body ih =>
      simp only [liftBVars, Pattern.isGroundAt] at hground ⊢
      have h := ih (ambient := ambient) (cutoff := cutoff + 1)
        (by simpa only [Nat.add_assoc] using hground)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | hmultiLambda arity _ body ih =>
      simp only [liftBVars, Pattern.isGroundAt] at hground ⊢
      have h := ih (ambient := ambient) (cutoff := cutoff + arity)
        (by simpa only [Nat.add_assoc] using hground)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | hsubst body replacement ihBody ihReplacement =>
      simp only [liftBVars, Pattern.isGroundAt, Bool.and_eq_true] at hground ⊢
      have hBody := ihBody (ambient := ambient) (cutoff := cutoff + 1)
        (by simpa only [Nat.add_assoc] using hground.1)
      exact ⟨by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hBody,
        ihReplacement (ambient := ambient) (cutoff := cutoff) hground.2⟩
  | hcollection _ elements rest ih =>
      simp only [liftBVars, liftBVarsList_eq_map, Pattern.isGroundAt,
        Bool.and_eq_true] at hground ⊢
      exact ⟨isGroundListAt_map_of_forall fun element hmem =>
          ih element hmem (isGroundListAt_mem hground.1 hmem), hground.2⟩

/-- Lifting preserves local closure under the corresponding context
extension, while leaving free metavariables permitted. -/
theorem liftBVars_isWellScopedAt {ambient cutoff shift : Nat} {pattern : Pattern}
    (hscoped : pattern.isWellScopedAt (ambient + cutoff) = true) :
    (liftBVars cutoff shift pattern).isWellScopedAt
      (ambient + cutoff + shift) = true := by
  induction pattern using Pattern.inductionOn generalizing ambient cutoff with
  | hbvar index =>
      simp only [Pattern.isWellScopedAt] at hscoped
      have hindex : index < ambient + cutoff := of_decide_eq_true hscoped
      simp only [liftBVars]
      split
      · simp only [Pattern.isWellScopedAt]
        exact decide_eq_true (by omega)
      · simp only [Pattern.isWellScopedAt]
        exact decide_eq_true (by omega)
  | hfvar _ => simp only [liftBVars, Pattern.isWellScopedAt]
  | happly _ args ih =>
      simp only [liftBVars, liftBVarsList_eq_map, Pattern.isWellScopedAt] at hscoped ⊢
      exact isWellScopedListAt_map_of_forall fun argument hmem =>
        ih argument hmem (isWellScopedListAt_mem hscoped hmem)
  | hlambda _ body ih =>
      simp only [liftBVars, Pattern.isWellScopedAt] at hscoped ⊢
      have h := ih (ambient := ambient) (cutoff := cutoff + 1)
        (by simpa only [Nat.add_assoc] using hscoped)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | hmultiLambda arity _ body ih =>
      simp only [liftBVars, Pattern.isWellScopedAt] at hscoped ⊢
      have h := ih (ambient := ambient) (cutoff := cutoff + arity)
        (by simpa only [Nat.add_assoc] using hscoped)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | hsubst body replacement ihBody ihReplacement =>
      simp only [liftBVars, Pattern.isWellScopedAt, Bool.and_eq_true] at hscoped ⊢
      have hBody := ihBody (ambient := ambient) (cutoff := cutoff + 1)
        (by simpa only [Nat.add_assoc] using hscoped.1)
      exact ⟨by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hBody,
        ihReplacement (ambient := ambient) (cutoff := cutoff) hscoped.2⟩
  | hcollection _ elements _ ih =>
      simp only [liftBVars, liftBVarsList_eq_map, Pattern.isWellScopedAt] at hscoped ⊢
      exact isWellScopedListAt_map_of_forall fun element hmem =>
        ih element hmem (isWellScopedListAt_mem hscoped hmem)

/-- Binder-eliminating instantiation preserves groundness.  `ambient` is the
context outside the eliminated binder and `depth` is the number of binders
traversed inside its body. -/
theorem instantiateBVarAt_isGroundAt {ambient depth : Nat}
    {replacement body : Pattern}
    (hbody : body.isGroundAt (ambient + depth + 1) = true)
    (hreplacement : replacement.isGroundAt ambient = true) :
    (instantiateBVarAt depth replacement body).isGroundAt
      (ambient + depth) = true := by
  induction body using Pattern.inductionOn generalizing depth with
  | hbvar index =>
      simp only [Pattern.isGroundAt] at hbody
      have hindex : index < ambient + depth + 1 := of_decide_eq_true hbody
      simp only [instantiateBVarAt]
      split
      · simp only [Pattern.isGroundAt]
        exact decide_eq_true (by omega)
      · split
        · simpa only [Nat.add_zero] using
            (liftBVars_isGroundAt (ambient := ambient) (cutoff := 0)
              (shift := depth) hreplacement)
        · simp only [Pattern.isGroundAt]
          exact decide_eq_true (by omega)
  | hfvar _ =>
      simpa only [instantiateBVarAt, Pattern.isGroundAt] using hbody
  | happly _ args ih =>
      simp only [instantiateBVarAt, Pattern.isGroundAt] at hbody ⊢
      exact isGroundListAt_map_of_forall fun argument hmem =>
        ih argument hmem (depth := depth) (isGroundListAt_mem hbody hmem)
  | hlambda _ innerBody ih =>
      simp only [instantiateBVarAt, Pattern.isGroundAt] at hbody ⊢
      have h := ih (depth := depth + 1)
        (by simpa only [Nat.add_assoc] using hbody)
      simpa only [Nat.add_assoc] using h
  | hmultiLambda arity _ innerBody ih =>
      simp only [instantiateBVarAt, Pattern.isGroundAt] at hbody ⊢
      have h := ih (depth := depth + arity)
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody)
      simpa only [Nat.add_assoc] using h
  | hsubst nestedBody nestedReplacement ihBody ihReplacement =>
      simp only [instantiateBVarAt, Pattern.isGroundAt, Bool.and_eq_true] at hbody ⊢
      have hNestedBody := ihBody (depth := depth + 1)
        (by simpa only [Nat.add_assoc] using hbody.1)
      exact ⟨by simpa only [Nat.add_assoc] using hNestedBody,
        ihReplacement (depth := depth) hbody.2⟩
  | hcollection _ elements rest ih =>
      simp only [instantiateBVarAt, Pattern.isGroundAt, Bool.and_eq_true] at hbody ⊢
      exact ⟨isGroundListAt_map_of_forall fun element hmem =>
          ih element hmem (depth := depth) (isGroundListAt_mem hbody.1 hmem), hbody.2⟩

/-- Binder-eliminating instantiation preserves local closure while permitting
free metavariables. -/
theorem instantiateBVarAt_isWellScopedAt {ambient depth : Nat}
    {replacement body : Pattern}
    (hbody : body.isWellScopedAt (ambient + depth + 1) = true)
    (hreplacement : replacement.isWellScopedAt ambient = true) :
    (instantiateBVarAt depth replacement body).isWellScopedAt
      (ambient + depth) = true := by
  induction body using Pattern.inductionOn generalizing depth with
  | hbvar index =>
      simp only [Pattern.isWellScopedAt] at hbody
      have hindex : index < ambient + depth + 1 := of_decide_eq_true hbody
      simp only [instantiateBVarAt]
      split
      · simp only [Pattern.isWellScopedAt]
        exact decide_eq_true (by omega)
      · split
        · simpa only [Nat.add_zero] using
            (liftBVars_isWellScopedAt (ambient := ambient) (cutoff := 0)
              (shift := depth) hreplacement)
        · simp only [Pattern.isWellScopedAt]
          exact decide_eq_true (by omega)
  | hfvar _ => simp only [instantiateBVarAt, Pattern.isWellScopedAt]
  | happly _ args ih =>
      simp only [instantiateBVarAt, Pattern.isWellScopedAt] at hbody ⊢
      exact isWellScopedListAt_map_of_forall fun argument hmem =>
        ih argument hmem (depth := depth) (isWellScopedListAt_mem hbody hmem)
  | hlambda _ innerBody ih =>
      simp only [instantiateBVarAt, Pattern.isWellScopedAt] at hbody ⊢
      have h := ih (depth := depth + 1)
        (by simpa only [Nat.add_assoc] using hbody)
      simpa only [Nat.add_assoc] using h
  | hmultiLambda arity _ innerBody ih =>
      simp only [instantiateBVarAt, Pattern.isWellScopedAt] at hbody ⊢
      have h := ih (depth := depth + arity)
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody)
      simpa only [Nat.add_assoc] using h
  | hsubst nestedBody nestedReplacement ihBody ihReplacement =>
      simp only [instantiateBVarAt, Pattern.isWellScopedAt, Bool.and_eq_true] at hbody ⊢
      have hNestedBody := ihBody (depth := depth + 1)
        (by simpa only [Nat.add_assoc] using hbody.1)
      exact ⟨by simpa only [Nat.add_assoc] using hNestedBody,
        ihReplacement (depth := depth) hbody.2⟩
  | hcollection _ elements _ ih =>
      simp only [instantiateBVarAt, Pattern.isWellScopedAt] at hbody ⊢
      exact isWellScopedListAt_map_of_forall fun element hmem =>
        ih element hmem (depth := depth) (isWellScopedListAt_mem hbody hmem)

/-- Executing a well-scoped explicit substitution yields a well-scoped term. -/
theorem instantiateBVar_isWellScoped {replacement body : Pattern}
    (hbody : body.isWellScopedAt 1 = true)
    (hreplacement : replacement.isWellScoped = true) :
    (instantiateBVar replacement body).isWellScoped = true := by
  exact instantiateBVarAt_isWellScopedAt (ambient := 0) (depth := 0)
    (replacement := replacement) (body := body) hbody hreplacement

/-- Executing a ground explicit substitution yields ground executable data. -/
theorem instantiateBVar_isGround {replacement body : Pattern}
    (hbody : body.isGroundAt 1 = true)
    (hreplacement : replacement.isGround = true) :
    (instantiateBVar replacement body).isGround = true := by
  exact instantiateBVarAt_isGroundAt (ambient := 0) (depth := 0)
    (replacement := replacement) (body := body) hbody hreplacement

private theorem list_map_eq_self_scoped {α : Type*} {f : α → α} {values : List α}
    (hall : ∀ value ∈ values, f value = value) : values.map f = values := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [hall head (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun value hmem => hall value (List.mem_cons.mpr (Or.inr hmem)))]

private theorem list_map_eq_map_scoped {α β : Type*} {f g : α → β}
    {values : List α} (hall : ∀ value ∈ values, f value = g value) :
    values.map f = values.map g := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [hall head (List.mem_cons.mpr (Or.inl rfl)),
        ih (fun value hmem => hall value (List.mem_cons.mpr (Or.inr hmem)))]

/-- Lifting above every bound index of a well-scoped pattern is inert. -/
theorem liftBVars_eq_self_of_isWellScopedAt {cutoff shift : Nat} {pattern : Pattern}
    (hscoped : pattern.isWellScopedAt cutoff = true) :
    liftBVars cutoff shift pattern = pattern := by
  induction pattern using Pattern.inductionOn generalizing cutoff with
  | hbvar index =>
      simp only [Pattern.isWellScopedAt] at hscoped
      have hindex : index < cutoff := of_decide_eq_true hscoped
      simp only [liftBVars]
      simp [Nat.not_le.mpr hindex]
  | hfvar _ => simp only [liftBVars]
  | happly _ arguments ih =>
      simp only [Pattern.isWellScopedAt] at hscoped
      simp only [liftBVars, liftBVarsList_eq_map]
      congr 1
      exact list_map_eq_self_scoped fun argument hmem =>
        ih argument hmem (isWellScopedListAt_mem hscoped hmem)
  | hlambda _ body ih =>
      simp only [Pattern.isWellScopedAt] at hscoped
      simp only [liftBVars]
      congr 1
      exact ih hscoped
  | hmultiLambda arity _ body ih =>
      simp only [Pattern.isWellScopedAt] at hscoped
      simp only [liftBVars]
      congr 1
      exact ih hscoped
  | hsubst body replacement ihBody ihReplacement =>
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at hscoped
      simp only [liftBVars]
      congr 1
      · exact ihBody hscoped.1
      · exact ihReplacement hscoped.2
  | hcollection _ elements _ ih =>
      simp only [Pattern.isWellScopedAt] at hscoped
      simp only [liftBVars, liftBVarsList_eq_map]
      congr 1
      exact list_map_eq_self_scoped fun element hmem =>
        ih element hmem (isWellScopedListAt_mem hscoped hmem)

private def unliftBVars (cutoff shift : Nat) : Pattern → Pattern
  | .bvar index =>
      if cutoff + shift ≤ index then .bvar (index - shift) else .bvar index
  | .fvar name => .fvar name
  | .apply constructor arguments =>
      .apply constructor (arguments.map (unliftBVars cutoff shift))
  | .lambda name body =>
      .lambda name (unliftBVars (cutoff + 1) shift body)
  | .multiLambda arity names body =>
      .multiLambda arity names (unliftBVars (cutoff + arity) shift body)
  | .subst body replacement =>
      .subst (unliftBVars (cutoff + 1) shift body)
        (unliftBVars cutoff shift replacement)
  | .collection collectionType elements rest =>
      .collection collectionType (elements.map (unliftBVars cutoff shift)) rest
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

private theorem unliftBVars_liftBVars (cutoff shift : Nat) :
    ∀ pattern, unliftBVars cutoff shift (liftBVars cutoff shift pattern) =
      pattern := by
  intro pattern
  induction pattern using Pattern.inductionOn generalizing cutoff with
  | hbvar index =>
      by_cases shifted : index ≥ cutoff
      · simp [liftBVars, shifted, unliftBVars]
      · have notRaised : ¬ cutoff + shift ≤ index := by omega
        simp [liftBVars, shifted, unliftBVars, notRaised]
  | hfvar name => simp [liftBVars, unliftBVars]
  | happly constructor arguments inductionHypothesis =>
      simp only [liftBVars, liftBVarsList_eq_map, unliftBVars, List.map_map]
      congr 1
      calc
        List.map (unliftBVars cutoff shift ∘ liftBVars cutoff shift)
            arguments =
            List.map id arguments := List.map_congr_left (fun argument
              membership => inductionHypothesis argument membership cutoff)
        _ = arguments := List.map_id arguments
  | hlambda name body inductionHypothesis =>
      simp only [liftBVars, unliftBVars]
      exact congrArg (Pattern.lambda name)
        (inductionHypothesis (cutoff + 1))
  | hmultiLambda arity names body inductionHypothesis =>
      simp only [liftBVars, unliftBVars]
      exact congrArg (Pattern.multiLambda arity names)
        (inductionHypothesis (cutoff + arity))
  | hsubst body replacement bodyHypothesis replacementHypothesis =>
      simp only [liftBVars, unliftBVars]
      exact congrArg₂ Pattern.subst
        (bodyHypothesis (cutoff + 1))
        (replacementHypothesis cutoff)
  | hcollection collectionType elements rest inductionHypothesis =>
      simp only [liftBVars, liftBVarsList_eq_map, unliftBVars, List.map_map]
      congr 1
      calc
        List.map (unliftBVars cutoff shift ∘ liftBVars cutoff shift)
            elements =
            List.map id elements := List.map_congr_left (fun element
              membership => inductionHypothesis element membership cutoff)
        _ = elements := List.map_id elements

/-- Lifting de Bruijn indices is injective at every cutoff and shift. -/
theorem liftBVars_injective (cutoff shift : Nat) :
    Function.Injective (liftBVars cutoff shift) := by
  intro left right equality
  have lowered := congrArg (unliftBVars cutoff shift) equality
  simpa only [unliftBVars_liftBVars] using lowered

/-- Eliminating a binder above every index of a scoped pattern leaves that
pattern unchanged, independently of the replacement. -/
theorem instantiateBVarAt_eq_self_of_isWellScopedAt {depth : Nat}
    {replacement body : Pattern}
    (hbody : body.isWellScopedAt depth = true) :
    instantiateBVarAt depth replacement body = body := by
  induction body using Pattern.inductionOn generalizing depth with
  | hbvar index =>
      simp only [Pattern.isWellScopedAt] at hbody
      have below : index < depth := of_decide_eq_true hbody
      simp [instantiateBVarAt, below]
  | hfvar _ => simp only [instantiateBVarAt]
  | happly _ arguments ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt]
      congr 1
      exact list_map_eq_self_scoped fun argument hmem =>
        ih argument hmem (isWellScopedListAt_mem hbody hmem)
  | hlambda _ body ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt]
      congr 1
      exact ih hbody
  | hmultiLambda _ _ body ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt]
      congr 1
      exact ih hbody
  | hsubst nestedBody nestedReplacement ihBody ihReplacement =>
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at hbody
      simp only [instantiateBVarAt]
      congr 1
      · exact ihBody hbody.1
      · exact ihReplacement hbody.2
  | hcollection _ elements _ ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt]
      congr 1
      exact list_map_eq_self_scoped fun element hmem =>
        ih element hmem (isWellScopedListAt_mem hbody hmem)

/-- On a body scoped beneath exactly the eliminated binder and a closed
replacement, binder-eliminating instantiation agrees with ordinary opening. -/
theorem instantiateBVarAt_eq_openBVar_of_isWellScoped {depth : Nat}
    {replacement body : Pattern}
    (hbody : body.isWellScopedAt (depth + 1) = true)
    (hreplacement : replacement.isWellScoped = true) :
    instantiateBVarAt depth replacement body = openBVar depth replacement body := by
  induction body using Pattern.inductionOn generalizing depth with
  | hbvar index =>
      simp only [Pattern.isWellScopedAt] at hbody
      have hindex : index < depth + 1 := of_decide_eq_true hbody
      by_cases hlt : index < depth
      · simp [instantiateBVarAt, openBVar, hlt, Nat.ne_of_lt hlt]
      · have heq : index = depth := by omega
        subst index
        simp [instantiateBVarAt, openBVar,
          liftBVars_eq_self_of_isWellScopedAt hreplacement]
  | hfvar _ => simp only [instantiateBVarAt, openBVar]
  | happly _ arguments ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt, openBVar]
      congr 1
      exact list_map_eq_map_scoped fun argument hmem =>
        ih argument hmem (isWellScopedListAt_mem hbody hmem)
  | hlambda _ body ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt, openBVar]
      congr 1
      exact ih (by simpa only [Nat.add_assoc] using hbody)
  | hmultiLambda arity _ body ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt, openBVar]
      congr 1
      exact ih (by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbody)
  | hsubst nestedBody nestedReplacement ihBody ihReplacement =>
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at hbody
      simp only [instantiateBVarAt, openBVar]
      congr 1
      · exact ihBody (by simpa only [Nat.add_assoc] using hbody.1)
      · exact ihReplacement hbody.2
  | hcollection _ elements _ ih =>
      simp only [Pattern.isWellScopedAt] at hbody
      simp only [instantiateBVarAt, openBVar]
      congr 1
      exact list_map_eq_map_scoped fun element hmem =>
        ih element hmem (isWellScopedListAt_mem hbody hmem)

/-- Closed specialization of binder-eliminating instantiation versus opening. -/
theorem instantiateBVar_eq_openBVar_of_isWellScoped {replacement body : Pattern}
    (hbody : body.isWellScopedAt 1 = true)
    (hreplacement : replacement.isWellScoped = true) :
    instantiateBVar replacement body = openBVar 0 replacement body := by
  exact instantiateBVarAt_eq_openBVar_of_isWellScoped hbody hreplacement

/-! ## Environment-Based Substitution

Substitution environment for replacing free variables (metavariables)
with terms. In locally nameless, NO capture-avoidance filtering is needed:
binders use de Bruijn indices, so there are no name conflicts.
-/

/-- An environment maps free variable names to patterns -/
abbrev SubstEnv := List (String × Pattern)

namespace SubstEnv

def empty : SubstEnv := []

def extend (env : SubstEnv) (name : String) (term : Pattern) : SubstEnv :=
  (name, term) :: env

def find (env : SubstEnv) (name : String) : Option Pattern :=
  match env.find? (fun p => p.1 == name) with
  | some (_, term) => some term
  | none => none

end SubstEnv

/-- Apply substitution environment to a pattern.
    In locally nameless, lambda/multiLambda cases do NOT filter the environment
    — de Bruijn indices eliminate capture. -/
def applySubst (env : SubstEnv) : Pattern → Pattern
  | .bvar n => .bvar n  -- BVars are not in the environment
  | .fvar name =>
    match env.find name with
    | some replacement => replacement
    | none => .fvar name
  | .apply constructor args =>
    .apply constructor (args.map (applySubst env))
  | .lambda nm body =>
    -- NO filtering! De Bruijn indices prevent capture.
    .lambda nm (applySubst env body)
  | .multiLambda n nms body =>
    .multiLambda n nms (applySubst env body)
  | .subst body replacement =>
    -- Explicit substitution eliminates one de Bruijn level.
    let body' := applySubst env body
    let repl' := applySubst env replacement
    instantiateBVar repl' body'
  | .collection ct elements rest =>
    .collection ct (elements.map (applySubst env)) rest
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

section BinderEliminationScopeFixtures

private def scopeFixtureK : Pattern := .apply "K" []

private def multiLambdaSubstBody : Pattern :=
  .multiLambda 2 [] (.apply "Triple" [.bvar 2, .bvar 1, .bvar 0])

private def multiLambdaSubstResult : Pattern :=
  .multiLambda 2 [] (.apply "Triple" [scopeFixtureK, .bvar 1, .bvar 0])

private def multiLambdaExplicitSubst : Pattern :=
  .subst multiLambdaSubstBody scopeFixtureK

#guard multiLambdaExplicitSubst.isGround
#guard multiLambdaSubstResult.isGround
#guard decide
  (applySubst SubstEnv.empty multiLambdaExplicitSubst = multiLambdaSubstResult)

-- An open replacement is lifted under both binders, but is still dangling
-- after the explicit substitution eliminates its own binder.
private def openMultiLambdaExplicitSubst : Pattern :=
  .subst multiLambdaSubstBody (.bvar 0)

#guard !openMultiLambdaExplicitSubst.isWellScoped
#guard !(applySubst SubstEnv.empty openMultiLambdaExplicitSubst).isWellScoped
#guard !(applySubst SubstEnv.empty openMultiLambdaExplicitSubst).isGround

private def nestedExplicitSubst : Pattern :=
  .subst
    (.subst (.apply "Pair" [.bvar 1, .bvar 0]) (.bvar 0))
    scopeFixtureK

private def nestedExplicitSubstResult : Pattern :=
  .apply "Pair" [scopeFixtureK, scopeFixtureK]

#guard nestedExplicitSubst.isGround
#guard decide
  (applySubst SubstEnv.empty nestedExplicitSubst = nestedExplicitSubstResult)
#guard (applySubst SubstEnv.empty nestedExplicitSubst).isGround

-- Each nested substitution removes exactly one level.  Starting two levels
-- out of scope therefore remains one level out of scope after both removals.
private def danglingNestedExplicitSubst : Pattern :=
  .subst (.subst (.bvar 2) (.bvar 0)) scopeFixtureK

#guard !danglingNestedExplicitSubst.isWellScoped
#guard decide
  (applySubst SubstEnv.empty danglingNestedExplicitSubst = .bvar 0)
#guard !(applySubst SubstEnv.empty danglingNestedExplicitSubst).isWellScoped
#guard !(applySubst SubstEnv.empty danglingNestedExplicitSubst).isGround

end BinderEliminationScopeFixtures

/-! ## Freshness Checking -/

/-- Get free variables of a pattern.
    Trivial in locally nameless: just collect FVar names.
    No filtering needed — binders are implicit via de Bruijn indices. -/
def freeVars : Pattern → List String
  | .bvar _ => []
  | .fvar name => [name]
  | .apply _ args => args.flatMap freeVars
  | .lambda _ body => freeVars body
  | .multiLambda _ _ body => freeVars body
  | .subst body replacement => freeVars body ++ freeVars replacement
  | .collection _ elements _ => elements.flatMap freeVars
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

/-- Check if a variable is fresh in a pattern -/
def isFresh (x : String) (p : Pattern) : Bool :=
  !((freeVars p).contains x)

/-- Check a freshness condition -/
def checkFreshness (fc : FreshnessCondition) : Bool :=
  isFresh fc.varName fc.term

/-- Get ALL variables (both free and bound variable names).
    In locally nameless, BVars are indices not names, so allVars = freeVars.
    Kept for API compatibility during migration. -/
def allVars : Pattern → List String := freeVars

/-- A variable is globally fresh if it does not appear anywhere in the pattern.
    In locally nameless, this is the same as `isFresh` since BVars have no names. -/
def isGloballyFresh (x : String) (p : Pattern) : Bool := isFresh x p

/-! ## COMM Rule Substitution -/

/-- Apply the ρ-calculus COMM rule substitution.
    In locally nameless: substitute `NQuote(q)` for BVar 0 in the body. -/
def commSubst (pBody q : Pattern) : Pattern :=
  openBVar 0 (.apply "NQuote" [q]) pBody

/-! ## Pattern Normal Forms -/

mutual
  /-- A pattern has no explicit substitution nodes -/
  def noExplicitSubst : Pattern → Bool
    | .bvar _ => true
    | .fvar _ => true
    | .apply _ args => allNoExplicitSubst args
    | .lambda _ body => noExplicitSubst body
    | .multiLambda _ _ body => noExplicitSubst body
    | .subst _ _ => false
    | .collection _ elems _ => allNoExplicitSubst elems

  def allNoExplicitSubst : List Pattern → Bool
    | [] => true
    | p :: ps => noExplicitSubst p && allNoExplicitSubst ps
end

/-- If allNoExplicitSubst holds for a list and p ∈ list, then noExplicitSubst p -/
theorem allNoExplicitSubst_mem {ps : List Pattern} {p : Pattern}
    (hall : allNoExplicitSubst ps) (hp : p ∈ ps) : noExplicitSubst p := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [allNoExplicitSubst, Bool.and_eq_true] at hall
    cases List.mem_cons.mp hp with
    | inl heq => rw [heq]; exact hall.1
    | inr hmem => exact ih hall.2 hmem

/-! ## Local Closure -/

mutual
  /-- All BVars in `p` have index < `k`. -/
  def lc_at : Nat → Pattern → Bool
    | k, .bvar n => n < k
    | _, .fvar _ => true
    | k, .apply _ args => lc_at_list k args
    | k, .lambda _ body => lc_at (k + 1) body
    | k, .multiLambda n _ body => lc_at (k + n) body
    | k, .subst body repl => lc_at (k + 1) body && lc_at k repl
    | k, .collection _ elems _ => lc_at_list k elems

  def lc_at_list : Nat → List Pattern → Bool
    | _, [] => true
    | k, p :: ps => lc_at k p && lc_at_list k ps
end

/-- A pattern is locally closed (no dangling BVars). -/
def lc (p : Pattern) : Bool := lc_at 0 p

/-! ## Theorems -/

/-- The legacy local-closure checker and the canonical scope checker coincide. -/
theorem isWellScopedAt_eq_lc_at (k : Nat) (pattern : Pattern) :
    pattern.isWellScopedAt k = lc_at k pattern := by
  induction pattern using Pattern.inductionOn generalizing k with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly _ arguments ih =>
      simp only [Pattern.isWellScopedAt, lc_at]
      induction arguments with
      | nil => rfl
      | cons head tail ihTail =>
          simp only [Pattern.isWellScopedListAt, lc_at_list]
          rw [ih head (List.mem_cons.mpr (Or.inl rfl)) k]
          rw [ihTail (fun argument hmem =>
            ih argument (List.mem_cons.mpr (Or.inr hmem)))]
  | hlambda _ body ih =>
      simp only [Pattern.isWellScopedAt, lc_at]
      exact ih (k + 1)
  | hmultiLambda arity _ body ih =>
      simp only [Pattern.isWellScopedAt, lc_at]
      exact ih (k + arity)
  | hsubst body replacement ihBody ihReplacement =>
      simp only [Pattern.isWellScopedAt, lc_at]
      rw [ihBody (k + 1), ihReplacement k]
  | hcollection _ elements _ ih =>
      simp only [Pattern.isWellScopedAt, lc_at]
      induction elements with
      | nil => rfl
      | cons head tail ihTail =>
          simp only [Pattern.isWellScopedListAt, lc_at_list]
          rw [ih head (List.mem_cons.mpr (Or.inl rfl)) k]
          rw [ihTail (fun element hmem =>
            ih element (List.mem_cons.mpr (Or.inr hmem)))]

/-- Helper: if `f a = a` for all `a ∈ l`, then `l.map f = l`. -/
private theorem list_map_eq_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ a ∈ l, f a = a) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons]
    congr 1
    · exact h a (List.mem_cons.mpr (Or.inl rfl))
    · exact ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))

/-- lc_at_list membership: if all elements are lc_at k, then each is. -/
theorem lc_at_list_mem {k : Nat} {ps : List Pattern} {p : Pattern}
    (hlc : lc_at_list k ps = true) (hp : p ∈ ps) : lc_at k p = true := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [lc_at_list, Bool.and_eq_true] at hlc
    cases List.mem_cons.mp hp with
    | inl heq => rw [heq]; exact hlc.1
    | inr hmem => exact ih hlc.2 hmem

/-- Empty substitution is identity (BVars untouched, FVars not in empty env). -/
theorem subst_empty (p : Pattern) (h : noExplicitSubst p) :
    applySubst SubstEnv.empty p = p := by
  induction p using Pattern.inductionOn with
  | hbvar _ => simp only [applySubst]
  | hfvar name =>
    simp only [applySubst, SubstEnv.find, SubstEnv.empty, List.find?]
  | happly constructor args ih =>
    unfold noExplicitSubst at h
    simp only [applySubst]; congr 1
    exact list_map_eq_self (fun q hq => ih q hq (allNoExplicitSubst_mem h hq))
  | hlambda _ body ih =>
    unfold noExplicitSubst at h
    simp only [applySubst]; congr 1; exact ih h
  | hmultiLambda n _ body ih =>
    unfold noExplicitSubst at h
    simp only [applySubst]; congr 1; exact ih h
  | hsubst body repl _ _ =>
    unfold noExplicitSubst at h; exact absurd h Bool.false_ne_true
  | hcollection ct elems rest ih =>
    unfold noExplicitSubst at h
    simp only [applySubst]; congr 1
    exact list_map_eq_self (fun q hq => ih q hq (allNoExplicitSubst_mem h hq))

/-- Lifting by 0 is identity. -/
theorem liftBVars_zero (p : Pattern) (cutoff : Nat) :
    liftBVars cutoff 0 p = p := by
  induction p using Pattern.inductionOn generalizing cutoff with
  | hbvar n => simp only [liftBVars]; split <;> simp
  | hfvar _ => simp only [liftBVars]
  | happly c args ih =>
    simp only [liftBVars, liftBVarsList_eq_map]; congr 1
    exact list_map_eq_self (fun q hq => ih q hq cutoff)
  | hlambda _ body ih =>
    simp only [liftBVars]; congr 1; exact ih (cutoff + 1)
  | hmultiLambda n _ body ih =>
    simp only [liftBVars]; congr 1; exact ih (cutoff + n)
  | hsubst body repl ihb ihr =>
    simp only [liftBVars]; congr 1
    · exact ihb (cutoff + 1)
    · exact ihr cutoff
  | hcollection ct elems rest ih =>
    simp only [liftBVars, liftBVarsList_eq_map]; congr 1
    exact list_map_eq_self (fun q hq => ih q hq cutoff)

/-- Opening a locally-closed term at level k is identity. -/
theorem openBVar_lc_at (k : Nat) (u : Pattern) (p : Pattern)
    (hlc : lc_at k p = true) : openBVar k u p = p := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar n =>
    unfold openBVar; split
    · next h =>
      exfalso; have := eq_of_beq h; subst this
      unfold lc_at at hlc; simp at hlc
    · rfl
  | hfvar _ => simp only [openBVar]
  | happly c args ih =>
    simp only [lc_at] at hlc
    simp only [openBVar]; congr 1
    exact list_map_eq_self (fun q hq => ih q hq k (lc_at_list_mem hlc hq))
  | hlambda _ body ih =>
    simp only [lc_at] at hlc
    simp only [openBVar]; congr 1; exact ih (k + 1) hlc
  | hmultiLambda n _ body ih =>
    simp only [lc_at] at hlc
    simp only [openBVar]; congr 1; exact ih (k + n) hlc
  | hsubst body repl ihb ihr =>
    simp only [lc_at, Bool.and_eq_true] at hlc
    simp only [openBVar]; congr 1
    · exact ihb (k + 1) hlc.1
    · exact ihr k hlc.2
  | hcollection ct elems rest ih =>
    simp only [lc_at] at hlc
    simp only [openBVar]; congr 1
    exact list_map_eq_self (fun q hq => ih q hq k (lc_at_list_mem hlc hq))

/-- Close then open is identity when x is fresh. -/
theorem close_open_id (k : Nat) (x : String) (p : Pattern)
    (hfresh : x ∉ freeVars p) :
    closeFVar k x (openBVar k (.fvar x) p) = p := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar n =>
    simp only [openBVar]; split
    · simp only [closeFVar, beq_self_eq_true, ↓reduceIte]
      next h => congr 1; exact (beq_iff_eq.mp h).symm
    · simp only [closeFVar]
  | hfvar y =>
    simp only [freeVars, List.mem_singleton] at hfresh
    simp only [openBVar, closeFVar]
    have : ¬(y = x) := fun h => hfresh (h ▸ rfl)
    simp [beq_eq_false_iff_ne.mpr this]
  | happly c args ih =>
    simp only [freeVars] at hfresh
    simp only [openBVar, closeFVar, List.map_map]; congr 1
    exact list_map_eq_self fun q hq => ih q hq k
      (fun hxq => hfresh (List.mem_flatMap.mpr ⟨q, hq, hxq⟩))
  | hlambda _ body ih =>
    simp only [freeVars] at hfresh
    simp only [openBVar, closeFVar]; congr 1; exact ih (k + 1) hfresh
  | hmultiLambda n _ body ih =>
    simp only [freeVars] at hfresh
    simp only [openBVar, closeFVar]; congr 1; exact ih (k + n) hfresh
  | hsubst body repl ihb ihr =>
    simp only [freeVars, List.mem_append] at hfresh; push Not at hfresh
    simp only [openBVar, closeFVar]; congr 1
    · exact ihb (k + 1) hfresh.1
    · exact ihr k hfresh.2
  | hcollection ct elems rest ih =>
    simp only [freeVars] at hfresh
    simp only [openBVar, closeFVar, List.map_map]; congr 1
    exact list_map_eq_self fun q hq => ih q hq k
      (fun hxq => hfresh (List.mem_flatMap.mpr ⟨q, hq, hxq⟩))

/-- Open then close is identity when locally closed at level k. -/
theorem open_close_id (k : Nat) (x : String) (p : Pattern)
    (hlc : lc_at k p = true) :
    openBVar k (.fvar x) (closeFVar k x p) = p := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar n =>
    simp only [closeFVar, openBVar]; split
    · next h =>
      exfalso; have := eq_of_beq h; subst this
      unfold lc_at at hlc; simp at hlc
    · rfl
  | hfvar y =>
    simp only [closeFVar]; split
    · next h =>
      simp only [openBVar, beq_self_eq_true, ↓reduceIte]
      congr 1; exact (beq_iff_eq.mp h).symm
    · simp only [openBVar]
  | happly c args ih =>
    simp only [lc_at] at hlc
    simp only [closeFVar, openBVar, List.map_map]; congr 1
    exact list_map_eq_self fun q hq => ih q hq k (lc_at_list_mem hlc hq)
  | hlambda _ body ih =>
    simp only [lc_at] at hlc
    simp only [closeFVar, openBVar]; congr 1; exact ih (k + 1) hlc
  | hmultiLambda n _ body ih =>
    simp only [lc_at] at hlc
    simp only [closeFVar, openBVar]; congr 1; exact ih (k + n) hlc
  | hsubst body repl ihb ihr =>
    simp only [lc_at, Bool.and_eq_true] at hlc
    simp only [closeFVar, openBVar]; congr 1
    · exact ihb (k + 1) hlc.1
    · exact ihr k hlc.2
  | hcollection ct elems rest ih =>
    simp only [lc_at] at hlc
    simp only [closeFVar, openBVar, List.map_map]; congr 1
    exact list_map_eq_self fun q hq => ih q hq k (lc_at_list_mem hlc hq)

/-! ## Substitution Helpers -/

/-- Helper: applySubst on NQuote -/
theorem applySubst_quote (env : SubstEnv) (p : Pattern) :
    applySubst env (.apply "NQuote" [p]) = .apply "NQuote" [applySubst env p] := by
  simp only [applySubst, List.map_cons, List.map_nil]

/-- Helper: applySubst on PDrop -/
theorem applySubst_drop (env : SubstEnv) (p : Pattern) :
    applySubst env (.apply "PDrop" [p]) = .apply "PDrop" [applySubst env p] := by
  simp only [applySubst, List.map_cons, List.map_nil]

/-- Helper: applySubst on POutput -/
theorem applySubst_output (env : SubstEnv) (n q : Pattern) :
    applySubst env (.apply "POutput" [n, q]) =
      .apply "POutput" [applySubst env n, applySubst env q] := by
  simp only [applySubst, List.map_cons, List.map_nil]

/-- commSubst unfolds to openBVar with NQuote -/
theorem commSubst_def (p q : Pattern) :
    commSubst p q = openBVar 0 (.apply "NQuote" [q]) p := by
  rfl

/-! ## Monotonicity of Local Closure -/

/-- Build lc_at_list from pointwise lc_at. -/
theorem lc_at_list_of_forall {k : Nat} {ps : List Pattern}
    (h : ∀ p ∈ ps, lc_at k p = true) : lc_at_list k ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [lc_at_list, Bool.and_eq_true]
    exact ⟨h p (List.mem_cons.mpr (Or.inl rfl)),
           ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))⟩

/-- Local closure is monotone in the level. -/
theorem lc_at_mono {k k' : Nat} {p : Pattern}
    (hlc : lc_at k p = true) (hle : k ≤ k') :
    lc_at k' p = true := by
  induction p using Pattern.inductionOn generalizing k k' with
  | hbvar n =>
    unfold lc_at at hlc ⊢
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hlc) hle)
  | hfvar _ => rfl
  | happly _ args ih =>
    simp only [lc_at] at hlc ⊢
    have hmono : ∀ q ∈ args, lc_at k' q = true := fun q hq =>
      ih q hq (lc_at_list_mem hlc hq) hle
    exact lc_at_list_of_forall hmono
  | hlambda _ body ih =>
    unfold lc_at at hlc ⊢; exact ih hlc (Nat.add_le_add_right hle 1)
  | hmultiLambda n _ body ih =>
    unfold lc_at at hlc ⊢; exact ih hlc (Nat.add_le_add_right hle n)
  | hsubst body repl ihb ihr =>
    simp only [lc_at, Bool.and_eq_true] at hlc ⊢
    exact ⟨ihb hlc.1 (Nat.add_le_add_right hle 1), ihr hlc.2 hle⟩
  | hcollection _ elems _ ih =>
    simp only [lc_at] at hlc ⊢
    have hmono : ∀ q ∈ elems, lc_at k' q = true := fun q hq =>
      ih q hq (lc_at_list_mem hlc hq) hle
    exact lc_at_list_of_forall hmono

/-! ## Substitution and Freshness

These lemmas establish that substitution for a fresh variable is identity,
and that substitution commutes with opening under appropriate conditions.
These are standard locally nameless metatheory results needed for type soundness.
-/

/-- Helper: pointwise equal functions produce equal maps. -/
private theorem list_map_eq_map {α β : Type*} {f g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons]
    congr 1
    · exact h a (List.mem_cons.mpr (Or.inl rfl))
    · exact ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))

/-- Helper: not-contains from flatMap -/
private theorem contains_false_of_flatMap_contains_false {x : String} {ps : List Pattern}
    (hfresh : (ps.flatMap freeVars).contains x = false)
    {p : Pattern} (hp : p ∈ ps) :
    (freeVars p).contains x = false := by
  by_contra habs
  have habs' : (freeVars p).contains x = true := by
    cases h : (freeVars p).contains x <;> simp_all
  have hmem : x ∈ freeVars p := by
    simp only [List.contains_iff_exists_mem_beq] at habs'
    obtain ⟨z, hz, hzx⟩ := habs'
    rwa [show z = x from (beq_iff_eq.mp hzx).symm] at hz
  have hmem' : x ∈ ps.flatMap freeVars := List.mem_flatMap.mpr ⟨p, hp, hmem⟩
  have hc : (ps.flatMap freeVars).contains x = true := by
    simp only [List.contains_iff_exists_mem_beq]; exact ⟨x, hmem', beq_self_eq_true x⟩
  exact Bool.false_ne_true (hfresh ▸ hc)

/-- Freshness decomposes: if x is fresh in an apply, it's fresh in each argument. -/
theorem isFresh_mem_of_flatMap {x : String} {c : String} {ps : List Pattern}
    (hfresh : isFresh x (.apply c ps) = true) {p : Pattern} (hp : p ∈ ps) :
    isFresh x p = true := by
  simp only [isFresh, freeVars, Bool.not_eq_true'] at hfresh ⊢
  exact contains_false_of_flatMap_contains_false hfresh hp

/-- Freshness decomposes for collections. -/
theorem isFresh_collection_mem {x : String} {ct : CollType} {ps : List Pattern} {rest : Option String}
    (hfresh : isFresh x (.collection ct ps rest) = true) {p : Pattern} (hp : p ∈ ps) :
    isFresh x p = true := by
  simp only [isFresh, freeVars, Bool.not_eq_true'] at hfresh ⊢
  exact contains_false_of_flatMap_contains_false hfresh hp

/-- Substituting for a fresh variable is identity on subst-free patterns.

    Requires `noExplicitSubst` because `applySubst` executes `.subst` nodes via
    binder-eliminating `instantiateBVar`, changing the term structure even when
    the environment has no effect. -/
theorem applySubst_fresh_single {x : String} {q : Pattern} {p : Pattern}
    (hfresh : isFresh x p = true) (hnes : noExplicitSubst p = true) :
    applySubst (SubstEnv.extend SubstEnv.empty x q) p = p := by
  induction p using Pattern.inductionOn with
  | hbvar _ => simp [applySubst]
  | hfvar name =>
    simp only [applySubst, SubstEnv.extend, SubstEnv.empty, SubstEnv.find, List.find?]
    simp only [isFresh, freeVars, List.contains_cons, List.contains_nil, Bool.or_false,
               Bool.not_eq_true'] at hfresh
    have hne : x ≠ name := fun h => by simp [h] at hfresh
    simp [beq_eq_false_iff_ne.mpr hne]
  | happly c args ih =>
    simp only [applySubst]; congr 1
    exact list_map_eq_self fun a ha =>
      ih a ha (isFresh_mem_of_flatMap hfresh ha) (allNoExplicitSubst_mem (by exact hnes) ha)
  | hlambda _ body ih =>
    simp only [applySubst]; congr 1
    simp only [isFresh, freeVars] at hfresh
    exact ih hfresh (by exact hnes)
  | hmultiLambda _ _ body ih =>
    simp only [applySubst]; congr 1
    simp only [isFresh, freeVars] at hfresh
    exact ih hfresh (by exact hnes)
  | hsubst body repl _ _ =>
    have : noExplicitSubst (.subst body repl) = false := rfl
    rw [this] at hnes; exact absurd hnes Bool.false_ne_true
  | hcollection ct elems rest ih =>
    simp only [applySubst]; congr 1
    exact list_map_eq_self fun a ha =>
      ih a ha (isFresh_collection_mem hfresh ha) (allNoExplicitSubst_mem (by exact hnes) ha)

/-- Helper: applySubst on PInput -/
theorem applySubst_input (env : SubstEnv) (n : Pattern) (body : Pattern) :
    applySubst env (.apply "PInput" [n, .lambda none body]) =
      .apply "PInput" [applySubst env n, .lambda none (applySubst env body)] := by
  simp only [applySubst, List.map_cons, List.map_nil]

/-- Helper: applySubst on lambda -/
theorem applySubst_lambda {nm : Option String} (env : SubstEnv) (body : Pattern) :
    applySubst env (.lambda nm body) = .lambda nm (applySubst env body) := by
  simp only [applySubst]

/-- Helper: applySubst on collection -/
theorem applySubst_collection (env : SubstEnv) (ct : CollType) (ps : List Pattern) (rest : Option String) :
    applySubst env (.collection ct ps rest) =
      .collection ct (ps.map (applySubst env)) rest := by
  simp only [applySubst]

/-- SubstEnv.find for a singleton env: finds x, misses everything else -/
theorem SubstEnv.find_extend_empty_eq {x : String} {q : Pattern} :
    (SubstEnv.extend SubstEnv.empty x q).find x = some q := by
  simp only [SubstEnv.extend, SubstEnv.empty, SubstEnv.find, List.find?, beq_self_eq_true]

theorem SubstEnv.find_extend_empty_ne {x y : String} {q : Pattern} (hne : x ≠ y) :
    (SubstEnv.extend SubstEnv.empty x q).find y = none := by
  simp only [SubstEnv.extend, SubstEnv.empty, SubstEnv.find, List.find?]
  have : (x == y) = false := beq_eq_false_iff_ne.mpr hne
  simp only [this]

/-- `subst_intro`: substitution after opening with a fresh variable equals direct opening.

    This is the key lemma connecting the typing rule (which opens with a fresh FVar)
    to the COMM rule (which opens with a concrete term).

    If `z` is fresh in `p`, then:
    `applySubst [(z, u)] (openBVar 0 (.fvar z) p) = openBVar 0 u p`

    Note: requires `noExplicitSubst p` since `applySubst` changes `.subst` structure. -/
theorem subst_intro {z : String} {u : Pattern} {p : Pattern}
    (hfresh : isFresh z p = true) (hnes : noExplicitSubst p = true) :
    applySubst (SubstEnv.extend SubstEnv.empty z u) (openBVar 0 (.fvar z) p) =
      openBVar 0 u p := by
  suffices h : ∀ k, applySubst (SubstEnv.extend SubstEnv.empty z u) (openBVar k (.fvar z) p) =
      openBVar k u p from h 0
  intro k
  induction p using Pattern.inductionOn generalizing k with
  | hbvar n =>
    simp only [openBVar]
    split
    · simp only [applySubst, SubstEnv.find_extend_empty_eq]
    · simp only [applySubst]
  | hfvar name =>
    simp only [openBVar, applySubst]
    simp only [isFresh, freeVars, List.contains_cons, List.contains_nil, Bool.or_false,
               Bool.not_eq_true'] at hfresh
    have hne : z ≠ name := fun h => by simp [h] at hfresh
    simp [SubstEnv.find_extend_empty_ne hne]
  | happly c args ih =>
    simp only [openBVar, applySubst, List.map_map]; congr 1
    exact list_map_eq_map fun a ha =>
      ih a ha (isFresh_mem_of_flatMap hfresh ha)
        (allNoExplicitSubst_mem (by exact hnes) ha) k
  | hlambda _ body ih =>
    simp only [openBVar, applySubst]; congr 1
    simp only [isFresh, freeVars] at hfresh
    exact ih hfresh (by exact hnes) (k + 1)
  | hmultiLambda n _ body ih =>
    simp only [openBVar, applySubst]; congr 1
    simp only [isFresh, freeVars] at hfresh
    exact ih hfresh (by exact hnes) (k + n)
  | hsubst body repl _ _ =>
    have : noExplicitSubst (.subst body repl) = false := rfl
    rw [this] at hnes; exact absurd hnes Bool.false_ne_true
  | hcollection ct elems rest ih =>
    simp only [openBVar, applySubst, List.map_map]; congr 1
    exact list_map_eq_map fun a ha =>
      ih a ha (isFresh_collection_mem hfresh ha)
        (allNoExplicitSubst_mem (by exact hnes) ha) k

/-! ## Freshness for FVar -/

/-- Freshness for FVar: if x is fresh in `.fvar y` then x ≠ y. -/
theorem isFresh_fvar_neq {x y : String} (h : isFresh x (.fvar y) = true) : x ≠ y := by
  unfold isFresh freeVars at h
  simp only [List.contains_cons, List.contains_nil, Bool.or_false,
             Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  exact fun heq => h heq

/-- Freshness for lambda: x fresh in `.lambda body` iff x fresh in body. -/
theorem isFresh_lambda_iff {_nm : Option String} {x : String} {body : Pattern} :
    isFresh x (.lambda _nm body) = isFresh x body := by
  simp only [isFresh, freeVars]

/-! ## Opening Preserves noExplicitSubst -/

/-- All elements of a mapped list preserve noExplicitSubst. -/
private theorem allNoExplicitSubst_map_openBVar {k : Nat} {u : Pattern} {ps : List Pattern}
    (hall : allNoExplicitSubst ps = true) (_hnes_u : noExplicitSubst u = true)
    (ih : ∀ q ∈ ps, ∀ k, noExplicitSubst q = true → noExplicitSubst (openBVar k u q) = true) :
    allNoExplicitSubst (ps.map (openBVar k u)) = true := by
  induction ps with
  | nil => rfl
  | cons a as ih_list =>
    simp only [allNoExplicitSubst, Bool.and_eq_true] at hall ⊢
    simp only [List.map_cons, allNoExplicitSubst, Bool.and_eq_true]
    exact ⟨ih a (List.mem_cons.mpr (Or.inl rfl)) k hall.1,
           ih_list hall.2 (fun q hq => ih q (List.mem_cons.mpr (Or.inr hq)))⟩

/-- Opening a subst-free pattern preserves noExplicitSubst. -/
theorem noExplicitSubst_openBVar {k : Nat} {u : Pattern} {p : Pattern}
    (hnes_p : noExplicitSubst p = true) (hnes_u : noExplicitSubst u = true) :
    noExplicitSubst (openBVar k u p) = true := by
  suffices h : ∀ (p : Pattern) (k : Nat), noExplicitSubst p = true →
      noExplicitSubst (openBVar k u p) = true from h p k hnes_p
  intro p
  induction p using Pattern.inductionOn with
  | hbvar n =>
    intro k _
    unfold openBVar; split
    · exact hnes_u
    · rfl
  | hfvar _ =>
    intro _ _; unfold openBVar; rfl
  | happly c args ih =>
    intro k hnes'
    simp only [openBVar]
    change allNoExplicitSubst (args.map (openBVar k u)) = true
    exact allNoExplicitSubst_map_openBVar hnes' hnes_u ih
  | hlambda _ body ih =>
    intro k hnes'
    simp only [openBVar, noExplicitSubst]
    exact ih (k + 1) hnes'
  | hmultiLambda n _ body ih =>
    intro k hnes'
    simp only [openBVar, noExplicitSubst]
    exact ih (k + n) hnes'
  | hsubst body repl _ _ =>
    intro _ hnes'; exact absurd hnes' Bool.false_ne_true
  | hcollection ct elems rest ih =>
    intro k hnes'
    simp only [openBVar]
    change allNoExplicitSubst (elems.map (openBVar k u)) = true
    exact allNoExplicitSubst_map_openBVar hnes' hnes_u ih

/-! ## Commutation of Substitution and Opening -/

/-- Commutation: free-variable substitution commutes with binder opening
    when the opening variable differs from the substituted variable,
    and the replacement is locally closed.

    `applySubst [(x,q)] (openBVar k (.fvar z) p) = openBVar k (.fvar z) (applySubst [(x,q)] p)`

    Conditions:
    - `z ≠ x`: the opening variable is not the one being substituted
    - `lc_at k q`: the replacement is locally closed at level k (so openBVar doesn't affect it)
    - `noExplicitSubst p`: no `.subst` nodes (both sides are well-defined) -/
theorem applySubst_openBVar_comm {x : String} {q : Pattern} {z : String}
    {p : Pattern} {k : Nat}
    (hne : z ≠ x) (hlc : lc_at k q = true)
    (hnes : noExplicitSubst p = true) :
    applySubst (SubstEnv.extend SubstEnv.empty x q) (openBVar k (.fvar z) p) =
      openBVar k (.fvar z) (applySubst (SubstEnv.extend SubstEnv.empty x q) p) := by
  -- Strengthen: prove for all k and all p with noExplicitSubst, under fixed hne
  suffices h : ∀ (p : Pattern) (k : Nat), noExplicitSubst p = true → lc_at k q = true →
      applySubst (SubstEnv.extend SubstEnv.empty x q) (openBVar k (.fvar z) p) =
        openBVar k (.fvar z) (applySubst (SubstEnv.extend SubstEnv.empty x q) p) from
    h p k hnes hlc
  intro p
  induction p using Pattern.inductionOn with
  | hbvar n =>
    intro k _ hlc'
    by_cases hnk : n = k
    · -- n = k: both sides reduce to .fvar z
      subst hnk
      simp only [openBVar, beq_self_eq_true, ite_true, applySubst,
                 SubstEnv.find_extend_empty_ne (Ne.symm hne)]
    · -- n ≠ k: both sides reduce to .bvar n
      have hnk' : (n == k) = false := beq_eq_false_iff_ne.mpr hnk
      simp only [openBVar, hnk', ite_eq_right Bool.false_ne_true, applySubst]
  | hfvar name =>
    intro k _ hlc'
    simp only [openBVar, applySubst]
    by_cases hxn : x = name
    · rw [hxn] at *
      simp only [SubstEnv.find_extend_empty_eq]
      rw [openBVar_lc_at k (.fvar z) q hlc']
    · simp only [SubstEnv.find_extend_empty_ne hxn, openBVar]
  | happly c args ih =>
    intro k hnes' hlc'
    simp only [openBVar, applySubst, List.map_map]
    congr 1
    exact list_map_eq_map fun a ha =>
      ih a ha k (allNoExplicitSubst_mem hnes' ha) hlc'
  | hlambda _ body ih =>
    intro k hnes' hlc'
    simp only [openBVar, applySubst]; congr 1
    exact ih (k + 1) hnes' (lc_at_mono hlc' (Nat.le_add_right k 1))
  | hmultiLambda n _ body ih =>
    intro k hnes' hlc'
    simp only [openBVar, applySubst]; congr 1
    exact ih (k + n) hnes' (lc_at_mono hlc' (Nat.le_add_right k n))
  | hsubst body repl _ _ =>
    intro _ hnes' _
    exact absurd hnes' Bool.false_ne_true
  | hcollection ct elems rest ih =>
    intro k hnes' hlc'
    simp only [openBVar, applySubst, List.map_map]
    congr 1
    exact list_map_eq_map fun a ha =>
      ih a ha k (allNoExplicitSubst_mem hnes' ha) hlc'

/-! ## Backward Freshness for Singleton Substitution -/

/-- Helper: list membership from contains -/
private theorem list_mem_of_contains {x : String} {L : List String}
    (h : L.contains x = true) : x ∈ L := by
  simp only [List.contains_iff_exists_mem_beq] at h
  obtain ⟨z, hz, hzx⟩ := h
  rwa [show z = x from (beq_iff_eq.mp hzx).symm] at hz

/-- Helper: contains from list membership -/
private theorem contains_of_list_mem {x : String} {L : List String}
    (h : x ∈ L) : L.contains x = true := by
  simp only [List.contains_iff_exists_mem_beq]
  exact ⟨x, h, beq_self_eq_true x⟩

/-- Free variable z appears in applySubst [(x,q)] p when z ∈ freeVars p and z ≠ x,
    for subst-free patterns. -/
private theorem freeVars_forward_single {x : String} {q : Pattern} {z : String}
    {p : Pattern}
    (hnes : noExplicitSubst p = true)
    (hz_in : z ∈ freeVars p) (hne : z ≠ x) :
    z ∈ freeVars (applySubst (SubstEnv.extend SubstEnv.empty x q) p) := by
  induction p using Pattern.inductionOn with
  | hbvar _ =>
    simp only [freeVars] at hz_in
    cases hz_in
  | hfvar name =>
    simp only [freeVars, List.mem_singleton] at hz_in
    subst hz_in
    simp only [applySubst, SubstEnv.find_extend_empty_ne (Ne.symm hne), freeVars,
               List.mem_singleton]
  | happly c args ih =>
    simp only [freeVars, List.mem_flatMap] at hz_in
    obtain ⟨a, ha, hz_a⟩ := hz_in
    show z ∈ freeVars (applySubst _ (.apply c args))
    simp only [applySubst, freeVars, List.mem_flatMap]
    exact ⟨applySubst _ a, List.mem_map.mpr ⟨a, ha, rfl⟩,
           ih a ha (allNoExplicitSubst_mem hnes ha) hz_a⟩
  | hlambda _ body ih =>
    simp only [freeVars] at hz_in
    show z ∈ freeVars (applySubst _ (.lambda _ body))
    simp only [applySubst, freeVars]
    exact ih hnes hz_in
  | hmultiLambda n _ body ih =>
    simp only [freeVars] at hz_in
    show z ∈ freeVars (applySubst _ (.multiLambda n _ body))
    simp only [applySubst, freeVars]
    exact ih hnes hz_in
  | hsubst body repl _ _ => exact absurd hnes Bool.false_ne_true
  | hcollection ct elems rest ih =>
    simp only [freeVars, List.mem_flatMap] at hz_in
    obtain ⟨a, ha, hz_a⟩ := hz_in
    show z ∈ freeVars (applySubst _ (.collection ct elems rest))
    simp only [applySubst, freeVars, List.mem_flatMap]
    exact ⟨applySubst _ a, List.mem_map.mpr ⟨a, ha, rfl⟩,
           ih a ha (allNoExplicitSubst_mem hnes ha) hz_a⟩

/-- Backward freshness for singleton substitution: if z is fresh in `applySubst [(x,q)] p`,
    z ≠ x, and p has no explicit subst nodes, then z is fresh in p. -/
theorem isFresh_of_isFresh_applySubst_single {x : String} {q : Pattern} {z : String}
    {p : Pattern}
    (hnes : noExplicitSubst p = true)
    (hfresh : isFresh z (applySubst (SubstEnv.extend SubstEnv.empty x q) p) = true)
    (hne : z ≠ x) :
    isFresh z p = true := by
  simp only [isFresh, Bool.not_eq_true'] at hfresh ⊢
  rw [Bool.eq_false_iff] at hfresh ⊢
  intro hz_in
  exact hfresh (contains_of_list_mem
    (freeVars_forward_single hnes (list_mem_of_contains hz_in) hne))

/-- Forward freshness for singleton substitution: if z is fresh in p and fresh in q,
    then z is fresh in applySubst [(x,q)] p (for subst-free p). -/
theorem isFresh_applySubst_single {x : String} {q : Pattern} {z : String}
    {p : Pattern}
    (hnes : noExplicitSubst p = true)
    (hfresh_p : isFresh z p = true) (hfresh_q : isFresh z q = true) :
    isFresh z (applySubst (SubstEnv.extend SubstEnv.empty x q) p) = true := by
  induction p using Pattern.inductionOn with
  | hbvar _ => simp [applySubst, isFresh, freeVars]
  | hfvar name =>
    simp only [applySubst]
    by_cases hxn : x = name
    · simp only [SubstEnv.extend, SubstEnv.empty, SubstEnv.find, List.find?,
                 beq_iff_eq.mpr hxn]
      exact hfresh_q
    · simp only [SubstEnv.find_extend_empty_ne hxn]
      exact hfresh_p
  | happly c args ih =>
    have hfresh_apply : isFresh z (.apply c args) = true := hfresh_p
    simp only [applySubst, isFresh, freeVars, Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    intro hz_in
    have hz_mem := list_mem_of_contains hz_in
    simp only [List.mem_flatMap] at hz_mem
    obtain ⟨mapped, hmapped, hz_mapped⟩ := hz_mem
    rw [List.mem_map] at hmapped
    obtain ⟨a, ha, rfl⟩ := hmapped
    have ha_nes := allNoExplicitSubst_mem hnes ha
    have ha_fresh : isFresh z a = true := isFresh_mem_of_flatMap hfresh_apply ha
    have := ih a ha ha_nes ha_fresh
    simp only [isFresh, Bool.not_eq_true'] at this
    exact absurd (contains_of_list_mem hz_mapped) (Bool.eq_false_iff.mp this)
  | hlambda _ body ih =>
    simp only [applySubst, isFresh, freeVars] at *
    exact ih hnes hfresh_p
  | hmultiLambda _ _ body ih =>
    simp only [applySubst, isFresh, freeVars] at *
    exact ih hnes hfresh_p
  | hsubst body repl _ _ => exact absurd hnes Bool.false_ne_true
  | hcollection ct elems rest ih =>
    have hfresh_coll : isFresh z (.collection ct elems rest) = true := hfresh_p
    simp only [applySubst, isFresh, freeVars, Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    intro hz_in
    have hz_mem := list_mem_of_contains hz_in
    simp only [List.mem_flatMap] at hz_mem
    obtain ⟨mapped, hmapped, hz_mapped⟩ := hz_mem
    rw [List.mem_map] at hmapped
    obtain ⟨a, ha, rfl⟩ := hmapped
    have ha_nes := allNoExplicitSubst_mem hnes ha
    have ha_fresh : isFresh z a = true := isFresh_collection_mem hfresh_coll ha
    have := ih a ha ha_nes ha_fresh
    simp only [isFresh, Bool.not_eq_true'] at this
    exact absurd (contains_of_list_mem hz_mapped) (Bool.eq_false_iff.mp this)

/-! ## Reverse: noExplicitSubst from opened pattern -/

/-- If `openBVar k u p` is subst-free, then `p` is subst-free.

    openBVar only replaces `.bvar` nodes with `u`. It never introduces `.subst` nodes.
    So if the result has no subst nodes, the original didn't either. -/
theorem noExplicitSubst_of_openBVar {k : Nat} {u : Pattern} {p : Pattern}
    (h : noExplicitSubst (openBVar k u p) = true) : noExplicitSubst p = true := by
  induction p using Pattern.inductionOn generalizing k with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly c args ih =>
    simp only [openBVar] at h
    change allNoExplicitSubst (args.map (openBVar k u)) = true at h
    show allNoExplicitSubst args = true
    induction args with
    | nil => rfl
    | cons a as ih_list =>
      simp only [List.map_cons, allNoExplicitSubst, Bool.and_eq_true] at h ⊢
      exact ⟨ih a (List.mem_cons.mpr (Or.inl rfl)) h.1,
             ih_list (fun q hq => ih q (List.mem_cons.mpr (Or.inr hq))) h.2⟩
  | hlambda _ body ih =>
    simp only [openBVar, noExplicitSubst] at h ⊢
    exact ih h
  | hmultiLambda n _ body ih =>
    simp only [openBVar, noExplicitSubst] at h ⊢
    exact ih h
  | hsubst body repl _ _ =>
    -- openBVar k u (.subst body repl) = .subst ... ..., noExplicitSubst of .subst = false
    have : noExplicitSubst (openBVar k u (.subst body repl)) = false := by
      simp only [openBVar, noExplicitSubst]
    rw [this] at h
    exact absurd h Bool.false_ne_true
  | hcollection ct elems rest ih =>
    simp only [openBVar] at h
    change allNoExplicitSubst (elems.map (openBVar k u)) = true at h
    show allNoExplicitSubst elems = true
    induction elems with
    | nil => rfl
    | cons a as ih_list =>
      simp only [List.map_cons, allNoExplicitSubst, Bool.and_eq_true] at h ⊢
      exact ⟨ih a (List.mem_cons.mpr (Or.inl rfl)) h.1,
             ih_list (fun q hq => ih q (List.mem_cons.mpr (Or.inr hq))) h.2⟩

/-- `lc_at k` for `openBVar k u body` when `lc_at (k+1) body` and `lc_at k u`. -/
theorem lc_at_openBVar_result {k : Nat} {u body : Pattern}
    (hbody : lc_at (k + 1) body = true) (hu : lc_at k u = true) :
    lc_at k (openBVar k u body) = true := by
  induction body using Pattern.inductionOn generalizing k with
  | hbvar n =>
    simp only [openBVar]; split
    · next h => exact hu
    · next h =>
      simp only [lc_at, decide_eq_true_eq] at hbody ⊢
      simp [beq_iff_eq] at h
      omega
  | hfvar _ => simp [openBVar, lc_at]
  | happly c args ih =>
    simp only [openBVar, lc_at]
    induction args with
    | nil => simp [lc_at_list]
    | cons a as ihas =>
      simp only [List.map_cons, lc_at_list, Bool.and_eq_true]
      simp only [lc_at, lc_at_list, Bool.and_eq_true] at hbody
      exact ⟨ih a List.mem_cons_self hbody.1 hu,
             ihas (fun p hp => ih p (List.mem_cons_of_mem _ hp)) hbody.2⟩
  | hlambda _ body ih =>
    simp only [openBVar, lc_at]
    simp only [lc_at] at hbody
    exact ih hbody (lc_at_mono hu (Nat.le_add_right k 1))
  | hmultiLambda n _ body ih =>
    simp only [openBVar, lc_at]
    simp only [lc_at] at hbody
    have hbody' : lc_at ((k + n) + 1) body = true := by rwa [Nat.add_right_comm] at hbody
    exact ih hbody' (lc_at_mono hu (Nat.le_add_right k n))
  | hsubst body repl ihb ihr =>
    simp only [openBVar, lc_at, Bool.and_eq_true]
    simp only [lc_at, Bool.and_eq_true] at hbody
    exact ⟨ihb hbody.1 (lc_at_mono hu (Nat.le_add_right k 1)), ihr hbody.2 hu⟩
  | hcollection ct elems rest ih =>
    simp only [openBVar, lc_at]
    induction elems with
    | nil => simp [lc_at_list]
    | cons a as ihas =>
      simp only [List.map_cons, lc_at_list, Bool.and_eq_true]
      simp only [lc_at, lc_at_list, Bool.and_eq_true] at hbody
      exact ⟨ih a List.mem_cons_self hbody.1 hu,
             ihas (fun p hp => ih p (List.mem_cons_of_mem _ hp)) hbody.2⟩

end Mettapedia.OSLF.MeTTaIL.Substitution

/-! ## Free-name coverage of the original operations -/

namespace Mettapedia.OSLF.MeTTaIL.Substitution

open Mettapedia.OSLF.MeTTaIL.Syntax

theorem lift_free_names (pattern : Pattern) (cutoff shift : Nat) :
    (Substitution.liftBVars cutoff shift pattern).freeFvarNames = pattern.freeFvarNames := by
  induction pattern using Pattern.inductionOn generalizing cutoff with
  | hbvar index => simp only [Substitution.liftBVars]; split <;> simp only [Pattern.freeFvarNames]
  | hfvar name => rfl
  | happly constructor arguments ih =>
      simp only [Substitution.liftBVars, Substitution.liftBVarsList_eq_map, Pattern.freeFvarNames,
        Pattern.freeFvarNamesList_eq_flatMap, List.flatMap_map]
      exact List.flatMap_congr (fun pattern member => ih pattern member cutoff)
  | hlambda name body ih => simp only [Substitution.liftBVars, Pattern.freeFvarNames, ih]
  | hmultiLambda arity names body ih => simp only [Substitution.liftBVars, Pattern.freeFvarNames, ih]
  | hsubst body replacement ihBody ihReplacement =>
      simp only [Substitution.liftBVars, Pattern.freeFvarNames, ihBody, ihReplacement]
  | hcollection kind elements rest ih =>
      simp only [Substitution.liftBVars, Substitution.liftBVarsList_eq_map, Pattern.freeFvarNames,
        Pattern.freeFvarNamesList_eq_flatMap, List.flatMap_map]
      exact congrArg (· ++ rest.toList) (List.flatMap_congr (fun pattern member => ih pattern member cutoff))
theorem instantiate_bvar_at_free_within (footprint : List String)
    (depth : Nat) (replacement body : Pattern)
    (inserted : ∀ name ∈ replacement.freeFvarNames, name ∈ footprint)
    (original : ∀ name ∈ body.freeFvarNames, name ∈ footprint) :
    ∀ name ∈ (Substitution.instantiateBVarAt depth replacement body).freeFvarNames,
      name ∈ footprint := by
  induction body using Pattern.inductionOn generalizing depth with
  | hbvar index =>
      intro name occurs
      simp only [Substitution.instantiateBVarAt] at occurs
      split at occurs
      · simp only [Pattern.freeFvarNames, List.not_mem_nil] at occurs
      · split at occurs
        · rw [lift_free_names] at occurs
          exact inserted name occurs
        · simp only [Pattern.freeFvarNames, List.not_mem_nil] at occurs
  | hfvar name => simpa only [Substitution.instantiateBVarAt] using original
  | happly constructor arguments ih =>
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at original
      intro name occurs
      simp only [Substitution.instantiateBVarAt, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap,
        List.flatMap_map, List.mem_flatMap] at occurs
      rcases occurs with ⟨argument, member, occurs⟩
      exact ih argument member depth
        (fun free present => original free (List.mem_flatMap.mpr ⟨argument, member, present⟩)) name occurs
  | hlambda binder body ih =>
      simp only [Substitution.instantiateBVarAt, Pattern.freeFvarNames] at original ⊢
      exact ih _ original
  | hmultiLambda arity binders body ih =>
      simp only [Substitution.instantiateBVarAt, Pattern.freeFvarNames] at original ⊢
      exact ih _ original
  | hsubst body value ihBody ihValue =>
      simp only [Pattern.freeFvarNames] at original
      intro name occurs
      simp only [Substitution.instantiateBVarAt, Pattern.freeFvarNames, List.mem_append] at occurs
      rcases occurs with occurs | occurs
      · exact ihBody _ (fun free present => original free (List.mem_append_left _ present)) name occurs
      · exact ihValue _ (fun free present => original free (List.mem_append_right _ present)) name occurs
  | hcollection kind elements rest ih =>
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at original
      intro name occurs
      simp only [Substitution.instantiateBVarAt, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap,
        List.flatMap_map, List.mem_append, List.mem_flatMap] at occurs
      rcases occurs with ⟨element, member, occurs⟩ | occurs
      · exact ih element member depth
          (fun free present => original free (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨element, member, present⟩))) name occurs
      · exact original name (List.mem_append_right _ occurs)

theorem instantiate_bvar_free_within (footprint : List String) (replacement body : Pattern)
    (inserted : ∀ name ∈ replacement.freeFvarNames, name ∈ footprint)
    (original : ∀ name ∈ body.freeFvarNames, name ∈ footprint) :
    ∀ name ∈ (Substitution.instantiateBVar replacement body).freeFvarNames,
      name ∈ footprint :=
  instantiate_bvar_at_free_within footprint 0 replacement body inserted original

private theorem ground_list_each (depth : Nat) (patterns : List Pattern)
    (ground : Pattern.isGroundListAt depth patterns = true) :
    ∀ pattern ∈ patterns, pattern.isGroundAt depth = true := by
  induction patterns with
  | nil => intro pattern member; cases member
  | cons first rest ih =>
      simp only [Pattern.isGroundListAt, Bool.and_eq_true] at ground
      intro pattern member
      rcases List.mem_cons.mp member with rfl | member
      · exact ground.1
      · exact ih ground.2 pattern member

theorem ground_free_names (pattern : Pattern) (depth : Nat)
    (ground : pattern.isGroundAt depth = true) : pattern.freeFvarNames = [] := by
  induction pattern using Pattern.inductionOn generalizing depth with
  | hbvar index => simp only [Pattern.freeFvarNames]
  | hfvar name => cases ground
  | happly constructor arguments ih =>
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
      apply List.flatMap_eq_nil_iff.mpr
      intro argument member
      exact ih argument member depth (ground_list_each depth arguments ground argument member)
  | hlambda binder body ih => simpa only [Pattern.freeFvarNames] using ih (depth + 1) ground
  | hmultiLambda arity binders body ih => simpa only [Pattern.freeFvarNames] using ih (depth + arity) ground
  | hsubst body replacement ihBody ihReplacement =>
      simp only [Pattern.isGroundAt, Bool.and_eq_true] at ground
      simp only [Pattern.freeFvarNames, ihBody _ ground.1, ihReplacement _ ground.2, List.append_nil]
  | hcollection kind elements rest ih =>
      simp only [Pattern.isGroundAt, Bool.and_eq_true, Option.isNone_iff_eq_none] at ground
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, ground.2, Option.toList_none,
        List.append_nil]
      apply List.flatMap_eq_nil_iff.mpr
      intro element member
      exact ih element member depth (ground_list_each depth elements ground.1 element member)

#print axioms Mettapedia.OSLF.MeTTaIL.Substitution.lift_free_names
#print axioms Mettapedia.OSLF.MeTTaIL.Substitution.instantiate_bvar_at_free_within
#print axioms Mettapedia.OSLF.MeTTaIL.Substitution.instantiate_bvar_free_within
#print axioms Mettapedia.OSLF.MeTTaIL.Substitution.ground_free_names

end Mettapedia.OSLF.MeTTaIL.Substitution
