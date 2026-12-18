module

public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-!
# Shared Linear Search-Budget Monad and Lazy-Delta Strategy for Lean→MM0 Reconstruction

Provides:
- A single typed non-refundable step budget (`BudgetM E` and cache-bearing `CachedBudgetM E S`)
  shared across both the core (`BoundedReconstruct`) and projection (`ProjReconstruct`) derivation
  reconstructors.
- One unified Lean-kernel lazy-delta comparison strategy (`DeltaChoice`, `cmpUnfoldPriority`,
  `decideLazyDelta`) driven by exported `DefHints` (`abbrev`, `regular height`, `opaque`).
- Shared structural hash helpers (`hashVLevel`, `hashVLevelList`) for per-declaration
  `(context, term)` derivation memoization caches.

Unlike recursion-depth `fuel`, spent steps are preserved across speculative failures in
`tryBudgetBranch` / `tryCachedBranch`, valid cached derivations learned during a speculative
branch are also retained, and `BudgetError.sizeBudgetExhausted` is never swallowed by any
fallback branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ReconBudget

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-- Default total derivation/search step budget per declaration. -/
def defaultStepBudget : Nat := 1000000

/-- Default maximum AST node count allowed in any intermediate or instantiated expression. -/
def defaultMaxExprNodes : Nat := 32768

/-- Default step cap for a single speculative same-head argument comparison before falling back
to unfolding both delta heads (prevents discarded-argument bombs from exhausting the full budget). -/
def defaultSpeculativeArgBudget : Nat := 4096

/-- Typed search error distinguishing domain decline reasons `E` from derivation-size budget
exhaustion. -/
inductive BudgetError (E : Type) where
  | err (e : E)
  | sizeBudgetExhausted (reason : String)
  deriving Repr

def BudgetError.isBudget {E : Type} : BudgetError E → Bool
  | .sizeBudgetExhausted _ => true
  | .err _ => false

def BudgetError.toString {E : Type} (fmt : E → String) : BudgetError E → String
  | .err e => fmt e
  | .sizeBudgetExhausted r => s!"derivation size budget exhausted: {r}"

/-- Linearly-budgeted search monad: remaining step count in `StateM Nat` is preserved across
errors so speculative failures never refund spent work. -/
abbrev BudgetM (E : Type) := ExceptT (BudgetError E) (StateM Nat)

/-- Charge 1 derivation/search step from the linear budget. -/
def chargeBudgetStep {E : Type} (where_ : String) : BudgetM E Unit := do
  let b ← get
  if b == 0 then
    throw (.sizeBudgetExhausted s!"step limit reached in {where_}")
  else
    set (b - 1)

/-- Speculatively run `m`, preserving all spent budget even on failure and propagating
`BudgetError.sizeBudgetExhausted` immediately instead of swallowing it into a fallback. -/
def tryBudgetBranch {E α : Type} (m : BudgetM E α) : BudgetM E (Option α) := do
  let b ← get
  let (res, b') := m.run b
  set b'
  match res with
  | .ok v => pure (some v)
  | .error e =>
      if e.isBudget then throw e else pure none

/-- Cache-bearing linearly-budgeted search monad shared across both core and projection
reconstructors: holds `(remainingStepBudget, perDeclDerivationCache)`. -/
abbrev CachedBudgetM (E S : Type) := ExceptT (BudgetError E) (StateM (Nat × S))

/-- Charge 1 derivation/search step from the cache-bearing linear budget. -/
def chargeCachedStep {E S : Type} (where_ : String) : CachedBudgetM E S Unit := do
  let (b, cache) ← get
  if b == 0 then
    throw (.sizeBudgetExhausted s!"step limit reached in {where_}")
  else
    set (b - 1, cache)

/-- Read the per-declaration derivation cache. -/
def getReconCache {E S : Type} : CachedBudgetM E S S := do
  let (_, cache) ← get
  pure cache

/-- Update the per-declaration derivation cache while preserving the remaining budget. -/
def modifyReconCache {E S : Type} (f : S → S) : CachedBudgetM E S Unit := do
  let (b, cache) ← get
  set (b, f cache)

/-- Speculatively run `m`, preserving BOTH spent budget AND valid derivations cached during `m`
even on non-budget failure, and propagating `BudgetError.sizeBudgetExhausted` immediately. -/
def tryCachedBranch {E S α : Type} (m : CachedBudgetM E S α) : CachedBudgetM E S (Option α) := do
  let st ← get
  let (res, st') := m.run st
  set st'
  match res with
  | .ok v => pure (some v)
  | .error e =>
      if e.isBudget then throw e else pure none

/-- Speculatively run `m` under a local step cap `min cap remainingBudget`, deducting all actual
steps spent from the global linear budget and keeping all valid cached derivations learned.
If ONLY the local speculative step cap is hit (while global budget remains), returns `none` so
the caller can fall back (e.g. unfolding both delta heads); global budget or expression-size
exhaustion still propagates immediately. -/
def tryCachedBranchCapped {E S α : Type} (cap : Nat) (m : CachedBudgetM E S α) :
    CachedBudgetM E S (Option α) := do
  let (b, cache) ← get
  let localB := min b cap
  let reserve := b - localB
  let (res, (localRem, cache')) := m.run (localB, cache)
  set (reserve + localRem, cache')
  match res with
  | .ok v => pure (some v)
  | .error (.sizeBudgetExhausted r) =>
      if reserve > 0 && localRem == 0 && r.startsWith "step limit reached" then
        pure none
      else
        throw (.sizeBudgetExhausted r)
  | .error (.err _) => pure none

/-! ## Unified Lean-kernel lazy-delta strategy -/

/-- Priority rank for `DefHints` (strictly greater rank unfolds first):
`abbrev` > `regular h` (ordered by height `h`) > `opaque`. -/
def cmpUnfoldPriority : DefHints → DefHints → Ordering
  | .abbrev_, .abbrev_ => .eq
  | .abbrev_, _ => .gt
  | _, .abbrev_ => .lt
  | .regular h1, .regular h2 => compare h1 h2
  | .regular _, .opaque_ => .gt
  | .opaque_, .regular _ => .lt
  | .opaque_, .opaque_ => .eq

/-- Action chosen by the unified lazy-delta reduction step for `isDefEq`. -/
inductive DeltaChoice where
  | unfoldLeft
  | unfoldRight
  | tryArgsThenUnfoldBoth
  | unfoldBoth
  deriving Repr, BEq, DecidableEq

/-- Unified lazy-delta decision given optional delta head info `(constName, hints)` on left and
right after `whnfCore`, together with whether both sides have the same argument count and
equivalent universe levels.

Follows Lean 4's kernel `lazy_delta_reduction_step`:
1. If neither head is delta-reducible, return `none` (proceed to structural / eta rules).
2. If only one head is delta-reducible, unfold that side.
3. If both heads are the exact same constant with matching arity and equivalent universe levels,
   speculatively compare arguments first (`tryArgsThenUnfoldBoth`) and only unfold both sides if
   argument comparison fails.
4. Otherwise unfold the side with greater priority (`abbrev` > higher `regular height` > `opaque`),
   or both sides on equal height. -/
def decideLazyDelta
    (left? : Option (Lean.Name × DefHints))
    (right? : Option (Lean.Name × DefHints))
    (sameArityAndLevels : Bool) : Option DeltaChoice :=
  match left?, right? with
  | none, none => none
  | some _, none => some .unfoldLeft
  | none, some _ => some .unfoldRight
  | some (c1, h1), some (c2, h2) =>
      if c1 == c2 && sameArityAndLevels && (match h1 with | .regular _ => true | _ => false) then
        some .tryArgsThenUnfoldBoth
      else
        match cmpUnfoldPriority h1 h2 with
        | .gt => some .unfoldLeft
        | .lt => some .unfoldRight
        | .eq => some .unfoldBoth

/-! ## Shared structural hash helpers for derivation caches -/

def hashVLevel : VLevel → UInt64
  | .zero => 11
  | .succ l => mixHash 13 (hashVLevel l)
  | .max a b => mixHash 17 (mixHash (hashVLevel a) (hashVLevel b))
  | .imax a b => mixHash 19 (mixHash (hashVLevel a) (hashVLevel b))
  | .param i => mixHash 23 (hash i)

def hashVLevelList : List VLevel → UInt64
  | [] => 29
  | l :: ls => mixHash (hashVLevel l) (hashVLevelList ls)

end Mettapedia.Languages.MM0.LeanLogic.ReconBudget
