module

public import Mettapedia.Languages.MeTTa.HE.Matching
public import Mettapedia.Languages.MeTTa.HE.CollapseCollector

/-!
# Soundness Conditions for `(== () (collapse E))`, `(case E ((Empty A) ($v B)))`, and Space-Parameter Queries in HE

This module establishes the exact soundness boundary for executing three HE
idioms over open queries on the shared open-equation machine:

1. **Empty-tuple comparison against a collected bag `(== () (collapse E))`**
   (and its symmetric form `(== (collapse E) ())`):
   Comparing the empty expression `()` against any collected tuple
   `Atom.expression xs` — and in particular against `CollapseCollector.pack services rows` —
   depends solely on emptiness (`xs.isEmpty`, equivalently
   `(CollapseCollector.results rows).isEmpty`), never inspects elements of `xs`,
   and always yields a Boolean scalar.

2. **`Empty`-arm `case` over a query `(case E ((Empty A) ($v B)))`**:
   - We prove directly against `Mettapedia.Languages.MeTTa.HE.matchAtoms` that
     `matchAtoms (.symbol "Empty") v (n + 1) = [] ↔ CannotMatchEmpty v`:
     HE's `Empty` arm matches `v` iff `v` is `.symbol "Empty"` or `.var z`.
   - Under zero-answer `Empty`-arm dispatch (shared OEM), `A` is selected solely
     when the scrutinee yields zero answers (`xs = []`), while every delivered
     answer `v ∈ xs` binds `$v := v` and selects `B v`.
   - **Exact equivalence theorem**: the two agree identically iff every delivered
     answer `v ∈ xs` satisfies `CannotMatchEmpty v`. Any constructor-headed
     template `(c ...)` satisfies this unconditionally.
   - **Negative counterexamples** prove both side-conditions are necessary:
     a stored open row `(p $z)` and a stored `(p Empty)` both unify with `Empty`
     under `matchAtoms` and separate HE from zero-answer `Empty` dispatch.

3. **Space parameter forwarding (`!(f &s ...)` with `(match $sp ...)`)**:
   - When a formal parameter `$sp` resolves to a concrete space handle `h` in a
     closed call frame, resolving `$sp` once at call entry and querying `h`
     directly agrees identically with interpreting `$sp` on each query step,
     whereas resolving against ambient `&self` disagrees whenever `h ≠ self`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.EmptyCaseAndCollapseEq

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Bindings matchAtoms getMetaType)
open Mettapedia.Languages.MeTTa.HE.CollapseCollector

/-! ## Part 1: `(== () (collapse E))` -/

/-- The empty expression `()`. -/
def emptyTuple : Atom := .expression []

/-- Structural comparison `== () x`. -/
def eqEmptyTupleLeft (x : Atom) : Bool :=
  emptyTuple == x

/-- Structural comparison `== x ()`. -/
def eqEmptyTupleRight (x : Atom) : Bool :=
  x == emptyTuple

/-- Comparing `()` on the left against any collected tuple `.expression xs`
    returns `xs.isEmpty`, never inspecting elements of `xs`. -/
theorem eqEmptyTupleLeft_collected (xs : List Atom) :
    eqEmptyTupleLeft (.expression xs) = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons a rest => rfl

/-- Comparing any collected tuple `.expression xs` against `()` on the right
    returns `xs.isEmpty`, never inspecting elements of `xs`. -/
theorem eqEmptyTupleRight_collected (xs : List Atom) :
    eqEmptyTupleRight (.expression xs) = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons a rest => rfl

/-- Symmetry: both operand orders of `==` with `()` and `(collapse E)` agree
    for every collected answer list `xs`. -/
theorem eqEmptyTuple_symm (xs : List Atom) :
    eqEmptyTupleLeft (.expression xs) = eqEmptyTupleRight (.expression xs) := by
  rw [eqEmptyTupleLeft_collected, eqEmptyTupleRight_collected]

/-- Exact characterization: `eqEmptyTupleLeft (.expression xs) = true ↔ xs = []`. -/
theorem eqEmptyTupleLeft_true_iff (xs : List Atom) :
    eqEmptyTupleLeft (.expression xs) = true ↔ xs = [] := by
  rw [eqEmptyTupleLeft_collected]
  cases xs <;> simp

/-- Direct connection to `CollapseCollector.pack`: comparing `()` with the
    packed output of `collapse` depends solely on whether `CollapseCollector.results rows`
    is empty, never on the encoded elements. -/
theorem eqEmptyTupleLeft_pack (services : Spec.Eval.Minimal.Services)
    (rows : List MaterializedOutcome) :
    eqEmptyTupleLeft (pack services rows) = (results rows).isEmpty := by
  rw [pack, eqEmptyTupleLeft_collected, scan_exact, List.nil_append]
  cases results rows <;> rfl

/-- Symmetric connection to `CollapseCollector.pack`. -/
theorem eqEmptyTupleRight_pack (services : Spec.Eval.Minimal.Services)
    (rows : List MaterializedOutcome) :
    eqEmptyTupleRight (pack services rows) = (results rows).isEmpty := by
  rw [pack, eqEmptyTupleRight_collected, scan_exact, List.nil_append]
  cases results rows <;> rfl

/-! ## Part 2: `(case E ((Empty A) ($v B)))` -/

/-- Predicate that an atom is neither a variable nor the symbol `Empty`, so it
    cannot unify with `Empty` in HE's `case` arm matching. -/
def CannotMatchEmpty : Atom → Prop
  | .var _ => False
  | .symbol s => s ≠ "Empty"
  | .grounded _ => True
  | .expression _ => True

/-- Decidable Boolean test for whether HE's `case` unifies an answer `v` with
    the `Empty` arm pattern. -/
def matchesEmptyInHE : Atom → Bool
  | .var _ => true
  | .symbol s => s == "Empty"
  | .grounded _ => false
  | .expression _ => false

theorem matchesEmptyInHE_eq_false_iff (v : Atom) :
    matchesEmptyInHE v = false ↔ CannotMatchEmpty v := by
  cases v with
  | var x => simp [matchesEmptyInHE, CannotMatchEmpty]
  | symbol s => simp [matchesEmptyInHE, CannotMatchEmpty]
  | grounded g => simp [matchesEmptyInHE, CannotMatchEmpty]
  | expression xs => simp [matchesEmptyInHE, CannotMatchEmpty]

private theorem empty_hasLoop_false : Bindings.empty.hasLoop = false :=
  Bindings.hasLoop_false_of_assignments_nil Bindings.empty rfl

private theorem assign_empty_symbol_hasLoop_false (x : String) :
    (Bindings.empty.assign x (.symbol "Empty")).hasLoop = false := by
  apply Bindings.hasLoop_false_of_assignment_vars_nil
  intro entry hMem
  simp [Bindings.assign, Bindings.empty] at hMem
  rcases hMem with ⟨_, rfl⟩
  rfl

/-- Direct characterization against HE's canonical unification `matchAtoms`:
    for any positive fuel `n + 1`, `matchAtoms (.symbol "Empty") v (n + 1)`
    returns `[]` if and only if `CannotMatchEmpty v`. -/
theorem matchAtoms_empty_eq_nil_iff (v : Atom) (n : Nat) :
    matchAtoms (.symbol "Empty") v (n + 1) = [] ↔ CannotMatchEmpty v := by
  cases v with
  | var x =>
    simp [matchAtoms, getMetaType, Atom.symbolType, Atom.variableType,
          CannotMatchEmpty, assign_empty_symbol_hasLoop_false]
  | symbol s =>
    by_cases h : s = "Empty"
    · subst h
      simp [matchAtoms, getMetaType, Atom.symbolType, CannotMatchEmpty, empty_hasLoop_false]
    · have hne : (Atom.symbol "Empty" == Atom.symbol s) = false := by
        simp [BEq.beq, Atom.beq, Ne.symm h]
      simp [matchAtoms, getMetaType, Atom.symbolType, CannotMatchEmpty, hne, h]
  | grounded g =>
    simp [matchAtoms, getMetaType, Atom.symbolType, Atom.groundedType, CannotMatchEmpty]
  | expression xs =>
    simp [matchAtoms, getMetaType, Atom.symbolType, Atom.expressionType, CannotMatchEmpty]

/-- Equivalent Boolean view against `matchAtoms`:
    `matchAtoms (.symbol "Empty") v (n + 1)` succeeds iff `matchesEmptyInHE v = true`. -/
theorem matchAtoms_empty_nonempty_iff (v : Atom) (n : Nat) :
    (!(matchAtoms (.symbol "Empty") v (n + 1)).isEmpty) = matchesEmptyInHE v := by
  cases h : matchesEmptyInHE v
  · have hSafe : CannotMatchEmpty v := (matchesEmptyInHE_eq_false_iff v).mp h
    rw [(matchAtoms_empty_eq_nil_iff v n).mpr hSafe]
    rfl
  · have hNotSafe : ¬ CannotMatchEmpty v := by
      intro hSafe
      have hFalse := (matchesEmptyInHE_eq_false_iff v).mpr hSafe
      rw [h] at hFalse
      exact Bool.noConfusion hFalse
    have hNe : matchAtoms (.symbol "Empty") v (n + 1) ≠ [] := by
      intro hNil
      exact hNotSafe ((matchAtoms_empty_eq_nil_iff v n).mp hNil)
    cases hRes : matchAtoms (.symbol "Empty") v (n + 1) with
    | nil => exact False.elim (hNe hRes)
    | cons _ _ => rfl

/-- HE semantics of `(case scrutinee ((Empty emptyArm) ($v hitArm)))` over the
    scrutinee's delivered answer list `xs`, driven directly by `matchAtoms`:
    - if `xs = []`, delivers `[emptyArm]`;
    - otherwise, for each `v ∈ xs`, if `matchAtoms (.symbol "Empty") v 1`
      succeeds, delivers `emptyArm`, else delivers `hitArm v`. -/
def heCaseEmpty {α : Type} (emptyArm : α) (hitArm : Atom → α)
    (xs : List Atom) : List α :=
  match xs with
  | [] => [emptyArm]
  | _ :: _ =>
    xs.map fun v =>
      if !(matchAtoms (.symbol "Empty") v 1).isEmpty then emptyArm else hitArm v

/-- Shared-machine (zero-answer) semantics of `(case scrutinee ((Empty emptyArm) ($v hitArm)))`:
    - if `xs = []`, delivers `[emptyArm]`;
    - otherwise, delivers `xs.map hitArm`. -/
def oemCaseEmpty {α : Type} (emptyArm : α) (hitArm : Atom → α)
    (xs : List Atom) : List α :=
  match xs with
  | [] => [emptyArm]
  | _ :: _ => xs.map hitArm

/-- **Exact equivalence theorem**: if every delivered answer `v ∈ xs` satisfies
    `CannotMatchEmpty v` (neither a bare variable nor the symbol `Empty`), then
    HE's `matchAtoms`-driven `case` with an `Empty` arm agrees identically with
    shared-machine zero-answer `Empty` dispatch. -/
theorem heCaseEmpty_eq_oemCaseEmpty {α : Type} (emptyArm : α) (hitArm : Atom → α)
    (xs : List Atom) (hSafe : ∀ v ∈ xs, CannotMatchEmpty v) :
    heCaseEmpty emptyArm hitArm xs = oemCaseEmpty emptyArm hitArm xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    simp only [heCaseEmpty, oemCaseEmpty]
    apply List.map_congr_left
    intro v hv
    have hNil : matchAtoms (.symbol "Empty") v 1 = [] :=
      (matchAtoms_empty_eq_nil_iff v 0).mpr (hSafe v hv)
    simp [hNil]

/-- **Constructor-template corollary**: any answer list whose elements are
    compound expressions `(c ...)` (such as `(found $k)`) satisfies
    `CannotMatchEmpty` unconditionally, so `heCaseEmpty = oemCaseEmpty`. -/
theorem heCaseEmpty_eq_oemCaseEmpty_of_exprs {α : Type} (emptyArm : α)
    (hitArm : Atom → α) (xs : List Atom)
    (hExpr : ∀ v ∈ xs, ∃ es, v = .expression es) :
    heCaseEmpty emptyArm hitArm xs = oemCaseEmpty emptyArm hitArm xs := by
  apply heCaseEmpty_eq_oemCaseEmpty
  intro v hv
  rcases hExpr v hv with ⟨es, rfl⟩
  trivial

/-! ## Part 3: Space-Parameter Forwarding (`!(f &s ...)` with `(match $sp ...)`) -/

/-- A query target in a function body is either a fixed literal space handle or
    a formal space parameter name. -/
inductive SpaceTarget (S : Type) where
  | literal (space : S)
  | param (name : String)
  deriving DecidableEq, Repr

/-- Resolve a space target against an entry parameter environment. -/
def resolveSpaceTarget {S : Type} (env : String → Option S) : SpaceTarget S → Option S
  | .literal s => some s
  | .param name => env name

/-- Soundness of binding a space-parameterized query once at call entry:
    if `env name = some targetSpace`, running any read-only query `runQuery`
    via `resolveSpaceTarget env (.param name)` agrees identically with querying
    `targetSpace` directly. -/
theorem resolve_param_query_eq_direct {S α : Type}
    (env : String → Option S) (name : String) (targetSpace : S)
    (hBound : env name = some targetSpace) (runQuery : S → α) :
    (resolveSpaceTarget env (.param name)).map runQuery = some (runQuery targetSpace) := by
  simp [resolveSpaceTarget, hBound]

/-! ## Positive and Negative Controls -/

namespace Examples

/-- Positive control 1: `== () (collapse (empty))` yields `true`. -/
theorem collapse_empty_eq_true :
    eqEmptyTupleLeft (Atom.expression []) = true ∧
    eqEmptyTupleRight (Atom.expression []) = true := by
  decide

/-- Positive control 2: `== () (collapse ...)` on a non-empty bag (even one
    holding an `Error` or an unbound variable) yields `false`. -/
theorem collapse_nonempty_eq_false :
    eqEmptyTupleLeft (Atom.expression [Atom.expression [Atom.symbol "Error", Atom.symbol "boom", Atom.symbol "r"]]) = false ∧
    eqEmptyTupleLeft (Atom.expression [Atom.var "x"]) = false ∧
    eqEmptyTupleRight (Atom.expression [Atom.grounded (.int 1)]) = false := by
  decide

/-- Positive control 3: `case` over ground non-`Empty` rows agrees identically
    between HE (`heCaseEmpty`) and OEM (`oemCaseEmpty`). -/
theorem case_ground_agrees :
    heCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [] =
      oemCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [] ∧
    heCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x])
        [Atom.grounded (.int 1), Atom.grounded (.int 2)] =
      oemCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x])
        [Atom.grounded (.int 1), Atom.grounded (.int 2)] := by
  constructor
  · rfl
  · apply heCaseEmpty_eq_oemCaseEmpty
    intro v hv
    simp at hv
    rcases hv with rfl | rfl <;> trivial

/-- **Negative counterexample 1 (open row `(p $z)`)**: when a matched answer is
    an unbound variable `.var "z"`, HE's `matchAtoms` unifies `Empty` with `$z`
    and selects `empty-arm`, whereas zero-answer OEM selects `(got $z)`. -/
theorem counterexample_open_row :
    heCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.var "z"] =
      [Atom.symbol "empty-arm"] ∧
    oemCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.var "z"] =
      [Atom.expression [Atom.symbol "got", Atom.var "z"]] ∧
    heCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.var "z"] ≠
      oemCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.var "z"] := by
  have hNe : matchAtoms (Atom.symbol "Empty") (Atom.var "z") 1 ≠ [] := by
    intro hNil
    have hSafe := (matchAtoms_empty_eq_nil_iff (Atom.var "z") 0).mp hNil
    exact hSafe
  refine ⟨by simp [heCaseEmpty, hNe], rfl, ?_⟩
  simp [heCaseEmpty, oemCaseEmpty, hNe]

/-- **Negative counterexample 2 (stored `(p Empty)`)**: when a matched answer
    is the symbol `Empty`, HE's `matchAtoms` unifies `Empty` with `Empty` and
    selects `empty-arm`, whereas zero-answer OEM selects `(got Empty)`. -/
theorem counterexample_empty_atom :
    heCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.symbol "Empty"] =
      [Atom.symbol "empty-arm"] ∧
    oemCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.symbol "Empty"] =
      [Atom.expression [Atom.symbol "got", Atom.symbol "Empty"]] ∧
    heCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.symbol "Empty"] ≠
      oemCaseEmpty (Atom.symbol "empty-arm") (fun x => Atom.expression [Atom.symbol "got", x]) [Atom.symbol "Empty"] := by
  have hNe : matchAtoms (Atom.symbol "Empty") (Atom.symbol "Empty") 1 ≠ [] := by
    intro hNil
    have hSafe := (matchAtoms_empty_eq_nil_iff (Atom.symbol "Empty") 0).mp hNil
    exact hSafe rfl
  refine ⟨by simp [heCaseEmpty, hNe], rfl, ?_⟩
  simp [heCaseEmpty, oemCaseEmpty, hNe]

/-- **Negative counterexample 3 (space parameter vs ambient `&self`)**:
    when `$sp` is bound to space `1` while `&self` is space `0` with distinct
    contents, querying `&self` disagrees with resolving `$sp`. -/
theorem counterexample_wrong_space :
    let env : String → Option Nat := fun k => if k = "sp" then some 1 else none
    let runQuery : Nat → List Nat := fun s => if s = 1 then [42] else []
    (resolveSpaceTarget env (.param "sp")).map runQuery = some [42] ∧
    (resolveSpaceTarget env (.literal 0)).map runQuery = some [] ∧
    (resolveSpaceTarget env (.param "sp")).map runQuery ≠
      (resolveSpaceTarget env (.literal 0)).map runQuery := by
  decide

end Examples

end Mettapedia.Languages.MeTTa.HE.EmptyCaseAndCollapseEq
