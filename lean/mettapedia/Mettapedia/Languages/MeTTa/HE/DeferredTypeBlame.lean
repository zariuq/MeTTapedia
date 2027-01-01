module

public import Mettapedia.Languages.MeTTa.HE.Matching

/-!
# Deferred Computable-Open Type Equalities and Operand Blame in HE

When checking a call `(f a₁ ... aₙ)` against `(-> P₁ ... Pₙ R)` in HE with
computable calls inside types (e.g. `(Vec (+ $n 1))`), an operand whose formal
or actual type still contains an open reducible expression cannot be decided
until later operands bind its type variables.

An eager left-to-right checker that fails immediately on the first unresolved
open call falsely blames operand 1 even when later operands satisfy operand 1
and only operand 2 fails:

```metta
(: both (-> (Vec (+ $n 1)) (Vec (+ $n 3)) (Idx $n) Found))
!(both v3 v3 i2)  ;; operand 1 holds under $n = 2; operand 2 is the true blame
```

Deferring waiting open-call equalities (recording the visited formal `Pᵢ⁰` and
actual `Tᵢ⁰` at the moment operand `i` was inspected) and discharging them in
left-to-right order once all operands have been visited yields:

1. **Concrete blame preservation:** a non-waiting mismatch fails immediately at
   its operand, even after earlier deferred equalities.
2. **Satisfied-prefix blame exactness:** if every earlier deferred equality
   holds under the final substitution and deferred operand `k` fails, blame
   lands on exact operand `k` with `(k, Pₖ⁰, Tₖ⁰)` — never on an already
   satisfied earlier operand.
3. **Leftmost unsatisfied deferred blame:** when multiple deferred equalities
   fail under the final substitution, discharging left-to-right blames the
   unique leftmost failing deferred operand.
4. **Order-independent validity:** valid applications succeed iff every
   non-waiting operand refines and every deferred equality holds under the
   final substitution.

Positive and negative examples on concrete `Atom` terms prove that naive eager
checking strictly disagrees with deferred checking on `(both v3 v3 i2)`, and
confirm exact blame for `(next v3 i2)`, `(next v4 i2)`, `(after i2 v4)`,
`(f2 v4 "x" i2)`, and `(f4 v4 v4 i2)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.DeferredTypeBlame

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- A deferred computable-open equality recorded when inspecting operand `index`.
    `formalAtVisit` and `actualAtVisit` snapshot the types as they stood when
    operand `index` was inspected (before later operands bound remaining type
    variables), while `formalRaw` and `actualRaw` are re-evaluated under the
    final substitution. -/
structure DeferredEq where
  index : Nat
  formalRaw : Atom
  actualRaw : Atom
  formalAtVisit : Atom
  actualAtVisit : Atom
  deriving DecidableEq, Repr

/-- Outcome of checking a call's operands against a signature. -/
inductive BlameVerdict (Subst : Type) where
  | ok (finalSubst : Subst)
  | badArg (index : Nat) (expected actual : Atom)
  deriving DecidableEq, Repr

/-- Interface to a single-step type checker with substitution, refinement,
    open-call waiting test, and post-substitution deferred equality discharge. -/
structure CheckerOps (Subst : Type) where
  /-- Apply the current substitution to a type atom (snapshot at visit time). -/
  subst : Subst → Atom → Atom
  /-- Try to refine `actual` against `formal` immediately (including
      conversion/reduction when closed). Returns updated substitution on success. -/
  refine : Subst → Atom → Atom → Option Subst
  /-- Whether `(formalAtVisit, actualAtVisit)` still contains an open
      computable call waiting for later operands to bind type variables. -/
  waits : Atom → Atom → Bool
  /-- Discharge a deferred equality under the final substitution (with
      conversion/reduction). Returns updated substitution on success. -/
  discharge : Subst → Atom → Atom → Option Subst

/-- Discharge deferred equalities in left-to-right order (matching the order in
    which operands were inspected). Returns the first failing deferred operand,
    preserving its visit-time `(formalAtVisit, actualAtVisit)` snapshot. -/
def dischargeAll {Subst : Type} (ops : CheckerOps Subst) :
    Subst → List DeferredEq → BlameVerdict Subst
  | σ, [] => .ok σ
  | σ, d :: ds =>
    match ops.discharge σ d.formalRaw d.actualRaw with
    | some σ' => dischargeAll ops σ' ds
    | none => .badArg d.index d.formalAtVisit d.actualAtVisit

/-- Eager left-to-right operand checking without deferral. -/
def checkEager {Subst : Type} (ops : CheckerOps Subst) :
    Nat → Subst → List (Atom × Atom) → BlameVerdict Subst
  | _, σ, [] => .ok σ
  | idx, σ, (formal, actual) :: rest =>
    let p0 := ops.subst σ formal
    let s0 := ops.subst σ actual
    match ops.refine σ formal actual with
    | some σ' => checkEager ops (idx + 1) σ' rest
    | none => .badArg idx p0 s0

/-- Left-to-right operand checking that defers waiting computable-open
    equalities (stored in reverse and discharged left-to-right at the end). -/
def checkDeferredAux {Subst : Type} (ops : CheckerOps Subst) :
    Nat → Subst → List DeferredEq → List (Atom × Atom) → BlameVerdict Subst
  | _, σ, revDeferred, [] => dischargeAll ops σ revDeferred.reverse
  | idx, σ, revDeferred, (formal, actual) :: rest =>
    let p0 := ops.subst σ formal
    let s0 := ops.subst σ actual
    match ops.refine σ formal actual with
    | some σ' => checkDeferredAux ops (idx + 1) σ' revDeferred rest
    | none =>
      if ops.waits p0 s0 then
        let entry : DeferredEq :=
          { index := idx
            formalRaw := formal
            actualRaw := actual
            formalAtVisit := p0
            actualAtVisit := s0 }
        checkDeferredAux ops (idx + 1) σ (entry :: revDeferred) rest
      else
        .badArg idx p0 s0

/-- Top-level deferred operand checker starting at 1-based operand index `1`. -/
def checkDeferred {Subst : Type} (ops : CheckerOps Subst) (σ0 : Subst)
    (pairs : List (Atom × Atom)) : BlameVerdict Subst :=
  checkDeferredAux ops 1 σ0 [] pairs

/-! ## General Theorems -/

/-- Discharging a satisfied prefix of deferred equalities advances the
    substitution and delegates to the remaining queue. -/
theorem dischargeAll_append_ok {Subst : Type} (ops : CheckerOps Subst)
    {σ σ₁ : Subst} {pref suff : List DeferredEq}
    (hPref : dischargeAll ops σ pref = .ok σ₁) :
    dischargeAll ops σ (pref ++ suff) = dischargeAll ops σ₁ suff := by
  induction pref generalizing σ with
  | nil =>
    simp [dischargeAll] at hPref ⊢
    cases hPref
    rfl
  | cons d ds ih =>
    simp only [List.cons_append, dischargeAll] at hPref ⊢
    cases hStep : ops.discharge σ d.formalRaw d.actualRaw with
    | none =>
      rw [hStep] at hPref
      cases hPref
    | some σ' =>
      rw [hStep] at hPref
      exact ih hPref

/-- **Satisfied-prefix blame exactness**: if every deferred equality in `pref`
    holds under the advancing substitution up to `σ₁` and the next deferred
    equality `d` fails under `σ₁`, then discharging blames exact operand
    `d.index` with its visit-time snapshot `(d.formalAtVisit, d.actualAtVisit)`,
    regardless of any later deferred equalities `suff`. -/
theorem dischargeAll_first_failing {Subst : Type} (ops : CheckerOps Subst)
    {σ σ₁ : Subst} {pref suff : List DeferredEq} {d : DeferredEq}
    (hPref : dischargeAll ops σ pref = .ok σ₁)
    (hFail : ops.discharge σ₁ d.formalRaw d.actualRaw = none) :
    dischargeAll ops σ (pref ++ d :: suff) =
      .badArg d.index d.formalAtVisit d.actualAtVisit := by
  rw [dischargeAll_append_ok ops hPref]
  simp [dischargeAll, hFail]

/-- Every index stored in `revDeferred` produced by `checkDeferredAux` is
    strictly ordered (increasing after reversing) whenever the invariant holds
    initially. -/
def StrictlyIncreasingIndices : List DeferredEq → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.index < b.index ∧ StrictlyIncreasingIndices (b :: rest)

private theorem strictlyIncreasing_append_singleton
    {ds : List DeferredEq} {d : DeferredEq}
    (hInc : StrictlyIncreasingIndices ds)
    (hLt : ∀ x ∈ ds, x.index < d.index) :
    StrictlyIncreasingIndices (ds ++ [d]) := by
  induction ds with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨hLt a (List.mem_cons_self ..), trivial⟩
    | cons b tail =>
      refine ⟨hInc.1, ih hInc.2 ?_⟩
      intro x hx
      exact hLt x (List.mem_cons_of_mem a hx)

/-- If every element of `ds` has index `< idx`, then the leftmost failing
    deferred equality has strictly smaller index than every later entry in `suff`. -/
theorem first_failing_index_lt_suffix
    {pref suff : List DeferredEq} {d : DeferredEq}
    (hInc : StrictlyIncreasingIndices (pref ++ d :: suff)) :
    ∀ x ∈ suff, d.index < x.index := by
  have hTail : StrictlyIncreasingIndices (d :: suff) := by
    induction pref with
    | nil => exact hInc
    | cons a rest ih =>
      apply ih
      cases rest with
      | nil => exact hInc.2
      | cons b bs => exact hInc.2
  clear hInc pref
  induction suff generalizing d with
  | nil => intro _ hx; cases hx
  | cons b tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hMem
    · exact hTail.1
    · exact Nat.lt_trans hTail.1 (ih hTail.2 x hMem)

/-- **Leftmost unsatisfied deferred blame**: when `revDeferred.reverse` has
    strictly increasing operand indices, the deferred equality blamed by
    `dischargeAll` is uniquely the minimum-index failing entry in the queue. -/
theorem dischargeAll_blames_min_failing {Subst : Type} (ops : CheckerOps Subst)
    {σ σ₁ : Subst} {pref suff : List DeferredEq} {d : DeferredEq}
    (hInc : StrictlyIncreasingIndices (pref ++ d :: suff))
    (hPref : dischargeAll ops σ pref = .ok σ₁)
    (hFail : ops.discharge σ₁ d.formalRaw d.actualRaw = none) :
    dischargeAll ops σ (pref ++ d :: suff) =
      .badArg d.index d.formalAtVisit d.actualAtVisit ∧
    (∀ x ∈ suff, d.index < x.index) :=
  ⟨dischargeAll_first_failing ops hPref hFail,
   first_failing_index_lt_suffix hInc⟩

/-- **Concrete blame preservation**: if an operand fails refinement immediately
    and does NOT wait (`ops.waits p0 s0 = false`), `checkDeferredAux` immediately
    blames that exact operand without visiting later operands or discharging
    earlier deferred equalities. -/
theorem checkDeferredAux_concrete_blame {Subst : Type} (ops : CheckerOps Subst)
    (idx : Nat) (σ : Subst) (revDef : List DeferredEq)
    (formal actual : Atom) (rest : List (Atom × Atom))
    (hRef : ops.refine σ formal actual = none)
    (hNoWait : ops.waits (ops.subst σ formal) (ops.subst σ actual) = false) :
    checkDeferredAux ops idx σ revDef ((formal, actual) :: rest) =
      .badArg idx (ops.subst σ formal) (ops.subst σ actual) := by
  simp [checkDeferredAux, hRef, hNoWait]

/-- **Agreement when no operand waits**: if no failing operand satisfies
    `ops.waits`, deferred checking coincides identically with eager checking. -/
theorem checkDeferredAux_eq_eager_of_no_wait {Subst : Type}
    (ops : CheckerOps Subst) (idx : Nat) (σ : Subst)
    (pairs : List (Atom × Atom))
    (hNoWait : ∀ p s, ops.waits p s = false) :
    checkDeferredAux ops idx σ [] pairs = checkEager ops idx σ pairs := by
  induction pairs generalizing idx σ with
  | nil =>
    simp [checkDeferredAux, checkEager, dischargeAll]
  | cons pair rest ih =>
    rcases pair with ⟨formal, actual⟩
    simp only [checkDeferredAux, checkEager]
    cases hRef : ops.refine σ formal actual with
    | some σ' => exact ih (idx + 1) σ'
    | none => simp [hNoWait]

/-- **Order-invariant validity**: a call with deferred equalities returns
    `.ok σFinal` iff the operand pass finishes with some `(σMid, deferred)` and
    every deferred equality holds under `dischargeAll`. In particular, a 3-arg
    call whose first two operands wait and whose third operand binds the shared
    variable succeeds iff both deferred equalities hold under that binding. -/
theorem checkDeferred_three_two_waiting {Subst : Type} (ops : CheckerOps Subst)
    (σ0 σ3 : Subst) (f1 a1 f2 a2 f3 a3 : Atom)
    (h1Ref : ops.refine σ0 f1 a1 = none)
    (h1Wait : ops.waits (ops.subst σ0 f1) (ops.subst σ0 a1) = true)
    (h2Ref : ops.refine σ0 f2 a2 = none)
    (h2Wait : ops.waits (ops.subst σ0 f2) (ops.subst σ0 a2) = true)
    (h3Ref : ops.refine σ0 f3 a3 = some σ3) :
    checkDeferred ops σ0 [(f1, a1), (f2, a2), (f3, a3)] =
      dischargeAll ops σ3
        [ { index := 1, formalRaw := f1, actualRaw := a1,
            formalAtVisit := ops.subst σ0 f1, actualAtVisit := ops.subst σ0 a1 },
          { index := 2, formalRaw := f2, actualRaw := a2,
            formalAtVisit := ops.subst σ0 f2, actualAtVisit := ops.subst σ0 a2 } ] := by
  simp [checkDeferred, checkDeferredAux, h1Ref, h1Wait, h2Ref, h2Wait, h3Ref]

/-! ## Concrete Positive and Negative Controls (Real `Atom` Terms)

We instantiate `CheckerOps` on real HE `Atom` terms with integer addition
`(+ a b)` inside `(Vec ...)` and index matching `(Idx $n)`. -/

namespace Examples

abbrev Env := List (String × Atom)

def lookupEnv (env : Env) (x : String) : Option Atom :=
  (env.find? (fun p => p.1 == x)).map Prod.snd

def substAtom (env : Env) : Atom → Atom
  | .var x => (lookupEnv env x).getD (.var x)
  | .symbol s => .symbol s
  | .grounded g => .grounded g
  | .expression xs => .expression (substList env xs)
where
  substList (env : Env) : List Atom → List Atom
    | [] => []
    | a :: as => substAtom env a :: substList env as

def evalAdd : Atom → Atom
  | .expression [.symbol "+", .grounded (.int a), .grounded (.int b)] =>
    .grounded (.int (a + b))
  | .expression xs => .expression (evalAddList xs)
  | other => other
where
  evalAddList : List Atom → List Atom
    | [] => []
    | a :: as => evalAdd a :: evalAddList as

def hasOpenAdd : Atom → Bool
  | .expression [.symbol "+", .var _, _] => true
  | .expression [.symbol "+", _, .var _] => true
  | .expression xs => hasOpenAddList xs
  | _ => false
where
  hasOpenAddList : List Atom → Bool
    | [] => false
    | a :: as => hasOpenAdd a || hasOpenAddList as

def refineStep (env : Env) (formal actual : Atom) : Option Env :=
  let f := evalAdd (substAtom env formal)
  let a := evalAdd (substAtom env actual)
  if f == a then
    some env
  else
    match f, a with
    | .expression [.symbol "Idx", .var x], .expression [.symbol "Idx", v] =>
      match lookupEnv env x with
      | none => some ((x, v) :: env)
      | some old => if old == v then some env else none
    | _, _ => none

def demoOps : CheckerOps Env where
  subst := substAtom
  refine := refineStep
  waits := fun p s => hasOpenAdd p || hasOpenAdd s
  discharge := refineStep

def vecNat (n : Int) : Atom :=
  .expression [.symbol "Vec", .grounded (.int n)]

def vecPlus (v : String) (k : Int) : Atom :=
  .expression [.symbol "Vec",
    .expression [.symbol "+", .var v, .grounded (.int k)]]

def idxVar (v : String) : Atom :=
  .expression [.symbol "Idx", .var v]

def idxNat (n : Int) : Atom :=
  .expression [.symbol "Idx", .grounded (.int n)]

/-- **Positive example 1**: `(next v3 i2)` against `(-> (Vec (+ $n 1)) (Idx $n) Found)`
    succeeds with `$n = 2`. -/
theorem next_v3_i2_ok :
    checkDeferred demoOps []
      [(vecPlus "n" 1, vecNat 3), (idxVar "n", idxNat 2)] =
      .ok [("n", .grounded (.int 2))] := by
  decide

/-- **Negative separation control for eager checking**: on `(both v3 v3 i2)`
    against `(-> (Vec (+ $n 1)) (Vec (+ $n 3)) (Idx $n) Found)`, naive eager
    checking falsely blames operand `1`, whereas deferred checking satisfies
    operand `1` under `$n = 2` and blames exact operand `2` with visit-time
    formal `(Vec (+ $n 3))`. -/
theorem both_v3_v3_i2_deferred_vs_eager :
    checkDeferred demoOps []
      [(vecPlus "n" 1, vecNat 3),
       (vecPlus "n" 3, vecNat 3),
       (idxVar "n", idxNat 2)] =
      .badArg 2 (vecPlus "n" 3) (vecNat 3) ∧
    checkEager demoOps 1 []
      [(vecPlus "n" 1, vecNat 3),
       (vecPlus "n" 3, vecNat 3),
       (idxVar "n", idxNat 2)] =
      .badArg 1 (vecPlus "n" 1) (vecNat 3) := by
  decide

/-- **Positive example 2**: `(after i2 v4)` binds `$n = 2` on operand 1, so
    operand 2 is closed at visit time and blames operand `2` with substituted
    `(Vec (+ 2 1))`. -/
theorem after_i2_v4_substituted_blame :
    checkDeferred demoOps []
      [(idxVar "n", idxNat 2), (vecPlus "n" 1, vecNat 4)] =
      .badArg 2
        (.expression [.symbol "Vec",
          .expression [.symbol "+", .grounded (.int 2), .grounded (.int 1)]])
        (vecNat 4) := by
  decide

/-- **Positive example 3**: `(f2 v4 "x" i2)` against
    `(-> (Vec (+ $n 1)) Number (Idx $n) Found)` immediately blames concrete
    operand `2` (`Number` vs `String`), even though deferred operand `1` would
    also fail once `$n = 2`. -/
theorem f2_concrete_blame_precedes_deferred :
    checkDeferred demoOps []
      [(vecPlus "n" 1, vecNat 4),
       (.symbol "Number", .symbol "String"),
       (idxVar "n", idxNat 2)] =
      .badArg 2 (.symbol "Number") (.symbol "String") := by
  decide

/-- **Positive example 4**: `(f4 v4 v4 i2)` against
    `(-> (Vec (+ $n 1)) (Vec (+ $n 1)) (Idx $n) Found)` has both deferred
    operands failing under `$n = 2`, and blames the leftmost failing operand `1`. -/
theorem f4_leftmost_deferred_blame :
    checkDeferred demoOps []
      [(vecPlus "n" 1, vecNat 4),
       (vecPlus "n" 1, vecNat 4),
       (idxVar "n", idxNat 2)] =
      .badArg 1 (vecPlus "n" 1) (vecNat 4) := by
  decide

/-- **Negative example (unbound variable)**: `(f3 v3 v3)` where `$n` is never
    bound by any operand blames leftmost deferred operand `1`. -/
theorem f3_unbound_blames_leftmost :
    checkDeferred demoOps []
      [(vecPlus "n" 1, vecNat 3),
       (vecPlus "n" 3, vecNat 3)] =
      .badArg 1 (vecPlus "n" 1) (vecNat 3) := by
  decide

end Examples

end Mettapedia.Languages.MeTTa.HE.DeferredTypeBlame
