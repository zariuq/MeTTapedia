module

public import Mathlib.Data.List.Basic

/-!
# Operational, telescope, and bag-multiplicity laws for `prog1`, `progn`, and `let*`

Formalizes the operational semantics of `SequenceFirst.module` (`prog1`),
`SequenceLast.module` (`progn`), and `SequenceMany.module` (`let*`) over
arbitrary state-threading nondeterministic evaluators.

Key laws:
1. **Duality**: `prog1 (x :: xs)` evaluates `x` first and threads state through
   `discard xs`, returning `x`'s value at every resulting state; `progn (xs ++ [last])`
   threads state through `discard xs` and then evaluates `last`.
2. **Series associativity**: `discard (xs ++ ys)` factors through `discard xs`
   followed by `discard ys`, yielding composition laws for both `prog1` and `progn`.
3. **Nondeterministic multiplicity & annihilation**: any failing (`[]`) element in
   the series annihilates the entire `prog1` / `progn` result bag, and on
   state-invariant expressions the output multiplicity is the product of all
   element multiplicities.
4. **Deterministic effect threading**: when discarded elements are deterministic
   state transitions, `prog1` preserves the first value while applying all later
   effects, and `progn` evaluates the last expression in the post-effect state.
5. **Telescoping `let*` desugaring & PeTTa/HE held-value separation**:
   evaluating a binding telescope `bs` equals nested single-binding `let`,
   associates across telescope concatenation, is annihilated by any failing
   binding, and separates PeTTa's held `(Quote u)` substitution from HE's
   re-evaluating direct substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.SequenceSeries

section General

variable {E V S : Type}

/-- Evaluate a list of expressions left-to-right, discarding values while
threading state and preserving branch multiplicity. -/
def discard (step : E → S → List (V × S)) : List E → S → List S
  | [], s => [s]
  | x :: xs, s => (step x s).flatMap (fun p => discard step xs p.2)

/-- `SequenceFirst` (`prog1`): evaluate a nonempty series left-to-right and
return the first expression's value paired with each final state. -/
def prog1 (step : E → S → List (V × S)) : List E → S → List (V × S)
  | [], _ => []
  | x :: xs, s => (step x s).flatMap (fun p => (discard step xs p.2).map (fun s' => (p.1, s')))

/-- `SequenceLast` (`progn`): evaluate a nonempty series left-to-right and
return the last expression's outcomes. -/
def progn (step : E → S → List (V × S)) : List E → S → List (V × S)
  | [], _ => []
  | [x], s => step x s
  | x :: y :: xs, s => (step x s).flatMap (fun p => progn step (y :: xs) p.2)

@[simp] theorem discard_nil (step : E → S → List (V × S)) (s : S) :
    discard step [] s = [s] := rfl

@[simp] theorem discard_cons (step : E → S → List (V × S)) (x : E) (xs : List E) (s : S) :
    discard step (x :: xs) s = (step x s).flatMap (fun p => discard step xs p.2) := rfl

@[simp] theorem prog1_nil (step : E → S → List (V × S)) (s : S) :
    prog1 step [] s = [] := rfl

@[simp] theorem progn_nil (step : E → S → List (V × S)) (s : S) :
    progn step [] s = [] := rfl

theorem prog1_singleton (step : E → S → List (V × S)) (x : E) (s : S) :
    prog1 step [x] s = step x s := by
  simp [prog1]

theorem progn_singleton (step : E → S → List (V × S)) (x : E) (s : S) :
    progn step [x] s = step x s := rfl

/-- Associativity of `discard` across list concatenation. -/
theorem discard_append (step : E → S → List (V × S)) (xs ys : List E) (s : S) :
    discard step (xs ++ ys) s = (discard step xs s).flatMap (discard step ys) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, discard_cons, List.flatMap_assoc]
    congr 1
    funext p
    exact ih p.2

/-- Exact duality: `progn (xs ++ [last])` runs `discard xs` and then `step last`. -/
theorem progn_append_singleton (step : E → S → List (V × S)) (xs : List E) (last : E) (s : S) :
    progn step (xs ++ [last]) s = (discard step xs s).flatMap (step last) := by
  induction xs generalizing s with
  | nil => simp [progn]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, progn, discard_cons, discard_nil,
        List.flatMap_assoc]
      congr 1
      funext p
      simp
    | cons y ys =>
      simp only [List.cons_append, progn, discard_cons, List.flatMap_assoc]
      congr 1
      funext p
      simpa [discard_cons, List.flatMap_assoc] using ih p.2

/-- Composition law for `prog1` under tail extension. -/
theorem prog1_append (step : E → S → List (V × S)) (x : E) (xs ys : List E) (s : S) :
    prog1 step (x :: (xs ++ ys)) s =
      (prog1 step (x :: xs) s).flatMap (fun p => (discard step ys p.2).map (fun s' => (p.1, s'))) := by
  simp only [prog1, discard_append, List.flatMap_assoc]
  congr 1
  funext p
  simp only [List.flatMap_map, List.map_flatMap]

/-- Composition law for `progn` under prefix extension. -/
theorem progn_append_cons (step : E → S → List (V × S)) (xs : List E) (y : E) (ys : List E) (s : S) :
    progn step (xs ++ (y :: ys)) s = (discard step xs s).flatMap (progn step (y :: ys)) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, progn, discard_cons, discard_nil,
        List.flatMap_assoc]
      congr 1
      funext p
      simp
    | cons z zs =>
      simp only [List.cons_append, progn, discard_cons, List.flatMap_assoc]
      congr 1
      funext p
      simpa [discard_cons, List.flatMap_assoc] using ih p.2

/-- A failing expression (`step e _ = []`) anywhere in `xs` annihilates `discard xs`. -/
theorem discard_eq_nil_of_mem_empty (step : E → S → List (V × S)) {xs : List E} {e : E}
    (hmem : e ∈ xs) (hempty : ∀ s, step e s = []) (s : S) :
    discard step xs s = [] := by
  induction xs generalizing s with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [discard_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [hempty s]
    · simp [ih htail]

/-- A failing expression anywhere in the tail annihilates `prog1`. -/
theorem prog1_eq_nil_of_tail_empty (step : E → S → List (V × S)) (x : E) {xs : List E} {e : E}
    (hmem : e ∈ xs) (hempty : ∀ s, step e s = []) (s : S) :
    prog1 step (x :: xs) s = [] := by
  simp [prog1, discard_eq_nil_of_mem_empty step hmem hempty]

/-- A failing expression anywhere in the prefix annihilates `progn`. -/
theorem progn_eq_nil_of_prefix_empty (step : E → S → List (V × S)) {xs : List E} (last : E) {e : E}
    (hmem : e ∈ xs) (hempty : ∀ s, step e s = []) (s : S) :
    progn step (xs ++ [last]) s = [] := by
  rw [progn_append_singleton, discard_eq_nil_of_mem_empty step hmem hempty]
  rfl

/-- State-invariant multiplicity law: when every expression preserves state `s`,
`discard` yields `(∏ |step e s|)` copies of `s`. -/
theorem discard_replicate_of_pure (step : E → S → List (V × S)) (xs : List E) (s : S)
    (hpure : ∀ e ∈ xs, ∀ p ∈ step e s, p.2 = s) :
    discard step xs s = List.replicate ((xs.map (fun e => (step e s).length)).foldr (· * ·) 1) s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail := ih (fun e he => hpure e (List.mem_cons_of_mem _ he))
    simp only [discard_cons, List.map_cons, List.foldr_cons]
    have hmap :
        (step x s).flatMap (fun p => discard step xs p.2) =
          (step x s).flatMap (fun _ =>
            List.replicate ((xs.map (fun e => (step e s).length)).foldr (· * ·) 1) s) := by
      apply List.flatMap_congr
      intro p hp
      rw [hpure x List.mem_cons_self p hp, htail]
    rw [hmap]
    generalize (xs.map (fun e => (step e s).length)).foldr (· * ·) 1 = m
    induction (step x s) with
    | nil => simp
    | cons p ps ihp =>
      simp only [List.flatMap_cons, List.length_cons, ihp]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, List.replicate_add]

/-- Pure `prog1` multiplicity: every answer of `x` is multiplied by the product
of the answer counts of all later expressions. -/
theorem prog1_length_of_pure (step : E → S → List (V × S)) (x : E) (xs : List E) (s : S)
    (hx : ∀ p ∈ step x s, p.2 = s)
    (hxs : ∀ e ∈ xs, ∀ p ∈ step e s, p.2 = s) :
    (prog1 step (x :: xs) s).length =
      (step x s).length * (xs.map (fun e => (step e s).length)).foldr (· * ·) 1 := by
  simp only [prog1]
  have hcongr :
      (step x s).flatMap (fun p => (discard step xs p.2).map (fun s' => (p.1, s'))) =
        (step x s).flatMap (fun p =>
          (List.replicate ((xs.map (fun e => (step e s).length)).foldr (· * ·) 1) s).map
            (fun s' => (p.1, s'))) := by
    apply List.flatMap_congr
    intro p hp
    rw [hx p hp, discard_replicate_of_pure step xs s hxs]
  rw [hcongr]
  generalize (xs.map (fun e => (step e s).length)).foldr (· * ·) 1 = m
  induction (step x s) with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_replicate,
      List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Deterministic effect threading for `prog1`: if `tail` deterministically updates
state via `f : S → S`, `prog1 [first, tail]` returns `first`'s values paired with
the post-effect states `f s'`. -/
theorem prog1_det_effect (step : E → S → List (V × S)) (first eff : E) (u : V) (f : S → S) (s : S)
    (hdet : ∀ s', step eff s' = [(u, f s')]) :
    prog1 step [first, eff] s = (step first s).map (fun p => (p.1, f p.2)) := by
  simp only [prog1, discard_cons, discard_nil, hdet, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil]
  induction (step first s) with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- Deterministic effect threading for `progn`: if `eff` deterministically updates
state via `f : S → S`, `progn [eff, last]` evaluates `last` in `f s`. -/
theorem progn_det_effect (step : E → S → List (V × S)) (eff last : E) (u : V) (f : S → S) (s : S)
    (hdet : step eff s = [(u, f s)]) :
    progn step [eff, last] s = step last (f s) := by
  simp [progn, hdet]

end General

section Telescope

variable {Name Expr Val S : Type}

/-- One binding step `(x, rhs)` in a `let*` telescope. -/
structure Binding (Name Expr : Type) where
  var : Name
  rhs : Expr
deriving DecidableEq, Repr

/-- Single-binding `let` parameterized by `embed : Val → Val` (e.g. `quote` in
PeTTa vs. identity in HE) and environment extension `bindEnv`. -/
def evalLet1 (eval : (Name → Option Val) → Expr → S → List (Val × S))
    (bindEnv : (Name → Option Val) → Name → Val → (Name → Option Val))
    (embed : Val → Val) (b : Binding Name Expr)
    (k : (Name → Option Val) → S → List (Val × S))
    (env : Name → Option Val) (s : S) : List (Val × S) :=
  (eval env b.rhs s).flatMap (fun p => k (bindEnv env b.var (embed p.1)) p.2)

/-- Telescoping `let*` evaluator (`SequenceMany` / `SequenceManyHE`). -/
def evalLetStar (eval : (Name → Option Val) → Expr → S → List (Val × S))
    (bindEnv : (Name → Option Val) → Name → Val → (Name → Option Val))
    (embed : Val → Val) :
    List (Binding Name Expr) → Expr → (Name → Option Val) → S → List (Val × S)
  | [], body, env, s => eval env body s
  | b :: bs, body, env, s =>
      evalLet1 eval bindEnv embed b (evalLetStar eval bindEnv embed bs body) env s

/-- Telescoping `let*` equals right-nested single-binding `let` over the body. -/
theorem evalLetStar_eq_foldr (eval : (Name → Option Val) → Expr → S → List (Val × S))
    (bindEnv : (Name → Option Val) → Name → Val → (Name → Option Val))
    (embed : Val → Val) (bs : List (Binding Name Expr)) (body : Expr)
    (env : Name → Option Val) (s : S) :
    evalLetStar eval bindEnv embed bs body env s =
      (bs.foldr (evalLet1 eval bindEnv embed) (fun env' s' => eval env' body s')) env s := by
  induction bs generalizing env s with
  | nil => rfl
  | cons b bs ih =>
    simp only [evalLetStar, List.foldr_cons, evalLet1]
    congr 1
    funext p
    exact ih (bindEnv env b.var (embed p.1)) p.2

/-- Associativity of binding telescopes: `let* (bs1 ++ bs2) body` runs `bs1` and
passes each resulting environment and state to `let* bs2 body`. -/
theorem evalLetStar_append (eval : (Name → Option Val) → Expr → S → List (Val × S))
    (bindEnv : (Name → Option Val) → Name → Val → (Name → Option Val))
    (embed : Val → Val) (bs1 bs2 : List (Binding Name Expr)) (body : Expr)
    (env : Name → Option Val) (s : S) :
    evalLetStar eval bindEnv embed (bs1 ++ bs2) body env s =
      (bs1.foldr (evalLet1 eval bindEnv embed)
        (evalLetStar eval bindEnv embed bs2 body)) env s := by
  induction bs1 generalizing env s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, evalLetStar, List.foldr_cons, evalLet1]
    congr 1
    funext p
    exact ih (bindEnv env b.var (embed p.1)) p.2

/-- A failing binding anywhere in a `let*` telescope annihilates the result bag. -/
theorem evalLetStar_eq_nil_of_mem_empty
    (eval : (Name → Option Val) → Expr → S → List (Val × S))
    (bindEnv : (Name → Option Val) → Name → Val → (Name → Option Val))
    (embed : Val → Val) {bs : List (Binding Name Expr)} {b : Binding Name Expr}
    (body : Expr) (hmem : b ∈ bs)
    (hempty : ∀ env s, eval env b.rhs s = [])
    (env : Name → Option Val) (s : S) :
    evalLetStar eval bindEnv embed bs body env s = [] := by
  induction bs generalizing env s with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [evalLetStar, evalLet1]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [hempty env s]
    · simp [ih htail]

end Telescope

section Controls

inductive ToyExpr where
  | readState
  | incState
  | pureVal (v : Nat)
  | branchTwo (a b : Nat)
  | fail
deriving DecidableEq, Repr

def toyStep : ToyExpr → Nat → List (Nat × Nat)
  | .readState, s => [(s, s)]
  | .incState, s => [(s + 1, s + 1)]
  | .pureVal v, s => [(v, s)]
  | .branchTwo a b, s => [(a, s), (b, s)]
  | .fail, _ => []

/-- Positive & negative controls for `prog1` and `progn`:
1. `prog1 [readState, incState]` returns the old value `0` with the updated state `1`
   (unlike dropping the tail, which leaves state `0`).
2. `progn [incState, readState]` observes the updated state `1` (unlike skipping `incState`).
3. `prog1 [pureVal 7, fail]` yields `[]` (empty tail annihilates the first answer).
4. `prog1 [pureVal 7, branchTwo 1 2]` yields two copies `[(7, 0), (7, 0)]` (multiplicity 2). -/
theorem series_controls :
    prog1 toyStep [.readState, .incState] 0 = [(0, 1)] ∧
      progn toyStep [.incState, .readState] 0 = [(1, 1)] ∧
      prog1 toyStep [.pureVal 7, .fail] 0 = [] ∧
      progn toyStep [.fail, .pureVal 7] 0 = [] ∧
      prog1 toyStep [.pureVal 7, .branchTwo 1 2] 0 = [(7, 0), (7, 0)] ∧
      progn toyStep [.branchTwo 1 2, .pureVal 7] 0 = [(7, 0), (7, 0)] := by
  decide

inductive ValTerm where
  | num (n : Nat)
  | thunkAdd (a b : Nat)
  | held (v : ValTerm)
deriving DecidableEq, Repr

inductive LetExpr where
  | quotedAdd (a b : Nat)
  | ref (x : String)
  | fail
deriving DecidableEq, Repr

def forceVal : ValTerm → ValTerm
  | .thunkAdd a b => .num (a + b)
  | .held v => v
  | .num n => .num n

def toyLetEval (env : String → Option ValTerm) : LetExpr → Unit → List (ValTerm × Unit)
  | .quotedAdd a b, _ => [(.thunkAdd a b, ())]
  | .ref x, _ => match env x with | some v => [(forceVal v, ())] | none => []
  | .fail, _ => []

def toyBind (env : String → Option ValTerm) (x : String) (v : ValTerm) : String → Option ValTerm :=
  fun y => if y = x then some v else env y

/-- Positive & negative control separating PeTTa `SequenceMany` (`ValTerm.held`,
preserving quoted expressions without re-evaluation) from HE `SequenceManyHE`
(`id`, re-evaluating bound expressions when read), plus failing-binding annihilation. -/
theorem letStar_petta_vs_he_controls :
    let bs : List (Binding String LetExpr) := [⟨"x", .quotedAdd 1 2⟩, ⟨"y", .ref "x"⟩]
    let env0 : String → Option ValTerm := fun _ => none
    evalLetStar toyLetEval toyBind ValTerm.held bs (.ref "y") env0 () = [(.thunkAdd 1 2, ())] ∧
      evalLetStar toyLetEval toyBind id bs (.ref "y") env0 () = [(.num 3, ())] ∧
      evalLetStar toyLetEval toyBind ValTerm.held (bs ++ [⟨"z", .fail⟩]) (.ref "y") env0 () = [] := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.SequenceSeries
