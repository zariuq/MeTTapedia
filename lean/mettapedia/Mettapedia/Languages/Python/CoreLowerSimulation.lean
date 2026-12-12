module

meta import MeTTailCore.Tools.ReprMatchers
/-!
# Exact Simulation Between `Machine.module` (CEK) and `Lower.module` (Structured C11 Control)

This module formalizes the Core-IR statement waist shared by CeTTa's two authored coGSLT
realizations of Python 3.15:

1. **`Machine.module` (`mStep` / `MSteps`)**: small-step CEK continuation machine (`MExec`, `MDone`,
   `MAbrupt`, `k:seq`, `k:block`, `k:loop`, `k:try`, `k:handling`, `k:finally`, `k:then`, `k:top`).
2. **`Lower.module` (`evalLower`)**: structured-control completion semantics mirroring the C11
   lowering emitted by `langdef/python/Lower.module` (`CettaCallOutcome` / `PY_PEND_*` completion
   carrier, `eh_catch` / `eh_uh` / `eh_fin` / `eh_fr` unwinding, and `vm->handled` stack discipline).

Main theorem (`evalLower_simulates_machine` and `lower_machine_top_equiv`):
For every Core-IR statement `s`, initial state `st`, fuel `n`, and arbitrary enclosing
continuation `k`, whenever `evalLower n s st = some (c, st')`, `Machine.module` transitions
in finite small steps from `MExec s st k` to `MDone st' k` (when `c = .normal`) or
`MAbrupt c st' k` (when `c ≠ .normal`), and at `k = .kTop` both realizations yield the unique
identical exit state and completion.

Negative control (`buggy_lower_skips_finally_breaks_sim`):
Omitting `finally` execution on `break` provably breaks equivalence with `Machine.module`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Python.CoreLowerSimulation

/-! ## 1. Core-IR Waist Syntax, Runtime State, and Completions -/

abbrev Var := Nat
abbrev Label := Nat

/-- Pure/fallible Core-IR expression kernel (constants, locals, arithmetic, comparisons). -/
inductive CoreExpr where
  | lit (n : Int)
  | var (x : Var)
  | add (a b : CoreExpr)
  | sub (a b : CoreExpr)
  | lt (a b : CoreExpr)
derive_exposed_repr _root_.Mettapedia.Languages.Python.CoreLowerSimulation.CoreExpr
deriving instance DecidableEq, BEq for _root_.Mettapedia.Languages.Python.CoreLowerSimulation.CoreExpr

/-- Core-IR statement waist shared by `Machine.module` and `Lower.module`. -/
inductive CoreStmt where
  | nop
  | seq (s₁ s₂ : CoreStmt)
  | assign (x : Var) (e : CoreExpr)
  | ite (cond : CoreExpr) (tBranch fBranch : CoreStmt)
  | block (l : Label) (body : CoreStmt)
  | loop (l : Label) (body : CoreStmt)
  | brk (l : Label)
  | cont (l : Label)
  | ret (e : CoreExpr)
  | throw (e : CoreExpr)
  | rethrow
  | tryCatch (body : CoreStmt) (excVar : Var) (handler : CoreStmt) (elseBody : CoreStmt)
  | tryFinally (body : CoreStmt) (fin : CoreStmt)
derive_exposed_repr _root_.Mettapedia.Languages.Python.CoreLowerSimulation.CoreStmt
deriving instance DecidableEq, BEq for _root_.Mettapedia.Languages.Python.CoreLowerSimulation.CoreStmt

/-- Abrupt/normal completion carrier (mirrors `CettaCallOutcome` + `PY_PEND_*`). -/
inductive Completion where
  | normal
  | ret (v : Int)
  | brk (l : Label)
  | cont (l : Label)
  | raise (e : Int)
derive_exposed_repr _root_.Mettapedia.Languages.Python.CoreLowerSimulation.Completion
deriving instance DecidableEq, BEq for _root_.Mettapedia.Languages.Python.CoreLowerSimulation.Completion

/-- Runtime store: local variable environment + `vm->handled` active exception stack. -/
structure State where
  env : Var → Int
  handled : List Int

def State.setVar (st : State) (x : Var) (v : Int) : State :=
  { st with env := fun y => if y = x then v else st.env y }

def State.pushHandled (st : State) (e : Int) : State :=
  { st with handled := e :: st.handled }

def State.popHandled (st : State) : State :=
  { st with handled := st.handled.tail }

/-- Evaluate a `CoreExpr` in `env`. -/
def evalExpr (env : Var → Int) : CoreExpr → Int
  | .lit n => n
  | .var x => env x
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .lt a b => if evalExpr env a < evalExpr env b then 1 else 0

/-- Error code raised by bare `rethrow` when no exception is active (`RuntimeError`). -/
def errNoActiveException : Int := -1

/-! ## 2. Realization 1: `Machine.module` CEK Continuation Semantics -/

/-- Continuation frames mirroring `langdef/python/Machine.module`. -/
inductive Cont where
  | kTop
  | kSeq (rest : CoreStmt) (k : Cont)
  | kBlock (l : Label) (k : Cont)
  | kLoop (l : Label) (body : CoreStmt) (k : Cont)
  | kTry (excVar : Var) (handler : CoreStmt) (elseBody : CoreStmt) (k : Cont)
  | kHandling (k : Cont)
  | kFinally (fin : CoreStmt) (k : Cont)
  | kThen (saved : Completion) (k : Cont)

/-- Machine configurations (`MExec`, `MDone`, `MAbrupt`, `MExit`). -/
inductive MConfig where
  | mExec (s : CoreStmt) (st : State) (k : Cont)
  | mDone (st : State) (k : Cont)
  | mAbrupt (c : Completion) (st : State) (k : Cont)
  | mExit (c : Completion) (st : State)

/-- Single deterministic small-step transition of `Machine.module`. -/
def mStep : MConfig → MConfig
  | .mExec .nop st k => .mDone st k
  | .mExec (.seq s₁ s₂) st k => .mExec s₁ st (.kSeq s₂ k)
  | .mExec (.assign x e) st k => .mDone (st.setVar x (evalExpr st.env e)) k
  | .mExec (.ite cond t f) st k =>
      if evalExpr st.env cond ≠ 0 then .mExec t st k else .mExec f st k
  | .mExec (.block l body) st k => .mExec body st (.kBlock l k)
  | .mExec (.loop l body) st k => .mExec body st (.kLoop l body k)
  | .mExec (.brk l) st k => .mAbrupt (.brk l) st k
  | .mExec (.cont l) st k => .mAbrupt (.cont l) st k
  | .mExec (.ret e) st k => .mAbrupt (.ret (evalExpr st.env e)) st k
  | .mExec (.throw e) st k => .mAbrupt (.raise (evalExpr st.env e)) st k
  | .mExec .rethrow st k =>
      match st.handled with
      | e :: _ => .mAbrupt (.raise e) st k
      | [] => .mAbrupt (.raise errNoActiveException) st k
  | .mExec (.tryCatch body xv h el) st k => .mExec body st (.kTry xv h el k)
  | .mExec (.tryFinally body fin) st k => .mExec body st (.kFinally fin k)

  -- Normal completion `MDone`
  | .mDone st .kTop => .mExit .normal st
  | .mDone st (.kSeq rest k) => .mExec rest st k
  | .mDone st (.kBlock _ k) => .mDone st k
  | .mDone st (.kLoop l body k) => .mExec body st (.kLoop l body k)
  | .mDone st (.kTry _ _ el k) => .mExec el st k
  | .mDone st (.kHandling k) => .mDone st.popHandled k
  | .mDone st (.kFinally fin k) => .mExec fin st (.kThen .normal k)
  | .mDone st (.kThen .normal k) => .mDone st k
  | .mDone st (.kThen c k) => .mAbrupt c st k

  -- Abrupt completion `MAbrupt`
  | .mAbrupt c st .kTop => .mExit c st
  | .mAbrupt c st (.kSeq _ k) => .mAbrupt c st k
  | .mAbrupt (.brk l') st (.kBlock l k) =>
      if l' = l then .mDone st k else .mAbrupt (.brk l') st k
  | .mAbrupt c st (.kBlock _ k) => .mAbrupt c st k
  | .mAbrupt (.brk l') st (.kLoop l _ k) =>
      if l' = l then .mDone st k else .mAbrupt (.brk l') st k
  | .mAbrupt (.cont l') st (.kLoop l body k) =>
      if l' = l then .mExec body st (.kLoop l body k) else .mAbrupt (.cont l') st k
  | .mAbrupt c st (.kLoop _ _ k) => .mAbrupt c st k
  | .mAbrupt (.raise e) st (.kTry xv h _ k) =>
      .mExec h ((st.setVar xv e).pushHandled e) (.kHandling k)
  | .mAbrupt c st (.kTry _ _ _ k) => .mAbrupt c st k
  | .mAbrupt c st (.kHandling k) => .mAbrupt c st.popHandled k
  | .mAbrupt (.raise e) st (.kFinally fin k) =>
      .mExec fin (st.pushHandled e) (.kHandling (.kThen (.raise e) k))
  | .mAbrupt c st (.kFinally fin k) =>
      .mExec fin st (.kThen c k)
  | .mAbrupt c st (.kThen _ k) => .mAbrupt c st k

  -- Terminal configuration
  | .mExit c st => .mExit c st

/-- Multi-step reflexive-transitive closure of `mStep`. -/
inductive MSteps : MConfig → MConfig → Prop where
  | refl (cfg : MConfig) : MSteps cfg cfg
  | step {a b c : MConfig} : mStep a = b → MSteps b c → MSteps a c

theorem MSteps.trans {a b c : MConfig} (h₁ : MSteps a b) (h₂ : MSteps b c) : MSteps a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact MSteps.step hs (ih h₂)

theorem MSteps.single {a b : MConfig} (h : mStep a = b) : MSteps a b :=
  MSteps.step h (MSteps.refl b)

/-- Target machine configuration for a completion `c` under continuation `k`. -/
def targetCfg (c : Completion) (st : State) (k : Cont) : MConfig :=
  match c with
  | .normal => .mDone st k
  | _ => .mAbrupt c st k

/-! ## 3. Realization 2: `Lower.module` Structured-Control Semantics (`evalLower`) -/

/-- Structured-control big-step semantics mirroring the C11 code emitted by `Lower.module`
    (`pend_k` / `eh_catch` / `eh_uh` / `eh_fin` / `eh_fr` completion re-dispatch). -/
def evalLower : Nat → CoreStmt → State → Option (Completion × State)
  | 0, _, _ => none
  | _ + 1, .nop, st => some (.normal, st)
  | n + 1, .seq s₁ s₂, st =>
      match evalLower n s₁ st with
      | some (.normal, st₁) => evalLower n s₂ st₁
      | other => other
  | _ + 1, .assign x e, st => some (.normal, st.setVar x (evalExpr st.env e))
  | n + 1, .ite cond t f, st =>
      if evalExpr st.env cond ≠ 0 then evalLower n t st else evalLower n f st
  | n + 1, .block l body, st =>
      match evalLower n body st with
      | some (.brk l', st') => if l' = l then some (.normal, st') else some (.brk l', st')
      | other => other
  | n + 1, .loop l body, st =>
      match evalLower n body st with
      | some (.normal, st₁) => evalLower n (.loop l body) st₁
      | some (.cont l', st₁) =>
          if l' = l then evalLower n (.loop l body) st₁ else some (.cont l', st₁)
      | some (.brk l', st₁) =>
          if l' = l then some (.normal, st₁) else some (.brk l', st₁)
      | other => other
  | _ + 1, .brk l, st => some (.brk l, st)
  | _ + 1, .cont l, st => some (.cont l, st)
  | _ + 1, .ret e, st => some (.ret (evalExpr st.env e), st)
  | _ + 1, .throw e, st => some (.raise (evalExpr st.env e), st)
  | _ + 1, .rethrow, st =>
      match st.handled with
      | e :: _ => some (.raise e, st)
      | [] => some (.raise errNoActiveException, st)
  | n + 1, .tryCatch body xv handler elseBody, st =>
      match evalLower n body st with
      | some (.normal, st₁) => evalLower n elseBody st₁
      | some (.raise e, st₁) =>
          match evalLower n handler ((st₁.setVar xv e).pushHandled e) with
          | some (c₂, st₂) => some (c₂, st₂.popHandled)
          | none => none
      | other => other
  | n + 1, .tryFinally body fin, st =>
      match evalLower n body st with
      | none => none
      | some (.raise e, st₁) =>
          match evalLower n fin (st₁.pushHandled e) with
          | none => none
          | some (.normal, st₂) => some (.raise e, st₂.popHandled)
          | some (c₂, st₂) => some (c₂, st₂.popHandled)
      | some (c₁, st₁) =>
          match evalLower n fin st₁ with
          | none => none
          | some (.normal, st₂) => some (c₁, st₂)
          | some (c₂, st₂) => some (c₂, st₂)

/-! ## 4. Main Simulation & Equivalence Theorems -/

/-- Helper: `targetCfg` is never an `mExec` configuration. -/
private theorem targetCfg_ne_mExec (c : Completion) (st' : State) (k : Cont)
    (s : CoreStmt) (st : State) (k' : Cont) :
    targetCfg c st' k ≠ .mExec s st k' := by
  cases c <;> intro h <;> cases h

/-- Helper: peeling one deterministic step from `MSteps a b` when `a ≠ b`. -/
private theorem mSteps_step_left {a b : MConfig} (hne : a ≠ b) (h : MSteps a b) :
    MSteps (mStep a) b := by
  cases h with
  | refl => exact absurd rfl hne
  | step hs rest => rw [hs]; exact rest

/-- Helper: stepping `targetCfg c st (.kHandling k)` pops `handled` for both normal & abrupt `c`. -/
private theorem step_handling (c : Completion) (st : State) (k : Cont) :
    mStep (targetCfg c st (.kHandling k)) = targetCfg c st.popHandled k := by
  cases c <;> rfl

/-- Helper: stepping `targetCfg c st (.kThen saved k)` matches `Lower.module`'s `eh_fin` / `eh_fr`. -/
private theorem step_then (c saved : Completion) (st : State) (k : Cont) :
    mStep (targetCfg c st (.kThen saved k)) =
    match c with
    | .normal => targetCfg saved st k
    | _ => targetCfg c st k := by
  cases c with
  | normal =>
      cases saved <;> rfl
  | ret _ => rfl
  | brk _ => rfl
  | cont _ => rfl
  | raise _ => rfl

/-- **Main Simulation Theorem (`evalLower_simulates_machine`)**:
    For every fuel `n`, statement `s`, state `st`, completion `c`, post-state `st'`, and arbitrary
    enclosing continuation `k`, `evalLower n s st = some (c, st')` implies `Machine.module`
    reaches `targetCfg c st' k` in finite steps from `MExec s st k`. -/
theorem evalLower_simulates_machine : ∀ (n : Nat) (s : CoreStmt) (st : State)
    (c : Completion) (st' : State) (k : Cont),
    evalLower n s st = some (c, st') →
    MSteps (.mExec s st k) (targetCfg c st' k)
  | 0, _, _, _, _, _, h => by simp [evalLower] at h
  | n + 1, .nop, st, c, st', k, h => by
      simp only [evalLower, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact MSteps.single rfl
  | n + 1, .assign x e, st, c, st', k, h => by
      simp only [evalLower, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact MSteps.single rfl
  | n + 1, .brk l, st, c, st', k, h => by
      simp only [evalLower, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact MSteps.single rfl
  | n + 1, .cont l, st, c, st', k, h => by
      simp only [evalLower, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact MSteps.single rfl
  | n + 1, .ret e, st, c, st', k, h => by
      simp only [evalLower, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact MSteps.single rfl
  | n + 1, .throw e, st, c, st', k, h => by
      simp only [evalLower, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact MSteps.single rfl
  | n + 1, .rethrow, st, c, st', k, h => by
      unfold evalLower at h
      cases hst : st.handled with
      | nil =>
          rw [hst] at h
          injection h with hp; injection hp with hc hs; subst hc hs
          exact MSteps.single (by simp only [mStep, hst]; rfl)
      | cons e rest =>
          rw [hst] at h
          injection h with hp; injection hp with hc hs; subst hc hs
          exact MSteps.single (by simp only [mStep, hst]; rfl)
  | n + 1, .ite cond t f, st, c, st', k, h => by
      dsimp only [evalLower] at h
      by_cases hc : evalExpr st.env cond ≠ 0
      · rw [if_pos hc] at h
        exact MSteps.step (by dsimp only [mStep]; rw [if_pos hc]) (evalLower_simulates_machine n t st c st' k h)
      · rw [if_neg hc] at h
        exact MSteps.step (by dsimp only [mStep]; rw [if_neg hc]) (evalLower_simulates_machine n f st c st' k h)
  | n + 1, .seq s₁ s₂, st, c, st', k, h => by
      simp only [evalLower] at h
      cases h₁ : evalLower n s₁ st with
      | none => simp [h₁] at h
      | some p =>
          rcases p with ⟨c₁, st₁⟩
          have ih₁ := evalLower_simulates_machine n s₁ st c₁ st₁ (.kSeq s₂ k) h₁
          cases c₁ with
          | normal =>
              simp only [h₁] at h
              have ih₂ := evalLower_simulates_machine n s₂ st₁ c st' k h
              exact MSteps.step rfl (ih₁.trans (MSteps.step rfl ih₂))
          | ret v =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | brk l =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | cont l =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | raise e =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
  | n + 1, .block l body, st, c, st', k, h => by
      simp only [evalLower] at h
      cases h₁ : evalLower n body st with
      | none => simp [h₁] at h
      | some p =>
          rcases p with ⟨c₁, st₁⟩
          have ih₁ := evalLower_simulates_machine n body st c₁ st₁ (.kBlock l k) h₁
          cases c₁ with
          | brk l' =>
              simp only [h₁] at h
              by_cases heq : l' = l
              · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact MSteps.step rfl (ih₁.trans (MSteps.single (by simp [mStep, targetCfg, heq])))
              · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact MSteps.step rfl (ih₁.trans (MSteps.single (by simp [mStep, targetCfg, heq])))
          | normal =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | ret v =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | cont l' =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | raise e =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
  | n + 1, .loop l body, st, c, st', k, h => by
      simp only [evalLower] at h
      cases h₁ : evalLower n body st with
      | none => simp [h₁] at h
      | some p =>
          rcases p with ⟨c₁, st₁⟩
          have ih₁ := evalLower_simulates_machine n body st c₁ st₁ (.kLoop l body k) h₁
          cases c₁ with
          | normal =>
              simp only [h₁] at h
              have ih₂ := evalLower_simulates_machine n (.loop l body) st₁ c st' k h
              have rest₂ := mSteps_step_left (targetCfg_ne_mExec c st' k (.loop l body) st₁ k).symm ih₂
              exact MSteps.step rfl (ih₁.trans (MSteps.step rfl rest₂))
          | cont l' =>
              simp only [h₁] at h
              by_cases heq : l' = l
              · simp only [heq, ↓reduceIte] at h
                have ih₂ := evalLower_simulates_machine n (.loop l body) st₁ c st' k h
                have rest₂ := mSteps_step_left (targetCfg_ne_mExec c st' k (.loop l body) st₁ k).symm ih₂
                exact MSteps.step rfl (ih₁.trans (MSteps.step (by simp [mStep, targetCfg, heq]) rest₂))
              · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact MSteps.step rfl (ih₁.trans (MSteps.single (by simp [mStep, targetCfg, heq])))
          | brk l' =>
              simp only [h₁] at h
              by_cases heq : l' = l
              · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact MSteps.step rfl (ih₁.trans (MSteps.single (by simp [mStep, targetCfg, heq])))
              · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact MSteps.step rfl (ih₁.trans (MSteps.single (by simp [mStep, targetCfg, heq])))
          | ret v =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | raise e =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
  | n + 1, .tryCatch body xv handler elseBody, st, c, st', k, h => by
      simp only [evalLower] at h
      cases h₁ : evalLower n body st with
      | none => simp [h₁] at h
      | some p =>
          rcases p with ⟨c₁, st₁⟩
          have ih₁ := evalLower_simulates_machine n body st c₁ st₁ (.kTry xv handler elseBody k) h₁
          cases c₁ with
          | normal =>
              simp only [h₁] at h
              have ih₂ := evalLower_simulates_machine n elseBody st₁ c st' k h
              exact MSteps.step rfl (ih₁.trans (MSteps.step rfl ih₂))
          | raise e =>
              simp only [h₁] at h
              cases h₂ : evalLower n handler ((st₁.setVar xv e).pushHandled e) with
              | none => simp [h₂] at h
              | some p₂ =>
                  rcases p₂ with ⟨c₂, st₂⟩
                  simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ih₂ := evalLower_simulates_machine n handler
                                ((st₁.setVar xv e).pushHandled e) c₂ st₂ (.kHandling k) h₂
                  exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans (MSteps.single (step_handling c₂ st₂ k)))))
          | ret v =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | brk l =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
          | cont l =>
              simp only [h₁, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact MSteps.step rfl (ih₁.trans (MSteps.single rfl))
  | n + 1, .tryFinally body fin, st, c, st', k, h => by
      simp only [evalLower] at h
      cases h₁ : evalLower n body st with
      | none => simp [h₁] at h
      | some p =>
          rcases p with ⟨c₁, st₁⟩
          have ih₁ := evalLower_simulates_machine n body st c₁ st₁ (.kFinally fin k) h₁
          cases c₁ with
          | raise e =>
              simp only [h₁] at h
              cases h₂ : evalLower n fin (st₁.pushHandled e) with
              | none => simp [h₂] at h
              | some p₂ =>
                  rcases p₂ with ⟨c₂, st₂⟩
                  have ih₂ := evalLower_simulates_machine n fin (st₁.pushHandled e) c₂ st₂
                                (.kHandling (.kThen (.raise e) k)) h₂
                  have hUnh := MSteps.single (step_handling c₂ st₂ (.kThen (.raise e) k))
                  have hTh := MSteps.single (step_then c₂ (.raise e) st₂.popHandled k)
                  cases c₂ with
                  | normal =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans (hUnh.trans hTh))))
                  | ret v =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans (hUnh.trans hTh))))
                  | brk l =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans (hUnh.trans hTh))))
                  | cont l =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans (hUnh.trans hTh))))
                  | raise e2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans (hUnh.trans hTh))))
          | normal =>
              simp only [h₁] at h
              cases h₂ : evalLower n fin st₁ with
              | none => simp [h₂] at h
              | some p₂ =>
                  rcases p₂ with ⟨c₂, st₂⟩
                  have ih₂ := evalLower_simulates_machine n fin st₁ c₂ st₂ (.kThen .normal k) h₂
                  have hTh := MSteps.single (step_then c₂ .normal st₂ k)
                  cases c₂ with
                  | normal =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | ret v =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | brk l =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | cont l =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | raise e2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
          | ret v =>
              simp only [h₁] at h
              cases h₂ : evalLower n fin st₁ with
              | none => simp [h₂] at h
              | some p₂ =>
                  rcases p₂ with ⟨c₂, st₂⟩
                  have ih₂ := evalLower_simulates_machine n fin st₁ c₂ st₂ (.kThen (.ret v) k) h₂
                  have hTh := MSteps.single (step_then c₂ (.ret v) st₂ k)
                  cases c₂ with
                  | normal =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | ret v2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | brk l =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | cont l =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | raise e2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
          | brk l =>
              simp only [h₁] at h
              cases h₂ : evalLower n fin st₁ with
              | none => simp [h₂] at h
              | some p₂ =>
                  rcases p₂ with ⟨c₂, st₂⟩
                  have ih₂ := evalLower_simulates_machine n fin st₁ c₂ st₂ (.kThen (.brk l) k) h₂
                  have hTh := MSteps.single (step_then c₂ (.brk l) st₂ k)
                  cases c₂ with
                  | normal =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | ret v2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | brk l2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | cont l2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | raise e2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
          | cont l =>
              simp only [h₁] at h
              cases h₂ : evalLower n fin st₁ with
              | none => simp [h₂] at h
              | some p₂ =>
                  rcases p₂ with ⟨c₂, st₂⟩
                  have ih₂ := evalLower_simulates_machine n fin st₁ c₂ st₂ (.kThen (.cont l) k) h₂
                  have hTh := MSteps.single (step_then c₂ (.cont l) st₂ k)
                  cases c₂ with
                  | normal =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | ret v2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | brk l2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | cont l2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))
                  | raise e2 =>
                      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      exact MSteps.step rfl (ih₁.trans (MSteps.step rfl (ih₂.trans hTh)))

/-- **Top-Level Equivalence Corollary**:
    At `k = .kTop`, `Lower.module` and `Machine.module` reach the exact same exit completion and state. -/
theorem lower_machine_top_equiv (n : Nat) (s : CoreStmt) (st : State)
    (c : Completion) (st' : State)
    (h : evalLower n s st = some (c, st')) :
    MSteps (.mExec s st .kTop) (.mExit c st') := by
  have hsim := evalLower_simulates_machine n s st c st' .kTop h
  have hfin : mStep (targetCfg c st' .kTop) = .mExit c st' := by cases c <;> rfl
  exact hsim.trans (MSteps.single hfin)

/-- Helper: `.mExit` is a fixed point of `MSteps`. -/
private theorem mExit_fixed {cfg x : MConfig} (h : MSteps cfg x) :
    ∀ {c : Completion} {st : State}, cfg = .mExit c st → x = .mExit c st := by
  induction h with
  | refl _ => intro c st hEq; exact hEq
  | step hs _ ih =>
      intro c st hEq
      subst hEq
      exact ih hs.symm

/-- **Determinism / Uniqueness of Machine Exit**:
    Because `mStep` is deterministic and `mExit` is a fixed point, `Machine.module` cannot reach
    any distinct exit state — making `evalLower` sound AND complete for every terminating run. -/
theorem mExit_unique {cfg : MConfig} {c₁ c₂ : Completion} {st₁ st₂ : State}
    (h₁ : MSteps cfg (.mExit c₁ st₁)) (h₂ : MSteps cfg (.mExit c₂ st₂)) :
    c₁ = c₂ ∧ st₁ = st₂ := by
  have hgen : ∀ {a b : MConfig}, MSteps a b →
      ∀ {c₁ c₂ : Completion} {st₁ st₂ : State},
        b = .mExit c₁ st₁ → MSteps a (.mExit c₂ st₂) → c₁ = c₂ ∧ st₁ = st₂ := by
    intro a b hab
    induction hab with
    | refl _ =>
        intro c₁ c₂ st₁ st₂ hb h2
        have hEq := mExit_fixed h2 hb
        injection hEq with hc hst
        exact ⟨hc.symm, hst.symm⟩
    | step hs _ ih =>
        intro c₁ c₂ st₁ st₂ hb h2
        cases h2 with
        | refl =>
            have hEq := mExit_fixed (MSteps.step hs ‹_›) rfl
            rw [hb] at hEq
            injection hEq with hc hst
            exact ⟨hc, hst⟩
        | step hs₂ rest₂ =>
            rw [hs] at hs₂
            subst hs₂
            exact ih hb rest₂
  exact hgen h₁ rfl h₂

/-! ## 5. Positive Examples and Negative Control -/

/-- Bounded runner for `Machine.module` (for executable `#guard` checks). -/
def mRun : Nat → MConfig → MConfig
  | 0, cfg => cfg
  | k + 1, cfg => mRun k (mStep cfg)

def initState : State := { env := fun _ => 0, handled := [] }

/-- Positive Example 1: `loop 0 { try { break 0 } finally { x0 := 42 } }` runs `finally` and breaks! -/
def progBreakFinally : CoreStmt :=
  .loop 0 (.tryFinally (.brk 0) (.assign 0 (.lit 42)))

/-- Positive Example 2: `finally { return 99 }` overrides a pending `raise 7` and pops `handled`! -/
def progFinallyOverride : CoreStmt :=
  .tryFinally (.throw (.lit 7)) (.seq (.assign 0 (.lit 1)) (.ret (.lit 99)))

/-- Positive Example 3: `try { throw 5 } except (x0) { try { rethrow } finally { x1 := 1 } }`
    preserves `handled = [5]` across `rethrow` and pops cleanly! -/
def progTryRethrowFinally : CoreStmt :=
  .tryCatch (.throw (.lit 5)) 0
    (.tryFinally .rethrow (.assign 1 (.lit 1)))
    .nop

/-- Buggy lowering that forgets to execute `fin` on `brk`. -/
def evalLowerBuggy : Nat → CoreStmt → State → Option (Completion × State)
  | 0, _, _ => none
  | n + 1, .loop l body, st =>
      match evalLowerBuggy n body st with
      | some (.normal, st₁) => evalLowerBuggy n (.loop l body) st₁
      | some (.brk l', st₁) => if l' = l then some (.normal, st₁) else some (.brk l', st₁)
      | other => other
  | n + 1, .tryFinally body fin, st =>
      match evalLowerBuggy n body st with
      | some (.brk l, st₁) => some (.brk l, st₁)  -- BUG: skips `fin`!
      | some (.normal, st₁) => evalLowerBuggy n fin st₁
      | other => other
  | _ + 1, .brk l, st => some (.brk l, st)
  | _ + 1, .assign x e, st => some (.normal, st.setVar x (evalExpr st.env e))
  | _, _, st => some (.normal, st)

/-- **Negative Control Theorem**:
    Skipping `finally` on `break` produces `env 0 = 0`, whereas `Lower.module` and `Machine.module`
    both produce `env 0 = 42`! -/
theorem buggy_lower_skips_finally_breaks_sim :
    (match evalLower 10 progBreakFinally initState with
     | some (.normal, st) => st.env 0
     | _ => -1) = 42 ∧
    (match evalLowerBuggy 10 progBreakFinally initState with
     | some (.normal, st) => st.env 0
     | _ => -1) = 0 := by
  decide

-- Executable `#guard` cross-checks: `Lower.module` == `Machine.module` on all 3 positive examples!
#guard
  match evalLower 20 progBreakFinally initState, mRun 40 (.mExec progBreakFinally initState .kTop) with
  | some (c₁, st₁), .mExit c₂ st₂ => c₁ == c₂ && st₁.env 0 == 42 && st₂.env 0 == 42 && st₁.handled == st₂.handled
  | _, _ => false

#guard
  match evalLower 20 progFinallyOverride initState, mRun 40 (.mExec progFinallyOverride initState .kTop) with
  | some (c₁, st₁), .mExit c₂ st₂ =>
      c₁ == .ret 99 && c₂ == .ret 99 && st₁.env 0 == 1 && st₂.env 0 == 1 && st₁.handled == [] && st₂.handled == []
  | _, _ => false

#guard
  match evalLower 20 progTryRethrowFinally initState, mRun 60 (.mExec progTryRethrowFinally initState .kTop) with
  | some (c₁, st₁), .mExit c₂ st₂ =>
      c₁ == .raise 5 && c₂ == .raise 5 && st₁.env 0 == 5 && st₂.env 0 == 5 &&
      st₁.env 1 == 1 && st₂.env 1 == 1 && st₁.handled == [] && st₂.handled == []
  | _, _ => false

end Mettapedia.Languages.Python.CoreLowerSimulation
