module

public import Mettapedia.Languages.MeTTa.Relay.ClauseArticle
public import Mettapedia.Logic.SaturatedModels.FiniteBijectivityCalculus

/-!
# Verified Reflected Finite-Impossibility Kernel Checker (`FiniteObstructionKernel`)

Provides a **fully computable, zero-trust reflected Lean 4 checker** `refutesFinite`
directly bound to `ClauseArticle.decode` on the **original** first-order clauses `(d, cs)`,
eliminating all status-only ATP dependencies:

1. **Original Input Binding**: Accepts `(d : Alphabet, cs : Inputs)` (the raw original
   clauses, never pre-strengthened inputs) and decodes via `ClauseArticle.decode d cs`.
2. **Checked Finite-Carrier Inference Steps (`FiniteStep`)**:
   - `fo (inst : Addressed.Instruction)`: full addressed superposition / resolution /
     factoring / equality-resolution / equality-factoring (`ClauseReplay.execute`),
   - `inst (srcIdx : ℕ) (sub : List (ℕ × Expr))`: explicit substitution instance,
   - `rotate`: finite-carrier rotation `F(G(x)) = x ⟹ G(F(x)) = x`,
   - `cancelLeft`: finite-carrier left-cancellation `F(G(x)) = x ⟹ (F(u) ≠ F(v) ∨ u = v)`,
   - `uniqueRightInv`: finite-carrier unique right-inverse `F(G(x)) = x ⟹ G(x) = G'(x)`,
   - `rotateImage`: subset-image finite rotation with checked domain closure (`F = envF(H), G = envG(H)`),
   - `binarySwapFiber`: double-counting fiber injectivity on `D × D` (`finite_binary_swap_fiber_injOn`),
   - `introInjectiveInverse`: **conservative fresh unary inverse introduction** — checks strict
     signature freshness of `invName` wrt `d`, verifies injectivity of `S = L[x₀ ← y₀]` on finite `D`,
     extends the alphabet `d` conservatively to `d' = d ++ [(invName, 1)]`, lifts existing clauses,
     and appends both two-sided inverse laws `S(invName(y)) = y` and `invName(S(y)) = y`!
3. **Kernel Soundness & Incompatibility Theorems**:
   - `refutesFinite_sound`: if `refutesFinite d cs steps = true`, then `decode d cs = some problem`
     and NO finite nonempty structure models `problem`!
   - `refutesFinite_incompatible_satisfies`: if `refutesFinite d cs steps = true`, then
     `ClauseArticle.satisfies d cs u = false` for EVERY finite `Diagram u`!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.LP.ClauseModels.Addressed
open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.SaturatedModels.FiniteBijectivity

/-! ## Section 1: Term Operations on `Term (sig d)` (`vars = ℕ`) -/

section TermOps

variable {σ : LPSignature}

/-- Decidable check whether variable `x` occurs in `t`. -/
def varInTerm [DecidableEq σ.vars] (x : σ.vars) : Term σ → Bool
  | .var y => decide (y = x)
  | .const _ => false
  | .app _ ts => (List.finRange _).any fun i => varInTerm x (ts i)

/-- Decidable check that predicate `p` holds on every variable occurring in `t`. -/
def allVarsIn (p : σ.vars → Bool) : Term σ → Bool
  | .var y => p y
  | .const _ => true
  | .app _ ts => (List.finRange _).all fun i => allVarsIn p (ts i)

theorem allVarsIn_spec [DecidableEq σ.vars] {p : σ.vars → Bool} :
    ∀ {t : Term σ}, allVarsIn p t = true → ∀ x, varInTerm x t = true → p x = true
  | .var y, h, x, hx => by
      simp only [varInTerm, decide_eq_true_eq] at hx
      subst hx; exact h
  | .const _, _, _, hx => by simp [varInTerm] at hx
  | .app _ ts, h, x, hx => by
      simp only [varInTerm, List.any_eq_true] at hx
      simp only [allVarsIn, List.all_eq_true] at h
      obtain ⟨i, _, hxi⟩ := hx
      exact allVarsIn_spec (h i (List.mem_finRange i)) x hxi

theorem realizeTerm_eq_of_agree_on_vars [DecidableEq σ.vars]
    {D : Type*} [(language σ).Structure D]
    {ρ₁ ρ₂ : σ.vars → D} :
    ∀ (t : Term σ), (∀ x, varInTerm x t = true → ρ₁ x = ρ₂ x) →
      realizeTerm ρ₁ t = realizeTerm ρ₂ t
  | .var y, h => h y (by simp [varInTerm])
  | .const _, _ => rfl
  | .app f ts, h => by
      simp only [realizeTerm]
      congr 1; funext i
      exact realizeTerm_eq_of_agree_on_vars (ts i) fun x hx =>
        h x (by simp only [varInTerm, List.any_eq_true]; exact ⟨i, List.mem_finRange i, hx⟩)

/-- Single-variable substitution `t[x ← s]`. -/
def substOne [DecidableEq σ.vars] (x : σ.vars) (s : Term σ) : Subst σ :=
  fun y => if y = x then s else .var y

/-- Decidable structural equality on `Term σ` (fast in kernel reduction). -/
def termEq [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    Term σ → Term σ → Bool
  | .var x, .var y => decide (x = y)
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app f₁ ts₁, .app f₂ ts₂ =>
      if h : f₁ = f₂ then
        (List.finRange _).all fun i => termEq (ts₁ i) (ts₂ (h ▸ i))
      else false
  | _, _ => false

theorem termEq_iff [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    ∀ {s t : Term σ}, termEq s t = true ↔ s = t
  | .var x, .var y => by simp [termEq]
  | .const c₁, .const c₂ => by simp [termEq]
  | .app f₁ ts₁, .app f₂ ts₂ => by
      constructor
      · intro h
        unfold termEq at h
        split at h
        next hf =>
          subst hf
          simp only [List.all_eq_true] at h
          congr 1; funext i
          exact (termEq_iff (s := ts₁ i) (t := ts₂ i)).mp (h i (List.mem_finRange i))
        next => cases h
      · intro h
        cases h
        simp only [termEq, ↓reduceDIte, List.all_eq_true]
        intro i _
        exact (termEq_iff (s := ts₁ i) (t := ts₁ i)).mpr rfl
  | .var _, .const _ | .var _, .app _ _ | .const _, .var _ | .const _, .app _ _
  | .app _ _, .var _ | .app _ _, .const _ => by simp [termEq]

theorem realizeTerm_substOne [DecidableEq σ.vars] {D : Type*} [(language σ).Structure D]
    (ρ : σ.vars → D) (x : σ.vars) (s t : Term σ) :
    realizeTerm ρ ((substOne x s).applyTerm t) =
      realizeTerm (Function.update ρ x (realizeTerm ρ s)) t := by
  rw [realizeTerm_applyTerm]
  refine realizeTerm_eq_of_agree_on_vars t fun y _ => ?_
  by_cases hy : y = x
  · subst hy; simp [substOne, Function.update_self]
  · simp [substOne, hy, realizeTerm]

/-- Finite association-list substitution on `Term σ`. -/
def assocSubst [DecidableEq σ.vars] (sub : List (σ.vars × Term σ)) : Subst σ :=
  fun y => match sub.find? (fun p => decide (p.1 = y)) with
    | some p => p.2
    | none => .var y

/-- Lookup a variable in a finite renaming list. -/
def renLookup [DecidableEq σ.vars] (ren : List (σ.vars × σ.vars)) (y : σ.vars) : σ.vars :=
  match ren.find? (fun p => decide (p.1 = y)) with
  | some p => p.2
  | none => y

/-- Finite variable-renaming substitution on `Term σ`. -/
def renSubst [DecidableEq σ.vars] (ren : List (σ.vars × σ.vars)) : Subst σ :=
  fun y => .var (renLookup ren y)

/-- Check that `ren` fixes every variable occurring in `t`. -/
def renFixesTerm [DecidableEq σ.vars] (ren : List (σ.vars × σ.vars)) : Term σ → Bool
  | .var y => decide (renLookup ren y = y)
  | .const _ => true
  | .app _ ts => (List.finRange _).all fun i => renFixesTerm ren (ts i)

theorem renLookup_eq_of_renFixesTerm [DecidableEq σ.vars] {ren : List (σ.vars × σ.vars)} :
    ∀ {t : Term σ}, renFixesTerm ren t = true → ∀ y, varInTerm y t = true → renLookup ren y = y
  | .var v, h, y, hy => by
      simp only [varInTerm, decide_eq_true_eq] at hy
      subst hy; exact of_decide_eq_true h
  | .const _, _, _, hy => by simp [varInTerm] at hy
  | .app _ ts, h, y, hy => by
      simp only [varInTerm, List.any_eq_true] at hy
      simp only [renFixesTerm, List.all_eq_true] at h
      obtain ⟨i, _, hyi⟩ := hy
      exact renLookup_eq_of_renFixesTerm (h i (List.mem_finRange i)) y hyi

theorem applyTerm_ren_eq_self [DecidableEq σ.vars] (ren : List (σ.vars × σ.vars)) :
    ∀ t : Term σ, renFixesTerm ren t = true → (renSubst ren).applyTerm t = t
  | .var y, h => by
      simp only [Subst.applyTerm, renSubst, of_decide_eq_true h]
  | .const _, _ => rfl
  | .app f ts, h => by
      simp only [Subst.applyTerm]
      congr 1; funext i
      simp only [renFixesTerm, List.all_eq_true] at h
      exact applyTerm_ren_eq_self ren (ts i) (h i (List.mem_finRange i))

/-- Decidable check that every variable occurring in `t` equals `y0`. -/
def onlyVar [DecidableEq σ.vars] (y0 : σ.vars) : Term σ → Bool
  | .var y => decide (y = y0)
  | .const _ => true
  | .app _ ts => (List.finRange _).all fun i => onlyVar y0 (ts i)

theorem realizeTerm_eq_of_onlyVar [DecidableEq σ.vars] {D : Type*} [(language σ).Structure D]
    {y0 : σ.vars} {t : Term σ} (honly : onlyVar y0 t = true)
    {ρ₁ ρ₂ : σ.vars → D} (hy : ρ₁ y0 = ρ₂ y0) :
    realizeTerm ρ₁ t = realizeTerm ρ₂ t := by
  refine realizeTerm_eq_of_agree_on_vars t fun x hx => ?_
  have hxeq : x = y0 := by
    induction t with
    | var y =>
        simp only [varInTerm, decide_eq_true_eq] at hx
        simp only [onlyVar, decide_eq_true_eq] at honly
        exact hx.symm.trans honly
    | const _ => simp [varInTerm] at hx
    | app f ts ih =>
        simp only [varInTerm, List.any_eq_true] at hx
        simp only [onlyVar, List.all_eq_true] at honly
        obtain ⟨i, _, hxi⟩ := hx
        exact ih i (honly i (List.mem_finRange i)) hxi
  exact hxeq ▸ hy

end TermOps

/-! ## Section 2: Decoding Open Expressions & Extracting Unit Equations -/

-- Decode an `Expr` over `d` without restricting slot indices (all `ℕ` slots are valid in `sig d`).
mutual
def decodeOpenTerm (d : Alphabet) : Expr → Option (Term (sig d))
  | .slot i => some (.var i)
  | .node f [] => do
      let i ← d.constants.findFinIdx? fun p => p.1 == f
      return .const i
  | .node f args => do
      let i ← d.functions.findFinIdx? fun p => p.1 == f
      let ts ← decodeOpenTerms d args
      return .app i (← vector _ ts)

def decodeOpenTerms (d : Alphabet) : List Expr → Option (List (Term (sig d)))
  | [] => some []
  | x :: xs => do return (← decodeOpenTerm d x) :: (← decodeOpenTerms d xs)
end

/-- Extract the positive unit equation `(lhs, rhs)` at index `srcIdx` of `stock` (flipping if `flip = true`). -/
def getUnitEq {σ : LPSignature} (stock : Problem σ) (srcIdx : ℕ) (flip : Bool) :
    Option (Term σ × Term σ) :=
  match stock[srcIdx]? with
  | some [.pos (.inr (l, r))] => some (if flip then (r, l) else (l, r))
  | _ => none

theorem getUnitEq_sound {σ : LPSignature} {D : Type*} [(language σ).Structure D]
    {stock : Problem σ} (hmod : Models stock D)
    {srcIdx : ℕ} {flip : Bool} {l r : Term σ}
    (hget : getUnitEq stock srcIdx flip = some (l, r)) :
    ∀ ρ : σ.vars → D, realizeTerm ρ l = realizeTerm ρ r := by
  unfold getUnitEq at hget
  split at hget
  next a b hrow =>
    have hmem : [.pos (.inr (a, b))] ∈ stock := List.mem_of_getElem? hrow
    intro ρ
    obtain ⟨l0, hl0, htrue⟩ := hmod _ hmem ρ
    simp only [List.mem_singleton] at hl0; subst hl0
    have hab : realizeTerm ρ a = realizeTerm ρ b := htrue
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hget
    · obtain ⟨rfl, rfl⟩ := hget; exact hab
    · obtain ⟨rfl, rfl⟩ := hget; exact hab.symm
  next => cases hget

/-! ## Section 3: Conservative Fresh Unary Function Extension on `Alphabet` -/

/-- Check whether `invName` is strictly fresh wrt the entire alphabet `d` (and not `"eq"`). -/
def isFreshOpName (d : Alphabet) (invName : String) : Bool :=
  !d.ops.any (fun p => p.1 == invName) &&
  !d.tests.any (fun p => p.1 == invName) &&
  invName != "eq"

/-- Extend `d` by appending one fresh unary function `(invName, 1)` at the end of `d.ops`. -/
def extendUnary (d : Alphabet) (invName : String) : Alphabet :=
  ⟨d.ops ++ [(invName, 1)], d.tests⟩

theorem extendUnary_constants (d : Alphabet) (invName : String) :
    (extendUnary d invName).constants = d.constants := by
  simp [extendUnary, Alphabet.constants, List.filter_append]

theorem extendUnary_functions (d : Alphabet) (invName : String) :
    (extendUnary d invName).functions = d.functions ++ [(invName, 1)] := by
  simp [extendUnary, Alphabet.functions, List.filter_append]

theorem extendUnary_functions_length (d : Alphabet) (invName : String) :
    (extendUnary d invName).functions.length = d.functions.length + 1 := by
  rw [extendUnary_functions, List.length_append, List.length_singleton]

theorem extendUnary_functionArity_old (d : Alphabet) (invName : String)
    (i : Fin d.functions.length) :
    (sig (extendUnary d invName)).functionArity
        ⟨i.1, by rw [extendUnary_functions_length]; omega⟩ =
      (sig d).functionArity i := by
  simp only [extendUnary_functions, List.get_eq_getElem]
  rw [List.getElem_append_left i.2]

theorem extendUnary_functionArity_new (d : Alphabet) (invName : String) :
    (sig (extendUnary d invName)).functionArity
        ⟨d.functions.length, by rw [extendUnary_functions_length]; omega⟩ = 1 := by
  simp only [extendUnary_functions, List.get_eq_getElem]
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

/-- The index of the newly added unary function `invName` in `sig (extendUnary d invName)`. -/
def newUnaryFn (d : Alphabet) (invName : String) : (sig (extendUnary d invName)).functionSymbols :=
  ⟨d.functions.length, by rw [extendUnary_functions_length]; omega⟩

/-- Lift a term from `sig d` into `sig (extendUnary d invName)`. -/
def liftTerm (d : Alphabet) (invName : String) : Term (sig d) → Term (sig (extendUnary d invName))
  | .var x => .var x
  | .const c => .const (Fin.cast (congrArg List.length (extendUnary_constants d invName).symm) c)
  | .app f ts =>
      let f' : (sig (extendUnary d invName)).functionSymbols :=
        ⟨f.1, by rw [extendUnary_functions_length]; omega⟩
      .app f' (fun i => liftTerm d invName (ts (Fin.cast (extendUnary_functionArity_old d invName f) i)))

def liftAtom (d : Alphabet) (invName : String) (a : Atom (sig d)) : Atom (sig (extendUnary d invName)) :=
  ⟨a.symbol, fun i => liftTerm d invName (a.args i)⟩

def liftTest (d : Alphabet) (invName : String) : Test (sig d) → Test (sig (extendUnary d invName))
  | .inl a => .inl (liftAtom d invName a)
  | .inr (s, t) => .inr (liftTerm d invName s, liftTerm d invName t)

def liftSigned (d : Alphabet) (invName : String) : Signed (sig d) → Signed (sig (extendUnary d invName))
  | .pos p => .pos (liftTest d invName p)
  | .neg p => .neg (liftTest d invName p)

def liftRow (d : Alphabet) (invName : String) (r : Row (sig d)) : Row (sig (extendUnary d invName)) :=
  r.map (liftSigned d invName)

def liftProblem (d : Alphabet) (invName : String) (p : Problem (sig d)) : Problem (sig (extendUnary d invName)) :=
  p.map (liftRow d invName)

/-- Extend any `(language (sig d)).Structure D` to `(language (sig (extendUnary d invName))).Structure D`
    by interpreting the fresh unary symbol `invName` as `g : D → D` while leaving EVERY existing
    constant, function, and predicate interpretation untouched! -/
@[instance_reducible]
def extendStructure (d : Alphabet) (invName : String) {D : Type*}
    (s : (language (sig d)).Structure D) (g : D → D) :
    (language (sig (extendUnary d invName))).Structure D where
  funMap
    | .constant c, _ =>
        let c0 : (sig d).constants := Fin.cast (congrArg List.length (extendUnary_constants d invName)) c
        s.funMap (FunctionSymbol.constant (σ := sig d) c0) Fin.elim0
    | .function f, vs =>
        if h : f.1 < d.functions.length then
          let f0 : (sig d).functionSymbols := ⟨f.1, h⟩
          have har : (sig (extendUnary d invName)).functionArity f = (sig d).functionArity f0 :=
            extendUnary_functionArity_old d invName f0
          s.funMap (FunctionSymbol.function (σ := sig d) f0) (fun i => vs (Fin.cast har.symm i))
        else
          have hfeq : f = newUnaryFn d invName := by
            have hlt : f.1 < d.functions.length + 1 := by
              simpa only [extendUnary_functions_length] using f.2
            apply Fin.ext
            change f.1 = d.functions.length
            omega
          have har1 : (sig (extendUnary d invName)).functionArity f = 1 := by
            rw [hfeq]; exact extendUnary_functionArity_new d invName
          g (vs (Fin.cast har1.symm 0))
  RelMap
    | .relation r, vs =>
        let r0 : (sig d).relationSymbols := r
        s.RelMap (RelationSymbol.relation (σ := sig d) r0) vs

theorem realizeTerm_liftTerm (d : Alphabet) (invName : String) {D : Type*}
    (s : (language (sig d)).Structure D) (g : D → D) (ρ : ℕ → D) :
    ∀ t : Term (sig d),
      @realizeTerm (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ
          (liftTerm d invName t) =
        @realizeTerm (sig d) D s ρ t
  | .var _ => rfl
  | .const c => by
      change s.funMap (FunctionSymbol.constant (σ := sig d)
          (Fin.cast (congrArg List.length (extendUnary_constants d invName))
            (Fin.cast (congrArg List.length (extendUnary_constants d invName)).symm c))) Fin.elim0 =
        s.funMap (FunctionSymbol.constant (σ := sig d) c) Fin.elim0
      have hc : Fin.cast (congrArg List.length (extendUnary_constants d invName))
          (Fin.cast (congrArg List.length (extendUnary_constants d invName)).symm c) = c :=
        Fin.ext rfl
      rw [hc]
  | .app f ts => by
      change (if h : f.1 < d.functions.length then
        s.funMap (FunctionSymbol.function (σ := sig d) ⟨f.1, h⟩)
          (fun i => @realizeTerm (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ
            (liftTerm d invName (ts (Fin.cast (extendUnary_functionArity_old d invName f)
              (Fin.cast (extendUnary_functionArity_old d invName ⟨f.1, h⟩).symm i)))))
        else _) =
        s.funMap (FunctionSymbol.function (σ := sig d) f)
          (fun i => @realizeTerm (sig d) D s ρ (ts i))
      simp only [f.2, ↓reduceDIte]
      have harg : (fun i => @realizeTerm (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ
          (liftTerm d invName (ts (Fin.cast (extendUnary_functionArity_old d invName f)
            (Fin.cast (extendUnary_functionArity_old d invName f).symm i))))) =
          (fun i => @realizeTerm (sig d) D s ρ (ts i)) := by
        funext i
        have hcast : Fin.cast (extendUnary_functionArity_old d invName f)
            (Fin.cast (extendUnary_functionArity_old d invName f).symm i) = i := Fin.ext rfl
        rw [hcast]
        exact realizeTerm_liftTerm d invName s g ρ (ts i)
      exact congrArg (s.funMap (FunctionSymbol.function (σ := sig d) f)) harg

theorem models_liftProblem (d : Alphabet) (invName : String) {D : Type*}
    (s : (language (sig d)).Structure D) (g : D → D) (p : Problem (sig d))
    (hmod : @Models (sig d) p D s) :
    @Models (sig (extendUnary d invName)) (liftProblem d invName p) D
      (extendStructure d invName s g) := by
  intro row hrow ρ
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨l0, hl0, htrue⟩ := hmod r0 hr0 ρ
  refine ⟨liftSigned d invName l0, List.mem_map.mpr ⟨l0, hl0, rfl⟩, ?_⟩
  have htest : ∀ t : Test (sig d),
      @Holds (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ
          (liftTest d invName t) ↔
        @Holds (sig d) D s ρ t := by
    intro t
    cases t with
    | inl a =>
        change s.RelMap (RelationSymbol.relation (σ := sig d) a.symbol)
            (fun i => @realizeTerm (sig (extendUnary d invName)) D
              (extendStructure d invName s g) ρ (liftTerm d invName (a.args i))) ↔
          s.RelMap (RelationSymbol.relation (σ := sig d) a.symbol)
            (fun i => @realizeTerm (sig d) D s ρ (a.args i))
        have heq : (fun i => @realizeTerm (sig (extendUnary d invName)) D
            (extendStructure d invName s g) ρ (liftTerm d invName (a.args i))) =
            (fun i => @realizeTerm (sig d) D s ρ (a.args i)) :=
          funext fun i => realizeTerm_liftTerm d invName s g ρ (a.args i)
        rw [heq]
    | inr eq =>
        rcases eq with ⟨a, b⟩
        simp only [liftTest, Holds, realizeTerm_liftTerm]
  cases l0 with
  | pos t => exact (htest t).mpr htrue
  | neg t => exact mt (htest t).mp htrue

/-- Apply the newly introduced unary function `newUnaryFn` to a single argument `u`. -/
def appNewUnary (d : Alphabet) (invName : String) (u : Term (sig (extendUnary d invName))) :
    Term (sig (extendUnary d invName)) :=
  .app (newUnaryFn d invName) (fun _ => u)

theorem realizeTerm_appNewUnary (d : Alphabet) (invName : String) {D : Type*}
    (s : (language (sig d)).Structure D) (g : D → D) (ρ : ℕ → D)
    (u : Term (sig (extendUnary d invName))) :
    @realizeTerm (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ
        (appNewUnary d invName u) =
      g (@realizeTerm (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ u) := by
  change (if h : d.functions.length < d.functions.length then _ else
      g (@realizeTerm (sig (extendUnary d invName)) D (extendStructure d invName s g) ρ u)) = _
  simp only [Nat.lt_irrefl, ↓reduceDIte]

/-! ## Section 4: The Unified Reflected Checker (`FiniteStep`, `runFiniteSteps`, `refutesFinite`) -/

/-- One checked proof step in the finite-carrier + superposition refutation calculus. -/
inductive FiniteStep where
  /-- Standard first-order addressed superposition / resolution / factoring / equality-resolution step. -/
  | fo (inst : Addressed.Instruction)
  /-- Explicit substitution instance of clause `srcIdx`. -/
  | inst (srcIdx : ℕ) (sub : List (ℕ × Expr))
  /-- Finite rotation: from `F[x0 ← G] = x0`, derive `G[x0 ← F] = x0`. -/
  | rotate (srcIdx : ℕ) (flip : Bool) (x0 : ℕ) (F G : Expr)
  /-- Finite left-cancellation: from `F[x0 ← G] = x0`, derive `F[x0 ← u] ≠ F[x0 ← v] ∨ u = v`. -/
  | cancelLeft (srcIdx : ℕ) (flip : Bool) (x0 uVar vVar : ℕ) (F G : Expr)
  /-- Finite unique right-inverse: from `F[x0 ← G] = x0` and `ren` fixing `vars(F)`, derive `G = ren(G)`. -/
  | uniqueRightInv (srcIdx : ℕ) (flip : Bool) (x0 : ℕ) (F G : Expr) (ren : List (ℕ × ℕ))
  /-- Subset-image finite rotation (`rotateOnImage`) with checked domain closure. -/
  | rotateImage (srcIdx : ℕ) (flip : Bool) (x0 : ℕ) (F G H : Expr) (envF envG : List (ℕ × Expr))
  /-- Double-counting fiber injectivity (`binarySwapFiberInjective`). -/
  | binarySwapFiber (srcIdx : ℕ) (flip : Bool) (x0 y0 z0 y1Var y2Var : ℕ) (L G f : Expr)
  /-- Conservative fresh unary inverse introduction (`finite_diagonal_inverse`):
      verifies strict freshness of `invName` wrt `d`, verifies injectivity of `S = L[x0 ← y0]` on
      finite `D`, extends `d` to `extendUnary d invName`, lifts clauses, and appends BOTH
      `S[y0 ← invName(y0)] = y0` and `invName(S) = y0`! -/
  | introInjectiveInverse (srcIdx : ℕ) (flip : Bool) (x0 y0 w0 : ℕ)
      (L G Gbody : Expr) (invName : String)

/-- Structural list decoder for substitution pairs `(var, Expr)` — fast in kernel reduction. -/
def decodePairs (d : Alphabet) : List (ℕ × Expr) → Option (List (ℕ × Term (sig d)))
  | [] => some []
  | (v, e) :: rest =>
      match decodeOpenTerm d e, decodePairs d rest with
      | some t, some ps => some ((v, t) :: ps)
      | _, _ => none

/-- Execute any signature-preserving `FiniteStep` on `(d, stock)`, returning the single newly
    derived clause `c_new` (or `none` if any syntactic/scope/unification guard fails).
    Written with direct `match` / `if` and no dependent state wrapper for fast kernel reduction. -/
def execSameSig (d : Alphabet) (stock : Problem (sig d)) : FiniteStep → Option (Row (sig d))
  | .fo instruction =>
      match Addressed.execute stock (fresh d false) (fresh d true) instruction with
      | some ⟨next, _⟩ => some next
      | none => none
  | .inst srcIdx sub =>
      match stock[srcIdx]?, decodePairs d sub with
      | some row, some pairs =>
          let θ : Subst (sig d) := assocSubst (σ := sig d) pairs
          some (row.map (ClauseModels.inst θ))
      | _, _ => none
  | .rotate srcIdx flip x0 Fe Ge =>
      match getUnitEq stock srcIdx flip, decodeOpenTerm d Fe, decodeOpenTerm d Ge with
      | some (lhs, rhs), some F, some G =>
          if termEq ((substOne (σ := sig d) x0 G).applyTerm F) lhs && termEq rhs (.var x0) then
            some [.pos (.inr ((substOne (σ := sig d) x0 F).applyTerm G, .var x0))]
          else none
      | _, _, _ => none
  | .cancelLeft srcIdx flip x0 uVar vVar Fe Ge =>
      match getUnitEq stock srcIdx flip, decodeOpenTerm d Fe, decodeOpenTerm d Ge with
      | some (lhs, rhs), some F, some G =>
          if termEq ((substOne (σ := sig d) x0 G).applyTerm F) lhs && termEq rhs (.var x0) &&
             decide (uVar ≠ vVar) &&
             (decide (uVar = x0) || !varInTerm (σ := sig d) uVar F) &&
             (decide (vVar = x0) || !varInTerm (σ := sig d) vVar F) then
            let Fu := (substOne (σ := sig d) x0 (.var uVar)).applyTerm F
            let Fv := (substOne (σ := sig d) x0 (.var vVar)).applyTerm F
            some [.neg (.inr (Fu, Fv)), .pos (.inr (.var uVar, .var vVar))]
          else none
      | _, _, _ => none
  | .uniqueRightInv srcIdx flip x0 Fe Ge ren =>
      match getUnitEq stock srcIdx flip, decodeOpenTerm d Fe, decodeOpenTerm d Ge with
      | some (lhs, rhs), some F, some G =>
          if termEq ((substOne (σ := sig d) x0 G).applyTerm F) lhs && termEq rhs (.var x0) &&
             renFixesTerm (σ := sig d) ren F && decide (renLookup (σ := sig d) ren x0 = x0) then
            let G' := (renSubst (σ := sig d) ren).applyTerm G
            some [.pos (.inr (G, G'))]
          else none
      | _, _, _ => none
  | .rotateImage srcIdx flip x0 Fe Ge He envFe envGe =>
      match getUnitEq stock srcIdx flip, decodeOpenTerm d Fe, decodeOpenTerm d Ge,
            decodeOpenTerm d He, decodePairs d envFe, decodePairs d envGe with
      | some (lhs, rhs), some F, some G, some H, some pF, some pG =>
          let fgh := (substOne (σ := sig d) x0 ((substOne (σ := sig d) x0 H).applyTerm G)).applyTerm F
          if allVarsIn (σ := sig d) (fun v => decide (v = x0) || !varInTerm (σ := sig d) v H) F &&
             allVarsIn (σ := sig d) (fun v => decide (v = x0) || !varInTerm (σ := sig d) v H) G &&
             termEq ((assocSubst (σ := sig d) pF).applyTerm H) F &&
             termEq ((assocSubst (σ := sig d) pG).applyTerm H) G &&
             termEq fgh lhs && termEq rhs H then
            let gfh := (substOne (σ := sig d) x0 ((substOne (σ := sig d) x0 H).applyTerm F)).applyTerm G
            some [.pos (.inr (gfh, H))]
          else none
      | _, _, _, _, _, _ => none
  | .binarySwapFiber srcIdx flip x0 y0 z0 y1Var y2Var Le Ge fe =>
      match getUnitEq stock srcIdx flip, decodeOpenTerm d Le, decodeOpenTerm d Ge, decodeOpenTerm d fe with
      | some (lhs, rhs), some L, some G, some f =>
          if decide (x0 ≠ y0) && decide (z0 ≠ x0) && decide (z0 ≠ y0) &&
             !varInTerm (σ := sig d) y0 f &&
             termEq ((substOne (σ := sig d) z0 L).applyTerm f) G &&
             termEq ((substOne (σ := sig d) x0 G).applyTerm L) lhs && termEq rhs (.var x0) then
            let L1 := (substOne (σ := sig d) y0 (.var y1Var)).applyTerm L
            let L2 := (substOne (σ := sig d) y0 (.var y2Var)).applyTerm L
            let f1 := (substOne (σ := sig d) z0 L1).applyTerm f
            let f2 := (substOne (σ := sig d) z0 L2).applyTerm f
            some [.neg (.inr (f1, f2)), .pos (.inr (L1, L2))]
          else none
      | _, _, _, _ => none
  | .introInjectiveInverse _ _ _ _ _ _ _ _ _ => none

/-- Execute a conservative fresh unary inverse extension `introInjectiveInverse` on `(d, stock)`,
    returning the lifted clause set + two-sided inverse laws over `extendUnary d invName`. -/
def execIntroInv (d : Alphabet) (stock : Problem (sig d))
    (srcIdx : ℕ) (flip : Bool) (x0 y0 w0 : ℕ) (Le Ge Gbodye : Expr) (invName : String) :
    Option (Problem (sig (extendUnary d invName))) :=
  if isFreshOpName d invName then
    match getUnitEq stock srcIdx flip, decodeOpenTerm d Le, decodeOpenTerm d Ge, decodeOpenTerm d Gbodye with
    | some (lhs, rhs), some L, some G, some Gbody =>
        let S : Term (sig d) := (substOne (σ := sig d) x0 (.var y0)).applyTerm L
        if decide (x0 ≠ y0) && decide (w0 ≠ y0) && decide (w0 ≠ x0) &&
           onlyVar (σ := sig d) y0 S && !varInTerm (σ := sig d) y0 Gbody &&
           termEq ((substOne (σ := sig d) w0 S).applyTerm Gbody) G &&
           termEq ((substOne (σ := sig d) x0 G).applyTerm L) lhs && termEq rhs (.var x0) then
          let d' := extendUnary d invName
          let stock' := liftProblem d invName stock
          let S' := liftTerm d invName S
          let invVar := appNewUnary d invName (.var y0)
          let lawR : Row (sig d') := [.pos (.inr ((substOne (σ := sig d') y0 invVar).applyTerm S', .var y0))]
          let lawL : Row (sig d') := [.pos (.inr (appNewUnary d invName S', .var y0))]
          some (stock' ++ [lawR, lawL])
        else none
    | _, _, _, _ => none
  else none

/-- Run a sequence of `FiniteStep`s directly over `(d, stock)` and return `true` iff every step
    succeeds and the empty clause `[]` is derived! -/
def runFiniteSteps : (d : Alphabet) → Problem (sig d) → List FiniteStep → Bool
  | _, stock, [] => stock.any List.isEmpty
  | d, stock, .introInjectiveInverse srcIdx flip x0 y0 w0 Le Ge Gbodye invName :: rest =>
      match execIntroInv d stock srcIdx flip x0 y0 w0 Le Ge Gbodye invName with
      | some stock' => runFiniteSteps (extendUnary d invName) stock' rest
      | none => false
  | d, stock, step :: rest =>
      match execSameSig d stock step with
      | some c_new => runFiniteSteps d (stock ++ [c_new]) rest
      | none => false

/-- **Top-Level Zero-Trust Reflected Finite-Impossibility Checker**:
    Decodes `(d, cs)` directly via `ClauseArticle.decode`, replays `steps`, and succeeds iff
    the empty clause `[]` is derived! -/
def refutesFinite (d : Alphabet) (cs : Inputs) (steps : List FiniteStep) : Bool :=
  match decode d cs with
  | none => false
  | some problem => runFiniteSteps d problem steps

/-! ## Section 5: Kernel Soundness Proofs -/

/-- Soundness of every signature-preserving step in `execSameSig` on EVERY finite nonempty `D`. -/
theorem execSameSig_valid {d : Alphabet} {stock : Problem (sig d)} {step : FiniteStep} {c_new : Row (sig d)}
    (hexec : execSameSig d stock step = some c_new) :
    ∀ (D : Type*) [Finite D] [Nonempty D]
      (s : (language (sig d)).Structure D),
      @Models (sig d) stock D s →
      ∀ ρ : ℕ → D, ∃ l ∈ c_new, @TrueAt (sig d) D s ρ l := by
  intro D hFin hNE s hmod
  cases step with
  | fo instruction =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next next hline _ =>
        cases hexec
        intro ρ; exact ClauseModels.Line.sound (D := D) hline hmod ρ
      next => cases hexec
  | inst srcIdx sub =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next row pairs hrow _ =>
        cases hexec
        have hmem : row ∈ stock := List.mem_of_getElem? hrow
        intro ρ
        exact (ClauseModels.map_iff (σ := sig d) (D := D) ρ (assocSubst (σ := sig d) pairs) row).mpr
          (hmod row hmem (fun x => @realizeTerm (sig d) D s ρ (assocSubst (σ := sig d) pairs x)))
      next => cases hexec
  | rotate srcIdx flip x0 Fe Ge =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next lhs rhs F G hget _ _ =>
        split at hexec
        next hcond =>
          cases hexec
          simp only [Bool.and_eq_true, termEq_iff] at hcond
          obtain ⟨hFG, hrhs⟩ := hcond
          have hax := getUnitEq_sound hmod hget
          intro ρ; refine ⟨_, List.mem_cons_self, ?_⟩
          change @realizeTerm (sig d) D s ρ ((substOne (σ := sig d) x0 F).applyTerm G) = ρ x0
          let fD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) F
          let gD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) G
          have hcomp : ∀ a : D, fD (gD a) = a := by
            intro a
            have h1 := hax (Function.update ρ x0 a)
            rw [← hFG, hrhs] at h1
            rw [realizeTerm_substOne (σ := sig d)] at h1
            simpa only [fD, gD, Function.update_idem, realizeTerm, Function.update_self] using h1
          have hrot : gD (fD (ρ x0)) = ρ x0 :=
            Function.rightInverse_of_injective_of_leftInverse
              (Finite.injective_iff_surjective.mpr (Function.RightInverse.surjective hcomp))
              hcomp (ρ x0)
          rw [realizeTerm_substOne (σ := sig d)]
          simpa only [fD, gD, Function.update_eq_self] using hrot
        next => cases hexec
      next => cases hexec
  | cancelLeft srcIdx flip x0 uVar vVar Fe Ge =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next lhs rhs F G hget _ _ =>
        split at hexec
        next hcond =>
          cases hexec
          simp only [Bool.and_eq_true, termEq_iff] at hcond
          obtain ⟨⟨⟨⟨hFG, hrhs⟩, _⟩, _⟩, _⟩ := hcond
          have hax := getUnitEq_sound hmod hget
          intro ρ
          by_cases heq : @realizeTerm (sig d) D s ρ ((substOne (σ := sig d) x0 (.var uVar)).applyTerm F) =
              @realizeTerm (sig d) D s ρ ((substOne (σ := sig d) x0 (.var vVar)).applyTerm F)
          · refine ⟨.pos (.inr (.var uVar, .var vVar)), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            change ρ uVar = ρ vVar
            let fD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) F
            let gD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) G
            have hcomp : ∀ a : D, fD (gD a) = a := by
              intro a
              have h1 := hax (Function.update ρ x0 a)
              rw [← hFG, hrhs, realizeTerm_substOne (σ := sig d)] at h1
              simpa only [fD, gD, Function.update_idem, realizeTerm, Function.update_self] using h1
            have hinj : Function.Injective fD :=
              Finite.injective_iff_surjective.mpr (Function.RightInverse.surjective hcomp)
            apply hinj
            rw [realizeTerm_substOne (σ := sig d), realizeTerm_substOne (σ := sig d)] at heq
            simpa only [fD, realizeTerm] using heq
          · exact ⟨_, List.mem_cons_self, heq⟩
        next => cases hexec
      next => cases hexec
  | uniqueRightInv srcIdx flip x0 Fe Ge ren =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next lhs rhs F G hget _ _ =>
        split at hexec
        next hcond =>
          cases hexec
          simp only [Bool.and_eq_true, decide_eq_true_eq, termEq_iff] at hcond
          obtain ⟨⟨⟨hFG, hrhs⟩, hfixF⟩, hfixX0⟩ := hcond
          have hax := getUnitEq_sound hmod hget
          intro ρ; refine ⟨_, List.mem_cons_self, ?_⟩
          change @realizeTerm (sig d) D s ρ G =
            @realizeTerm (sig d) D s ρ ((renSubst (σ := sig d) ren).applyTerm G)
          let fD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) F
          let gD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) G
          have hcomp : ∀ a : D, fD (gD a) = a := by
            intro a
            have h1 := hax (Function.update ρ x0 a)
            rw [← hFG, hrhs, realizeTerm_substOne (σ := sig d)] at h1
            simpa only [fD, gD, Function.update_idem, realizeTerm, Function.update_self] using h1
          have hinj : Function.Injective fD :=
            Finite.injective_iff_surjective.mpr (Function.RightInverse.surjective hcomp)
          apply hinj
          have hL : fD (@realizeTerm (sig d) D s ρ G) = ρ x0 := by
            have := hcomp (ρ x0)
            simpa only [fD, gD, Function.update_eq_self] using this
          let ρ' : ℕ → D := fun y => @realizeTerm (sig d) D s ρ (renSubst (σ := sig d) ren y)
          have hR1 := hax ρ'
          rw [← hFG, hrhs, realizeTerm_substOne (σ := sig d)] at hR1
          have hR2 : @realizeTerm (sig d) D s ρ' G =
              @realizeTerm (sig d) D s ρ ((renSubst (σ := sig d) ren).applyTerm G) :=
            (realizeTerm_applyTerm ρ (renSubst (σ := sig d) ren) G).symm
          have hρ'x0 : ρ' x0 = ρ x0 := by simp [ρ', renSubst, hfixX0, realizeTerm]
          have hF_agree : @realizeTerm (sig d) D s (Function.update ρ' x0 (@realizeTerm (sig d) D s ρ' G)) F =
              fD (@realizeTerm (sig d) D s ρ' G) := by
            refine realizeTerm_eq_of_agree_on_vars F fun y hy => ?_
            by_cases hyx : y = x0
            · subst hyx; simp [Function.update_self]
            · simp only [Function.update_of_ne hyx, ρ', renSubst,
                renLookup_eq_of_renFixesTerm hfixF y hy, realizeTerm]
          rw [hL, ← hR2, ← hF_agree, hR1]
          exact hρ'x0.symm
        next => cases hexec
      next => cases hexec
  | rotateImage srcIdx flip x0 Fe Ge He envFe envGe =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next lhs rhs F G H pF pG hget _ _ _ _ _ =>
        split at hexec
        next hcond =>
          cases hexec
          simp only [Bool.and_eq_true, termEq_iff] at hcond
          obtain ⟨⟨⟨⟨⟨hdisjF, hdisjG⟩, hFcl⟩, hGcl⟩, hfgh⟩, hrhs⟩ := hcond
          have hax := getUnitEq_sound hmod hget
          intro ρ; refine ⟨_, List.mem_cons_self, ?_⟩
          change @realizeTerm (sig d) D s ρ
              ((substOne (σ := sig d) x0 ((substOne (σ := sig d) x0 H).applyTerm F)).applyTerm G) =
            @realizeTerm (sig d) D s ρ H
          let fD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) F
          let gD : D → D := fun a => @realizeTerm (sig d) D s (Function.update ρ x0 a) G
          let imH : Set D := { u : D | ∃ σ' : ℕ → D, @realizeTerm (sig d) D s σ' H = u }
          have hf_mem : ∀ a : D, fD a ∈ imH := by
            intro a
            refine ⟨fun v => @realizeTerm (sig d) D s (Function.update ρ x0 a) (assocSubst (σ := sig d) pF v), ?_⟩
            rw [← realizeTerm_applyTerm, hFcl]
          have hg_mem : ∀ a : D, gD a ∈ imH := by
            intro a
            refine ⟨fun v => @realizeTerm (sig d) D s (Function.update ρ x0 a) (assocSubst (σ := sig d) pG v), ?_⟩
            rw [← realizeTerm_applyTerm, hGcl]
          have hcomp_im : ∀ a ∈ imH, fD (gD a) = a := by
            rintro a ⟨σ', rfl⟩
            let ρmix : ℕ → D := fun v => if varInTerm (σ := sig d) v H then σ' v else ρ v
            have hH_mix : @realizeTerm (sig d) D s ρmix H = @realizeTerm (sig d) D s σ' H :=
              realizeTerm_eq_of_agree_on_vars H fun v hv => by simp [ρmix, hv]
            have hF_mix : ∀ u : D, @realizeTerm (sig d) D s (Function.update ρmix x0 u) F = fD u := by
              intro u
              refine realizeTerm_eq_of_agree_on_vars F fun v hv => ?_
              by_cases hvx : v = x0
              · subst hvx; simp [Function.update_self]
              · have hspec := allVarsIn_spec hdisjF v hv
                simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hspec
                have hnotH : varInTerm (σ := sig d) v H = false := hspec.resolve_left hvx
                simp [Function.update_of_ne hvx, ρmix, hnotH]
            have hG_mix : ∀ u : D, @realizeTerm (sig d) D s (Function.update ρmix x0 u) G = gD u := by
              intro u
              refine realizeTerm_eq_of_agree_on_vars G fun v hv => ?_
              by_cases hvx : v = x0
              · subst hvx; simp [Function.update_self]
              · have hspec := allVarsIn_spec hdisjG v hv
                simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hspec
                have hnotH : varInTerm (σ := sig d) v H = false := hspec.resolve_left hvx
                simp [Function.update_of_ne hvx, ρmix, hnotH]
            have hstep := hax ρmix
            rw [← hfgh, hrhs, realizeTerm_substOne (σ := sig d),
                realizeTerm_substOne (σ := sig d), hH_mix, hG_mix, hF_mix] at hstep
            exact hstep
          let fS : ↥imH → ↥imH := fun u => ⟨fD u.1, hf_mem u.1⟩
          let gS : ↥imH → ↥imH := fun u => ⟨gD u.1, hg_mem u.1⟩
          have hfgS : ∀ u : ↥imH, fS (gS u) = u := fun u => Subtype.ext (hcomp_im u.1 u.2)
          have hsurjS : Function.Surjective fS := fun u => ⟨gS u, hfgS u⟩
          have hinjS : Function.Injective fS := Finite.injective_iff_surjective.mpr hsurjS
          have hgfS : ∀ u : ↥imH, gS (fS u) = u := fun u => hinjS (by rw [hfgS])
          let u0 : ↥imH := ⟨@realizeTerm (sig d) D s ρ H, ⟨ρ, rfl⟩⟩
          have hres := congrArg Subtype.val (hgfS u0)
          rw [realizeTerm_substOne (σ := sig d), realizeTerm_substOne (σ := sig d)]
          exact hres
        next => cases hexec
      next => cases hexec
  | binarySwapFiber srcIdx flip x0 y0 z0 y1Var y2Var Le Ge fe =>
      dsimp only [execSameSig] at hexec
      split at hexec
      next lhs rhs L G f hget _ _ _ =>
        split at hexec
        next hcond =>
          cases hexec
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, termEq_iff] at hcond
          obtain ⟨⟨⟨⟨⟨⟨hxy, _⟩, _⟩, hyf⟩, hfG⟩, hLG⟩, hrhs⟩ := hcond
          have hax := getUnitEq_sound hmod hget
          intro ρ
          let L1 : Term (sig d) := (substOne (σ := sig d) y0 (.var y1Var)).applyTerm L
          let L2 : Term (sig d) := (substOne (σ := sig d) y0 (.var y2Var)).applyTerm L
          let f1 : Term (sig d) := (substOne (σ := sig d) z0 L1).applyTerm f
          let f2 : Term (sig d) := (substOne (σ := sig d) z0 L2).applyTerm f
          by_cases heq : @realizeTerm (sig d) D s ρ f1 = @realizeTerm (sig d) D s ρ f2
          · refine ⟨.pos (.inr (L1, L2)), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            change @realizeTerm (sig d) D s ρ L1 = @realizeTerm (sig d) D s ρ L2
            let ℓ : D → D → D := fun dy dx =>
              @realizeTerm (sig d) D s (Function.update (Function.update ρ y0 dy) x0 dx) L
            let g : D → D → D := fun dy dx =>
              @realizeTerm (sig d) D s (Function.update (Function.update ρ y0 dy) x0 dx) G
            let φ : D → D → D := fun da dz =>
              @realizeTerm (sig d) D s (Function.update (Function.update ρ x0 da) z0 dz) f
            have hlg : ∀ dy dx, ℓ dy (g dy dx) = dx := by
              intro dy dx
              have h1 := hax (Function.update (Function.update ρ y0 dy) x0 dx)
              rw [← hLG, hrhs, realizeTerm_substOne (σ := sig d)] at h1
              simpa only [ℓ, g, Function.update_idem, realizeTerm, Function.update_self] using h1
            have hgl : ∀ dy dx, g dy (ℓ dy dx) = dx := fun dy =>
              Function.rightInverse_of_injective_of_leftInverse
                (Finite.injective_iff_surjective.mpr (Function.RightInverse.surjective (hlg dy)))
                (hlg dy)
            have hφ : ∀ dy da, φ da (ℓ dy da) = g dy da := by
              intro dy da
              dsimp only [g]
              rw [← hfG, realizeTerm_substOne (σ := sig d)]
              refine (realizeTerm_eq_of_agree_on_vars f fun v hv => ?_)
              by_cases hvz : v = z0
              · subst hvz; simp [Function.update_self, ℓ]
              · have hvy : v ≠ y0 := fun h => by rw [h] at hv; exact Bool.noConfusion (hv.symm.trans hyf)
                by_cases hvx : v = x0
                · subst hvx; simp [Function.update_of_ne hvz, Function.update_self]
                · simp [Function.update_of_ne hvz, Function.update_of_ne hvx, Function.update_of_ne hvy]
            have hL_eval : ∀ w : ℕ,
                @realizeTerm (sig d) D s ρ ((substOne (σ := sig d) y0 (.var w)).applyTerm L) =
                  ℓ (ρ w) (ρ x0) := by
              intro w
              rw [realizeTerm_substOne (σ := sig d)]
              refine realizeTerm_eq_of_agree_on_vars L fun v _ => ?_
              by_cases hvx : v = x0
              · subst hvx; simp [Function.update_self, Function.update_of_ne hxy, realizeTerm]
              · simp [Function.update_of_ne hvx, realizeTerm]
            have hf_eval : ∀ w : ℕ,
                @realizeTerm (sig d) D s ρ
                    ((substOne (σ := sig d) z0 ((substOne (σ := sig d) y0 (.var w)).applyTerm L)).applyTerm f) =
                  φ (ρ x0) (ℓ (ρ w) (ρ x0)) := by
              intro w
              rw [realizeTerm_substOne (σ := sig d), hL_eval w]
              simp only [φ, Function.update_eq_self]
            have hcoll : φ (ρ x0) (ℓ (ρ y1Var) (ρ x0)) = φ (ρ x0) (ℓ (ρ y2Var) (ρ x0)) := by
              have h1 := hf_eval y1Var
              have h2 := hf_eval y2Var
              exact h1.symm.trans (heq.trans h2)
            rw [hL_eval y1Var, hL_eval y2Var]
            exact finite_binary_swap_fiber_injOn ℓ g φ hlg hgl hφ (ρ x0) (ρ y1Var) (ρ y2Var) hcoll
          · exact ⟨_, List.mem_cons_self, heq⟩
        next => cases hexec
      next => cases hexec
  | introInjectiveInverse _ _ _ _ _ _ _ _ _ => cases hexec

/-- Conservativity of `execIntroInv` on EVERY finite nonempty `D`. -/
theorem execIntroInv_conservative {d : Alphabet} {stock : Problem (sig d)}
    {srcIdx : ℕ} {flip : Bool} {x0 y0 w0 : ℕ} {Le Ge Gbodye : Expr} {invName : String}
    {stock' : Problem (sig (extendUnary d invName))}
    (hexec : execIntroInv d stock srcIdx flip x0 y0 w0 Le Ge Gbodye invName = some stock') :
    ∀ (D : Type*) [Finite D] [Nonempty D]
      (s : (language (sig d)).Structure D),
      @Models (sig d) stock D s →
      ∃ s' : (language (sig (extendUnary d invName))).Structure D,
        @Models (sig (extendUnary d invName)) stock' D s' := by
  intro D hFin hNE s hmod
  dsimp only [execIntroInv] at hexec
  split at hexec
  · split at hexec
    next lhs rhs L G Gbody hget _ _ _ =>
      split at hexec
      next hcond =>
        cases hexec
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, termEq_iff] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨hxy, _⟩, hwx⟩, honlyS⟩, hyGb⟩, hGbG⟩, hLG⟩, hrhs⟩ := hcond
        have hax := getUnitEq_sound hmod hget
        let S : Term (sig d) := (substOne (σ := sig d) x0 (.var y0)).applyTerm L
        obtain ⟨d0⟩ := hNE
        let ρ0 : ℕ → D := fun _ => d0
        let ℓ : D → D → D := fun dy dx =>
          @realizeTerm (sig d) D s (Function.update (Function.update ρ0 y0 dy) x0 dx) L
        let g : D → D → D := fun dy dx =>
          @realizeTerm (sig d) D s (Function.update (Function.update ρ0 y0 dy) x0 dx) G
        let sFn : D → D := fun dy => @realizeTerm (sig d) D s (Function.update ρ0 y0 dy) S
        let gBodyFn : D → D → D := fun dw dx =>
          @realizeTerm (sig d) D s (Function.update (Function.update ρ0 w0 dw) x0 dx) Gbody
        have hsFn_eq : ∀ dy, sFn dy = ℓ dy dy := by
          intro dy
          dsimp only [sFn, ℓ, S]
          rw [realizeTerm_substOne (σ := sig d)]
          simp [realizeTerm, Function.update_self]
        have hsFn_any : ∀ (ρ : ℕ → D), @realizeTerm (sig d) D s ρ S = sFn (ρ y0) := by
          intro ρ
          exact realizeTerm_eq_of_onlyVar honlyS (by simp [Function.update_self])
        have hlg : ∀ dy dx, ℓ dy (g dy dx) = dx := by
          intro dy dx
          have h1 := hax (Function.update (Function.update ρ0 y0 dy) x0 dx)
          rw [← hLG, hrhs, realizeTerm_substOne (σ := sig d)] at h1
          simpa only [ℓ, g, Function.update_idem, realizeTerm, Function.update_self] using h1
        have hg_via_body : ∀ dy dx, g dy dx = gBodyFn (sFn dy) dx := by
          intro dy dx
          dsimp only [g, gBodyFn]
          rw [← hGbG, realizeTerm_substOne (σ := sig d)]
          have hSval : @realizeTerm (sig d) D s (Function.update (Function.update ρ0 y0 dy) x0 dx) S = sFn dy := by
            rw [hsFn_any, Function.update_of_ne hxy.symm, Function.update_self]
          rw [hSval]
          refine realizeTerm_eq_of_agree_on_vars Gbody fun v hv => ?_
          by_cases hvw : v = w0
          · subst hvw; simp [Function.update_self, Function.update_of_ne hwx]
          · have hvy : v ≠ y0 := fun h => by rw [h] at hv; exact Bool.noConfusion (hv.symm.trans hyGb)
            by_cases hvx : v = x0
            · subst hvx; simp [Function.update_of_ne hvw, Function.update_self]
            · simp [Function.update_of_ne hvw, Function.update_of_ne hvx, Function.update_of_ne hvy]
        -- The extension has an explicit interpretation in the old carrier.
        let sinv : D → D := fun t => gBodyFn t t
        have hdiag := finite_diagonal_inverse ℓ gBodyFn (by
          intro y x
          rw [← hsFn_eq, ← hg_via_body, hlg])
        have hsinvR : ∀ x, sFn (sinv x) = x := fun x => (hsFn_eq _).trans (hdiag.1 x)
        have hsinvL : ∀ x, sinv (sFn x) = x := fun x =>
          (congrArg sinv (hsFn_eq x)).trans (hdiag.2 x)
        let d' := extendUnary d invName
        let s' : (language (sig d')).Structure D := extendStructure d invName s sinv
        refine ⟨s', fun row hrow ρ => ?_⟩
        rcases List.mem_append.mp hrow with h1 | h2
        · exact models_liftProblem d invName s sinv stock hmod row h1 ρ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · refine ⟨_, List.mem_cons_self, ?_⟩
            change @realizeTerm (sig d') D s' ρ
                ((substOne (σ := sig d') y0 (appNewUnary d invName (.var y0))).applyTerm (liftTerm d invName S)) = ρ y0
            rw [realizeTerm_substOne (σ := sig d'), realizeTerm_appNewUnary, realizeTerm_liftTerm, hsFn_any]
            simp only [realizeTerm, Function.update_self]
            exact hsinvR (ρ y0)
          · refine ⟨_, List.mem_cons_self, ?_⟩
            change @realizeTerm (sig d') D s' ρ (appNewUnary d invName (liftTerm d invName S)) = ρ y0
            rw [realizeTerm_appNewUnary, realizeTerm_liftTerm, hsFn_any]
            exact hsinvL (ρ y0)
      next => cases hexec
    next => cases hexec
  · cases hexec

/-- Multi-step refutation soundness: if `runFiniteSteps d stock steps = true`, no finite nonempty
    structure models `stock`! -/
theorem runFiniteSteps_unsat {d : Alphabet} {stock : Problem (sig d)} {steps : List FiniteStep}
    (hrun : runFiniteSteps d stock steps = true) :
    ∀ (D : Type*) [Finite D] [Nonempty D]
      (s : (language (sig d)).Structure D),
      ¬ @Models (sig d) stock D s := by
  induction steps generalizing d stock with
  | nil =>
      dsimp only [runFiniteSteps] at hrun
      obtain ⟨c, hmem, hempty⟩ := List.any_eq_true.mp hrun
      have hc : c = [] := List.isEmpty_iff.mp hempty
      subst hc
      intro D _ hNE s hmod
      obtain ⟨d0⟩ := hNE
      obtain ⟨l, hl, _⟩ := hmod [] hmem (fun _ => d0)
      exact List.not_mem_nil hl
  | cons step rest ih =>
      cases step with
      | introInjectiveInverse srcIdx flip x0 y0 w0 Le Ge Gbodye invName =>
          dsimp only [runFiniteSteps] at hrun
          split at hrun
          next stock' hex =>
            intro D _ _ s hmod
            obtain ⟨s', hmod'⟩ := execIntroInv_conservative hex D s hmod
            exact ih hrun D s' hmod'
          next => cases hrun
      | fo _ | inst _ _ | rotate _ _ _ _ _ | cancelLeft _ _ _ _ _ _ _
      | uniqueRightInv _ _ _ _ _ _ | rotateImage _ _ _ _ _ _ _ _
      | binarySwapFiber _ _ _ _ _ _ _ _ _ _ =>
          dsimp only [runFiniteSteps] at hrun
          split at hrun
          next c_new hex =>
            intro D _ _ s hmod
            have hvalid := execSameSig_valid hex D s hmod
            have hmod' : @Models (sig d) (stock ++ [c_new]) D s := by
              intro row hrow ρ
              rcases List.mem_append.mp hrow with h1 | h2
              · exact hmod row h1 ρ
              · simp only [List.mem_singleton] at h2; subst h2; exact hvalid ρ
            exact ih hrun D s hmod'
          next => cases hrun

/-- **Main Kernel Soundness Theorem (`refutesFinite_sound`)**:
    If the reflected checker `refutesFinite d cs steps` returns `true` on the raw original
    clauses `(d, cs)`, then `(d, cs)` decodes to `problem` and **NO finite nonempty structure**
    models `problem`! -/
theorem refutesFinite_sound (d : Alphabet) (cs : Inputs) (steps : List FiniteStep)
    (accepted : refutesFinite d cs steps = true) :
    ∃ problem, decode d cs = some problem ∧
      ∀ (D : Type*) [Finite D] [Nonempty D]
        (s : (language (sig d)).Structure D),
        ¬ @Models (sig d) problem D s := by
  unfold refutesFinite at accepted
  split at accepted
  · cases accepted
  next problem hdec =>
    exact ⟨problem, hdec, runFiniteSteps_unsat accepted⟩

/-- **Direct Incompatibility with `ClauseArticle.satisfies`**:
    Any input `(d, cs)` accepted by `refutesFinite` rejects EVERY finite `Diagram u`! -/
theorem refutesFinite_incompatible_satisfies (d : Alphabet) (cs : Inputs)
    (steps : List FiniteStep) (u : Diagram)
    (proof : refutesFinite d cs steps = true) :
    satisfies d cs u = false := by
  apply Bool.eq_false_iff.mpr
  intro hsat
  obtain ⟨p, hp, noFin⟩ := refutesFinite_sound d cs steps proof
  obtain ⟨q, t, hq, _, hpos, hmod⟩ := satisfies_sound d cs u hsat
  have hpeq : p = q := Option.some.inj (hp.symm.trans hq)
  subst hpeq
  exact @noFin (Fin u.size) inferInstance ⟨⟨0, hpos⟩⟩ t.structureOf hmod

end Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel
