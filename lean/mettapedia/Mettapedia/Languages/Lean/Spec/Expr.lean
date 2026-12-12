module

public import Lean4Lean.Theory.Telescope

/-!
# Lean's expressions, as the kernel's logic reads them

`Expr` is the syntax of Lean's typed specification (`Spec.TypedDefEq`). It is the kernel's
expression type with de Bruijn indices, with universe levels and names as lean4lean has them
(`VLevel`, whose universe parameters are positions, and Lean's `Name`), with Lean's own literals,
and with the three constructors lean4lean's core `VExpr` lacks: `let`, literals and projections.
Binder names, binder annotations and the non-dependence flag of `let` are erased, since no rule
of the kernel reads them; free variables, metavariables and metadata are not part of the logic.

* **Operations**, as lean4lean defines them on `VExpr`: lifting (`liftN`, `lift`), instantiation of
  a bound variable (`inst`), instantiation of universe parameters (`instL`), closedness
  (`ClosedN`), scope of universe parameters (`LevelWF`), occurrence of a loose bound variable
  (`hasLooseBVar`), application spines (`appN`).
* **Their algebra**: the laws of lifting and instantiation (lean4lean's `liftN'_liftN'`,
  `liftN'_comm`, `inst_liftN`, `liftN_instN_lo`, `liftN_instN_hi`, `inst_inst_hi`), closedness,
  level instantiation, and the exact stability of `hasLooseBVar` above a cutoff.
* **lean4lean's terms inside**: `ofV` embeds `VExpr` as the terms without `let`, literals and
  projections, and `toV` erases such terms back; `toV e = some v ↔ e = ofV v` (`toV_eq_some`),
  and every operation commutes with both.
* **Literals**: a literal's constructor form (`natLitToConstructor`, `strLitToConstructor`), which
  is closed and has no universe parameter.
* **Level equivalence**: `EqUpToLevels` relates two terms that are equal up to equivalent
  universe levels at their sorts and constants.
* **Deciding equality**: names, literals and terms are compared by structurally recursive
  procedures (`nameEqB`, `litEqB`, `Expr.eqB`) that decide equality (`nameEqB_iff`, `litEqB_iff`,
  `Expr.eqB_iff`), so equality of terms is decidable by a computation the kernel runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- The kernel's expressions, as its logic reads them. -/
inductive Expr where
  /-- The bound variable with de Bruijn index `i`. -/
  | bvar (i : Nat)
  /-- `Sort u`. -/
  | sort (u : VLevel)
  /-- The constant `c` at the universe levels `us`. -/
  | const (c : Name) (us : List VLevel)
  /-- Application. -/
  | app (f a : Expr)
  /-- `fun (x : A) => body`. -/
  | lam (A body : Expr)
  /-- `(x : A) → body`. -/
  | forallE (A body : Expr)
  /-- `let x : A := v; body`. -/
  | letE (A v body : Expr)
  /-- A natural-number or string literal. -/
  | lit (l : _root_.Lean.Literal)
  /-- The field `i` of `s`, a value of the structure `typeName`. -/
  | proj (typeName : Name) (i : Nat) (s : Expr)
  deriving Inhabited

/-! ## 1. Names the logic refers to -/

/-- `Nat`. -/
def natName : Name := `Nat
/-- `Nat.zero`. -/
def natZeroName : Name := `Nat.zero
/-- `Nat.succ`. -/
def natSuccName : Name := `Nat.succ
/-- `String`. -/
def stringName : Name := `String
/-- `String.ofList`. -/
def stringOfListName : Name := `String.ofList
/-- `Char`. -/
def charName : Name := `Char
/-- `Char.ofNat`. -/
def charOfNatName : Name := `Char.ofNat
/-- `List`. -/
def listName : Name := `List
/-- `List.nil`. -/
def listNilName : Name := `List.nil
/-- `List.cons`. -/
def listConsName : Name := `List.cons
/-- `Eq`. -/
def eqName : Name := `Eq
/-- `Eq.refl`. -/
def eqReflName : Name := `Eq.refl
/-- `Quot`. -/
def quotName : Name := `Quot
/-- `Quot.mk`. -/
def quotMkName : Name := `Quot.mk
/-- `Quot.lift`. -/
def quotLiftName : Name := `Quot.lift
/-- `Quot.ind`. -/
def quotIndName : Name := `Quot.ind

/-- The quotient's four constants. Only the quotient's own declaration may declare them. -/
def isQuotFamily (n : Name) : Bool :=
  n == quotName || n == quotMkName || n == quotLiftName || n == quotIndName

namespace Expr

/-! ## 2. Lifting -/

variable (n : Nat) in
/-- Lift the loose bound variables at or above `k` by `n` (lean4lean's `VExpr.liftN`). -/
def liftN : Expr → (k : Nat := 0) → Expr
  | .bvar i, k => .bvar (liftVar n i k)
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .app f a, k => .app (f.liftN k) (a.liftN k)
  | .lam A b, k => .lam (A.liftN k) (b.liftN (k + 1))
  | .forallE A b, k => .forallE (A.liftN k) (b.liftN (k + 1))
  | .letE A v b, k => .letE (A.liftN k) (v.liftN k) (b.liftN (k + 1))
  | .lit l, _ => .lit l
  | .proj t i s, k => .proj t i (s.liftN k)

/-- Lift the loose bound variables by one. -/
abbrev lift (e : Expr) : Expr := e.liftN 1

theorem liftN_bvar (n i k : Nat) :
    (Expr.bvar i).liftN n k = .bvar (if i < k then i else i + n) := by
  simp only [liftN, liftVar]
  by_cases h : i < k <;> simp [h, Nat.add_comm]

theorem liftN_bvar_lt {i k : Nat} (h : i < k) (n : Nat) : (Expr.bvar i).liftN n k = .bvar i := by
  rw [liftN_bvar, ite_eq_left h]

theorem lift_bvar (i : Nat) : (Expr.bvar i).liftN 1 0 = .bvar (i + 1) := by
  rw [liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]

theorem liftN_zero (e : Expr) (k : Nat) : e.liftN 0 k = e := by
  induction e generalizing k with
  | bvar i => rw [liftN_bvar]; split <;> rfl
  | app f a ihf iha => simp only [liftN, ihf, iha]
  | lam t b iht ihb | forallE t b iht ihb => simp only [liftN, iht, ihb]
  | letE t v b iht ihv ihb => simp only [liftN, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [liftN, ihs]
  | sort | const | lit => rfl

/-- Two lifts whose ranges meet merge into one (lean4lean's `liftN'_liftN'`). -/
theorem liftN_liftN_merge (e : Expr) (m n c k : Nat) (h1 : c ≤ k) (h2 : k ≤ c + m) :
    (e.liftN m c).liftN n k = e.liftN (m + n) c := by
  induction e generalizing c k with
  | bvar i =>
    rw [liftN_bvar, liftN_bvar, liftN_bvar]
    congr 1
    by_cases hi : i < c
    · have : i < k := by omega
      simp [hi, this]
    · have : ¬ i + m < k := by omega
      simp [hi, this]; omega
  | app f a ihf iha => simp only [liftN, ihf c k h1 h2, iha c k h1 h2]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [liftN, iht c k h1 h2, ihb (c + 1) (k + 1) (by omega) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [liftN, iht c k h1 h2, ihv c k h1 h2, ihb (c + 1) (k + 1) (by omega) (by omega)]
  | proj _ _ s ihs => simp only [liftN, ihs c k h1 h2]
  | sort | const | lit => rfl

/-- Lifts at separated cutoffs commute (lean4lean's `liftN'_comm`). -/
theorem liftN_liftN_comm (e : Expr) (m n j k : Nat) (h : j ≤ k) :
    (e.liftN m j).liftN n (k + m) = (e.liftN n k).liftN m j := by
  induction e generalizing j k with
  | bvar i =>
    rw [liftN_bvar, liftN_bvar, liftN_bvar, liftN_bvar]
    congr 1
    by_cases hij : i < j
    · have hik : i < k := by omega
      have : i < k + m := by omega
      simp [hij, hik, this]
    · by_cases hik : i < k
      · have : i + m < k + m := by omega
        simp [hij, hik, this]
      · have h3 : ¬ i + m < k + m := by omega
        have h4 : ¬ i + n < j := by omega
        simp [hij, hik, h3, h4]; omega
  | app f a ihf iha => simp only [liftN, ihf j k h, iha j k h]
  | lam t b iht ihb | forallE t b iht ihb =>
    have hb := ihb (j + 1) (k + 1) (by omega)
    rw [show k + 1 + m = k + m + 1 by omega] at hb
    simp only [liftN, iht j k h, hb]
  | letE t v b iht ihv ihb =>
    have hb := ihb (j + 1) (k + 1) (by omega)
    rw [show k + 1 + m = k + m + 1 by omega] at hb
    simp only [liftN, iht j k h, ihv j k h, hb]
  | proj _ _ s ihs => simp only [liftN, ihs j k h]
  | sort | const | lit => rfl

/-! ## 3. Instantiation of a bound variable -/

/-- The variable `i` with the variable `k` instantiated by `e` (lean4lean's `VExpr.instVar`). -/
def instVar (i : Nat) (e : Expr) (k : Nat := 0) : Expr :=
  if i < k then .bvar i else if i = k then e.liftN k else .bvar (i - 1)

/-- Instantiate the bound variable `k` by `e`, lowering the variables above it (lean4lean's
`VExpr.inst`). -/
def inst : Expr → Expr → (k : Nat := 0) → Expr
  | .bvar i, e, k => instVar i e k
  | .sort u, _, _ => .sort u
  | .const c us, _, _ => .const c us
  | .app f a, e, k => .app (f.inst e k) (a.inst e k)
  | .lam A b, e, k => .lam (A.inst e k) (b.inst e (k + 1))
  | .forallE A b, e, k => .forallE (A.inst e k) (b.inst e (k + 1))
  | .letE A v b, e, k => .letE (A.inst e k) (v.inst e k) (b.inst e (k + 1))
  | .lit l, _, _ => .lit l
  | .proj t i s, e, k => .proj t i (s.inst e k)

theorem inst_bvar (r : Expr) (i k : Nat) :
    (Expr.bvar i).inst r k =
      if i < k then .bvar i else if i = k then r.liftN k else .bvar (i - 1) := rfl

theorem inst_bvar_lt {i k : Nat} (h : i < k) (r : Expr) : (Expr.bvar i).inst r k = .bvar i := by
  rw [inst_bvar, ite_eq_left h]

theorem inst_bvar_self (r : Expr) (k : Nat) : (Expr.bvar k).inst r k = r.liftN k := by
  rw [inst_bvar, ite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl]

theorem inst_bvar_succ (r : Expr) (i : Nat) : (Expr.bvar (i + 1)).inst r 0 = .bvar i := by
  rw [inst_bvar, ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.succ_ne_zero i)]
  rfl

/-- Instantiating inside the gap of a lift removes one lifted index (lean4lean's
`inst_liftN'`). -/
theorem inst_liftN_gap (e x : Expr) (n c j : Nat) (h1 : c ≤ j) (h2 : j ≤ c + n) :
    (e.liftN (n + 1) c).inst x j = e.liftN n c := by
  induction e generalizing c j with
  | bvar i =>
    rw [liftN_bvar, liftN_bvar, inst_bvar]
    by_cases hi : i < c
    · have : i < j := by omega
      simp [hi, this]
    · have h3 : ¬ i + (n + 1) < j := by omega
      have h4 : ¬ i + (n + 1) = j := by omega
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right h3, ite_eq_right h4]
      congr 1
  | app f a ihf iha => simp only [liftN, inst, ihf c j h1 h2, iha c j h1 h2]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [liftN, inst, iht c j h1 h2, ihb (c + 1) (j + 1) (by omega) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [liftN, inst, iht c j h1 h2, ihv c j h1 h2,
      ihb (c + 1) (j + 1) (by omega) (by omega)]
  | proj _ _ s ihs => simp only [liftN, inst, ihs c j h1 h2]
  | sort | const | lit => rfl

/-- Instantiating a variable a lift has just made room for (lean4lean's `inst_liftN`). -/
theorem inst_lift_self (e x : Expr) (k : Nat) : (e.liftN 1 k).inst x k = e := by
  have := inst_liftN_gap e x 0 k k (Nat.le_refl _) (by omega)
  rwa [liftN_zero] at this

/-- Lifting above an instantiation (lean4lean's `liftN_instN_hi`). -/
theorem liftN_inst_hi (B a : Expr) (n c k : Nat) :
    (B.inst a k).liftN n (c + k) = (B.liftN n (c + k + 1)).inst (a.liftN n c) k := by
  induction B generalizing k with
  | bvar i =>
    rw [inst_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, liftN_bvar, liftN_bvar, ite_eq_left (by omega : i < c + k),
        ite_eq_left (by omega : i < c + k + 1), inst_bvar, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2
        rw [ite_eq_left rfl, liftN_bvar, ite_eq_left (by omega : i < c + i + 1), inst_bvar,
          ite_eq_right (Nat.lt_irrefl i), ite_eq_left rfl]
        exact liftN_liftN_comm a i n 0 c (Nat.zero_le _)
      · rw [ite_eq_right h2, liftN_bvar, liftN_bvar]
        by_cases h3 : i < c + k + 1
        · rw [ite_eq_left (by omega : i - 1 < c + k), ite_eq_left h3, inst_bvar, ite_eq_right h1,
            ite_eq_right h2]
        · rw [ite_eq_right (by omega : ¬ i - 1 < c + k), ite_eq_right h3, inst_bvar,
            ite_eq_right (by omega : ¬ i + n < k), ite_eq_right (by omega : ¬ i + n = k)]
          congr 1; omega
  | app f a' ihf iha => simp only [liftN, inst, ihf k, iha k]
  | lam t b iht ihb | forallE t b iht ihb =>
    have hb := ihb (k + 1)
    rw [show c + (k + 1) = c + k + 1 by omega] at hb
    simp only [liftN, inst, iht k, hb]
  | letE t v b iht ihv ihb =>
    have hb := ihb (k + 1)
    rw [show c + (k + 1) = c + k + 1 by omega] at hb
    simp only [liftN, inst, iht k, ihv k, hb]
  | proj _ _ s ihs => simp only [liftN, inst, ihs k]
  | sort | const | lit => rfl

/-- Lifting below an instantiation (lean4lean's `liftN_instN_lo`). -/
theorem liftN_inst_lo (e x : Expr) (n k j : Nat) (h : k ≤ j) :
    (e.inst x j).liftN n k = (e.liftN n k).inst x (j + n) := by
  induction e generalizing k j with
  | bvar i =>
    rw [inst_bvar]
    by_cases h1 : i < j
    · rw [ite_eq_left h1, liftN_bvar]
      by_cases h2 : i < k
      · rw [ite_eq_left h2, inst_bvar, ite_eq_left (by omega : i < j + n)]
      · rw [ite_eq_right h2, inst_bvar, ite_eq_left (by omega : i + n < j + n)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = j
      · subst h2
        rw [ite_eq_left rfl, liftN_bvar, ite_eq_right (by omega : ¬ i < k), inst_bvar,
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        exact liftN_liftN_merge x i n 0 k (Nat.zero_le _) (by omega)
      · rw [ite_eq_right h2, liftN_bvar, liftN_bvar, ite_eq_right (by omega : ¬ i - 1 < k),
          ite_eq_right (by omega : ¬ i < k), inst_bvar, ite_eq_right (by omega : ¬ i + n < j + n),
          ite_eq_right (by omega : ¬ i + n = j + n)]
        congr 1; omega
  | app f a ihf iha => simp only [liftN, inst, ihf k j h, iha k j h]
  | lam t b iht ihb | forallE t b iht ihb =>
    have hb := ihb (k + 1) (j + 1) (by omega)
    rw [show j + 1 + n = j + n + 1 by omega] at hb
    simp only [liftN, inst, iht k j h, hb]
  | letE t v b iht ihv ihb =>
    have hb := ihb (k + 1) (j + 1) (by omega)
    rw [show j + 1 + n = j + n + 1 by omega] at hb
    simp only [liftN, inst, iht k j h, ihv k j h, hb]
  | proj _ _ s ihs => simp only [liftN, inst, ihs k j h]
  | sort | const | lit => rfl

/-- Two instantiations commute (lean4lean's `inst_inst_hi`). -/
theorem inst_inst_hi (B a e₀ : Expr) (j k : Nat) :
    (B.inst a k).inst e₀ (j + k) = (B.inst e₀ (j + k + 1)).inst (a.inst e₀ j) k := by
  induction B generalizing k with
  | bvar i =>
    rw [inst_bvar]
    by_cases h1 : i < k
    · rw [ite_eq_left h1, inst_bvar, inst_bvar, ite_eq_left (by omega : i < j + k),
        ite_eq_left (by omega : i < j + k + 1), inst_bvar, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · subst h2
        rw [ite_eq_left rfl, inst_bvar, ite_eq_left (by omega : i < j + i + 1), inst_bvar,
          ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        exact (liftN_inst_lo a e₀ i 0 j (Nat.zero_le _)).symm
      · rw [ite_eq_right h2, inst_bvar, inst_bvar]
        by_cases h3 : i < j + k + 1
        · rw [ite_eq_left (by omega : i - 1 < j + k), ite_eq_left h3, inst_bvar, ite_eq_right h1,
            ite_eq_right h2]
        · rw [ite_eq_right (by omega : ¬ i - 1 < j + k), ite_eq_right h3]
          by_cases h4 : i = j + k + 1
          · subst h4
            rw [ite_eq_left (by omega : j + k + 1 - 1 = j + k), ite_eq_left rfl]
            exact (inst_liftN_gap e₀ _ (j + k) 0 k (Nat.zero_le _) (by omega)).symm
          · rw [ite_eq_right (by omega : ¬ i - 1 = j + k), ite_eq_right h4, inst_bvar,
              ite_eq_right (by omega : ¬ i - 1 < k), ite_eq_right (by omega : ¬ i - 1 = k)]
  | app f a' ihf iha => simp only [inst, ihf k, iha k]
  | lam t b iht ihb | forallE t b iht ihb =>
    have hb := ihb (k + 1)
    rw [show j + (k + 1) = j + k + 1 by omega] at hb
    simp only [inst, iht k, hb]
  | letE t v b iht ihv ihb =>
    have hb := ihb (k + 1)
    rw [show j + (k + 1) = j + k + 1 by omega] at hb
    simp only [inst, iht k, ihv k, hb]
  | proj _ _ s ihs => simp only [inst, ihs k]
  | sort | const | lit => rfl

theorem liftN_inst_zero (B a : Expr) (n k : Nat) :
    (B.inst a).liftN n k = (B.liftN n (k + 1)).inst (a.liftN n k) :=
  liftN_inst_hi B a n k 0

theorem inst_inst_zero (B a e₀ : Expr) (k : Nat) :
    (B.inst a).inst e₀ k = (B.inst e₀ (k + 1)).inst (a.inst e₀ k) :=
  inst_inst_hi B a e₀ k 0

/-! ## 4. Closedness -/

/-- Every loose bound variable of the term is below `k` (lean4lean's `VExpr.ClosedN`). -/
def ClosedN : Expr → Nat → Prop
  | .bvar i, k => i < k
  | .sort _, _ | .const _ _, _ | .lit _, _ => True
  | .app f a, k => f.ClosedN k ∧ a.ClosedN k
  | .lam A b, k | .forallE A b, k => A.ClosedN k ∧ b.ClosedN (k + 1)
  | .letE A v b, k => A.ClosedN k ∧ v.ClosedN k ∧ b.ClosedN (k + 1)
  | .proj _ _ s, k => s.ClosedN k

theorem ClosedN.mono {e : Expr} {k k' : Nat} (h : e.ClosedN k) (hk : k ≤ k') : e.ClosedN k' := by
  induction e generalizing k k' with
  | bvar i => exact Nat.lt_of_lt_of_le h hk
  | app f a ihf iha => exact ⟨ihf h.1 hk, iha h.2 hk⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht h.1 hk, ihb h.2 (Nat.succ_le_succ hk)⟩
  | letE t v b iht ihv ihb => exact ⟨iht h.1 hk, ihv h.2.1 hk, ihb h.2.2 (Nat.succ_le_succ hk)⟩
  | proj _ _ s ihs => exact ihs h hk
  | sort | const | lit => trivial

theorem ClosedN.liftN_eq {e : Expr} {k : Nat} (h : e.ClosedN k) {n c : Nat} (hc : k ≤ c) :
    e.liftN n c = e := by
  induction e generalizing k c with
  | bvar i => rw [liftN_bvar, ite_eq_left (Nat.lt_of_lt_of_le h hc)]
  | app f a ihf iha => simp only [liftN, ihf h.1 hc, iha h.2 hc]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [liftN, iht h.1 hc, ihb h.2 (Nat.succ_le_succ hc)]
  | letE t v b iht ihv ihb =>
    simp only [liftN, iht h.1 hc, ihv h.2.1 hc, ihb h.2.2 (Nat.succ_le_succ hc)]
  | proj _ _ s ihs => simp only [liftN, ihs h hc]
  | sort | const | lit => rfl

theorem ClosedN.inst_eq {e : Expr} {k : Nat} (h : e.ClosedN k) {x : Expr} {j : Nat}
    (hj : k ≤ j) : e.inst x j = e := by
  induction e generalizing k j with
  | bvar i => rw [inst_bvar, ite_eq_left (Nat.lt_of_lt_of_le h hj)]
  | app f a ihf iha => simp only [inst, ihf h.1 hj, iha h.2 hj]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [inst, iht h.1 hj, ihb h.2 (Nat.succ_le_succ hj)]
  | letE t v b iht ihv ihb =>
    simp only [inst, iht h.1 hj, ihv h.2.1 hj, ihb h.2.2 (Nat.succ_le_succ hj)]
  | proj _ _ s ihs => simp only [inst, ihs h hj]
  | sort | const | lit => rfl

theorem ClosedN.inst_eq' {e : Expr} (h : e.ClosedN 0) (x : Expr) (j : Nat) : e.inst x j = e :=
  h.inst_eq (Nat.zero_le j)

theorem ClosedN.liftN {e : Expr} {k : Nat} (h : e.ClosedN k) (n c : Nat) :
    (e.liftN n c).ClosedN (k + n) := by
  induction e generalizing k c with
  | bvar i =>
    have hi : i < k := h
    rw [liftN_bvar]
    show (if i < c then i else i + n) < k + n
    split <;> omega
  | app f a ihf iha => exact ⟨ihf h.1 c, iha h.2 c⟩
  | lam t b iht ihb | forallE t b iht ihb =>
    refine ⟨iht h.1 c, ?_⟩
    have := ihb h.2 (c + 1)
    rwa [show k + 1 + n = k + n + 1 by omega] at this
  | letE t v b iht ihv ihb =>
    refine ⟨iht h.1 c, ihv h.2.1 c, ?_⟩
    have := ihb h.2.2 (c + 1)
    rwa [show k + 1 + n = k + n + 1 by omega] at this
  | proj _ _ s ihs => exact ihs h c
  | sort | const | lit => trivial

theorem ClosedN.inst {B : Expr} {n k : Nat} (hB : B.ClosedN (n + k + 1)) {a : Expr}
    (ha : a.ClosedN n) : (B.inst a k).ClosedN (n + k) := by
  induction B generalizing k with
  | bvar i =>
    rw [inst_bvar]
    have hi : i < n + k + 1 := hB
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; show i < n + k; omega
    · rw [ite_eq_right h1]
      by_cases h2 : i = k
      · rw [ite_eq_left h2]; exact ha.liftN k 0
      · rw [ite_eq_right h2]; show i - 1 < n + k; omega
  | app f a' ihf iha => exact ⟨ihf hB.1, iha hB.2⟩
  | lam t b iht ihb | forallE t b iht ihb =>
    refine ⟨iht hB.1, ?_⟩
    have := ihb (k := k + 1) (by rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega]; exact hB.2)
    rwa [show n + (k + 1) = n + k + 1 by omega] at this
  | letE t v b iht ihv ihb =>
    refine ⟨iht hB.1, ihv hB.2.1, ?_⟩
    have := ihb (k := k + 1) (by rw [show n + (k + 1) + 1 = n + k + 1 + 1 by omega]; exact hB.2.2)
    rwa [show n + (k + 1) = n + k + 1 by omega] at this
  | proj _ _ s ihs => exact ihs hB
  | sort | const | lit => trivial

/-! ## 5. Loose bound variables -/

/-- Whether the loose bound variable `i` occurs in the term (binders shift `i`). -/
def hasLooseBVar : Expr → Nat → Bool
  | .bvar j, i => j == i
  | .app f a, i => f.hasLooseBVar i || a.hasLooseBVar i
  | .lam A b, i | .forallE A b, i => A.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | .letE A v b, i => A.hasLooseBVar i || v.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | .proj _ _ s, i => s.hasLooseBVar i
  | _, _ => false

/-- No index of a lift's gap occurs in it. -/
theorem hasLooseBVar_liftN_gap (e : Expr) {n c i : Nat} (h1 : c ≤ i) (h2 : i < c + n) :
    (e.liftN n c).hasLooseBVar i = false := by
  induction e generalizing c i with
  | bvar m =>
    rw [liftN_bvar]
    simp only [hasLooseBVar, beq_eq_false_iff_ne, ne_eq]
    split <;> omega
  | app f a ihf iha => simp only [liftN, hasLooseBVar, ihf h1 h2, iha h1 h2, Bool.or_self]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [liftN, hasLooseBVar, iht h1 h2,
      ihb (Nat.succ_le_succ h1) (by omega : i + 1 < c + 1 + n), Bool.or_self]
  | letE t v b iht ihv ihb =>
    simp only [liftN, hasLooseBVar, iht h1 h2, ihv h1 h2,
      ihb (Nat.succ_le_succ h1) (by omega : i + 1 < c + 1 + n), Bool.or_self]
  | proj _ _ s ihs => simp only [liftN, hasLooseBVar, ihs h1 h2]
  | sort | const | lit => rfl

/-- A lift above the index leaves the test unchanged. -/
theorem hasLooseBVar_liftN_lt (e : Expr) {i c : Nat} (h : i < c) (n : Nat) :
    (e.liftN n c).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i c with
  | bvar m =>
    rw [liftN_bvar]
    by_cases hm : m < c
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      have e1 : (m + n == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      have e2 : (m == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      simp only [hasLooseBVar, e1, e2]
  | app f a ihf iha => simp only [liftN, hasLooseBVar, ihf h, iha h]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [liftN, hasLooseBVar, iht h, ihb (Nat.succ_lt_succ h)]
  | letE t v b iht ihv ihb =>
    simp only [liftN, hasLooseBVar, iht h, ihv h, ihb (Nat.succ_lt_succ h)]
  | proj _ _ s ihs => simp only [liftN, hasLooseBVar, ihs h]
  | sort | const | lit => rfl

/-- An instantiation above the index leaves the test unchanged: the substituted term is lifted
past the index, and the indices it lowers stay above it. -/
theorem hasLooseBVar_inst_lt (e x : Expr) {i j : Nat} (h : i < j) :
    (e.inst x j).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i j with
  | bvar m =>
    rw [inst_bvar]
    by_cases h1 : m < j
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      have e2 : (m == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
      by_cases h2 : m = j
      · rw [ite_eq_left h2, hasLooseBVar_liftN_gap x (Nat.zero_le i) (by omega)]
        simp only [hasLooseBVar, e2]
      · rw [ite_eq_right h2]
        have e1 : (m - 1 == i) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp only [hasLooseBVar, e1, e2]
  | app f a ihf iha => simp only [inst, hasLooseBVar, ihf h, iha h]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [inst, hasLooseBVar, iht h, ihb (Nat.succ_lt_succ h)]
  | letE t v b iht ihv ihb =>
    simp only [inst, hasLooseBVar, iht h, ihv h, ihb (Nat.succ_lt_succ h)]
  | proj _ _ s ihs => simp only [inst, hasLooseBVar, ihs h]
  | sort | const | lit => rfl

/-! ## 6. Universe levels: instantiation and scope -/

variable (ls : List VLevel) in
/-- Instantiate the universe parameters by `ls`, by position (lean4lean's `VExpr.instL`). -/
def instL : Expr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort (u.inst ls)
  | .const c us => .const c (us.map (VLevel.inst ls))
  | .app f a => .app f.instL a.instL
  | .lam A b => .lam A.instL b.instL
  | .forallE A b => .forallE A.instL b.instL
  | .letE A v b => .letE A.instL v.instL b.instL
  | .lit l => .lit l
  | .proj t i s => .proj t i s.instL

/-- Every universe parameter of the term is below `U` (lean4lean's `VExpr.LevelWF`). -/
def LevelWF (U : Nat) : Expr → Prop
  | .bvar _ | .lit _ => True
  | .sort l => l.WF U
  | .const _ ls => ∀ l ∈ ls, l.WF U
  | .app a b | .lam a b | .forallE a b => a.LevelWF U ∧ b.LevelWF U
  | .letE A v b => A.LevelWF U ∧ v.LevelWF U ∧ b.LevelWF U
  | .proj _ _ s => s.LevelWF U

instance decLevelWF (U : Nat) : ∀ e : Expr, Decidable (e.LevelWF U)
  | .bvar _ | .lit _ => isTrue trivial
  | .sort l => inferInstanceAs (Decidable (l.WF U))
  | .const _ ls => inferInstanceAs (Decidable (∀ l ∈ ls, l.WF U))
  | .app a b | .lam a b | .forallE a b =>
    @instDecidableAnd _ _ (decLevelWF U a) (decLevelWF U b)
  | .letE A v b =>
    @instDecidableAnd _ _ (decLevelWF U A) (@instDecidableAnd _ _ (decLevelWF U v) (decLevelWF U b))
  | .proj _ _ s => decLevelWF U s

theorem instL_liftN (ls : List VLevel) (e : Expr) (n k : Nat) :
    (e.liftN n k).instL ls = (e.instL ls).liftN n k := by
  induction e generalizing k with
  | bvar i =>
    show ((Expr.bvar i).liftN n k).instL ls = (Expr.bvar i).liftN n k
    rw [liftN_bvar]; rfl
  | app f a ihf iha => simp only [liftN, instL, ihf, iha]
  | lam t b iht ihb | forallE t b iht ihb => simp only [liftN, instL, iht, ihb]
  | letE t v b iht ihv ihb => simp only [liftN, instL, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [liftN, instL, ihs]
  | sort | const | lit => rfl

theorem instL_inst (ls : List VLevel) (B a : Expr) (k : Nat) :
    (B.inst a k).instL ls = (B.instL ls).inst (a.instL ls) k := by
  induction B generalizing k with
  | bvar i =>
    show (instVar i a k).instL ls = instVar i (a.instL ls) k
    unfold instVar
    split
    · rfl
    · split
      · exact instL_liftN ls a k 0
      · rfl
  | app f a' ihf iha => simp only [inst, instL, ihf, iha]
  | lam t b iht ihb | forallE t b iht ihb => simp only [inst, instL, iht, ihb]
  | letE t v b iht ihv ihb => simp only [inst, instL, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [inst, instL, ihs]
  | sort | const | lit => rfl

/-- Instantiating universe parameters twice is instantiating once (lean4lean's `instL_instL`). -/
theorem instL_instL (e : Expr) (ls ls' : List VLevel) :
    (e.instL ls).instL ls' = e.instL (ls.map (VLevel.inst ls')) := by
  induction e with
  | sort u => simp only [instL, VLevel.inst_inst]
  | const c us =>
    simp only [instL, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    exact VLevel.inst_inst
  | app f a ihf iha => simp only [instL, ihf, iha]
  | lam t b iht ihb | forallE t b iht ihb => simp only [instL, iht, ihb]
  | letE t v b iht ihv ihb => simp only [instL, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [instL, ihs]
  | bvar | lit => rfl

theorem ClosedN.instL {e : Expr} {k : Nat} (h : e.ClosedN k) (ls : List VLevel) :
    (e.instL ls).ClosedN k := by
  induction e generalizing k with
  | bvar i => exact h
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ s ihs => exact ihs h
  | sort | const | lit => trivial

theorem LevelWF.instL {U : Nat} {ls : List VLevel} (h : ∀ l ∈ ls, l.WF U) (e : Expr) :
    (e.instL ls).LevelWF U := by
  induction e with
  | bvar | lit => trivial
  | sort u => exact VLevel.WF.inst h
  | const c us =>
    intro l hl
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact VLevel.WF.inst h
  | app f a ihf iha => exact ⟨ihf, iha⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht, ihb⟩
  | letE t v b iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ s ihs => exact ihs

/-- Instantiating the universe parameters of a scoped term by themselves is the identity
(lean4lean's `LevelWF.instL_id`). -/
theorem LevelWF.instL_params {U : Nat} {e : Expr} (h : e.LevelWF U) :
    e.instL (VLevel.params U) = e := by
  induction e with
  | bvar | lit => rfl
  | sort u => simp only [Expr.instL, VLevel.inst_id h]
  | const c us =>
    simp only [Expr.instL]
    congr 1
    exact List.map_id''' _ fun l hl => VLevel.inst_id (h l hl)
  | app f a ihf iha => simp only [Expr.instL, ihf h.1, iha h.2]
  | lam t b iht ihb | forallE t b iht ihb => simp only [Expr.instL, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb => simp only [Expr.instL, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj _ _ s ihs => simp only [Expr.instL, ihs h]

theorem LevelWF.mono {U U' : Nat} (hU : U ≤ U') {e : Expr} (h : e.LevelWF U) : e.LevelWF U' := by
  induction e with
  | bvar | lit => trivial
  | sort u => exact VLevel.WF.mono hU h
  | const c us => exact fun l hl => VLevel.WF.mono hU (h l hl)
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ s ihs => exact ihs h

theorem levelWF_liftN {U : Nat} (e : Expr) (n k : Nat) : (e.liftN n k).LevelWF U ↔ e.LevelWF U := by
  induction e generalizing k with
  | bvar i => rw [liftN_bvar]; exact ⟨fun _ => trivial, fun _ => trivial⟩
  | app f a ihf iha => simp only [liftN, LevelWF, ihf, iha]
  | lam t b iht ihb | forallE t b iht ihb => simp only [liftN, LevelWF, iht, ihb]
  | letE t v b iht ihv ihb => simp only [liftN, LevelWF, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [liftN, LevelWF, ihs]
  | sort | const | lit => exact Iff.rfl

theorem LevelWF.inst {U : Nat} {B a : Expr} (hB : B.LevelWF U) (ha : a.LevelWF U) (k : Nat) :
    (B.inst a k).LevelWF U := by
  induction B generalizing k with
  | bvar i =>
    rw [inst_bvar]
    split
    · trivial
    · split
      · exact (levelWF_liftN a k 0).mpr ha
      · trivial
  | app f a' ihf iha => exact ⟨ihf hB.1 k, iha hB.2 k⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht hB.1 k, ihb hB.2 (k + 1)⟩
  | letE t v b iht ihv ihb => exact ⟨iht hB.1 k, ihv hB.2.1 k, ihb hB.2.2 (k + 1)⟩
  | proj _ _ s ihs => exact ihs hB k
  | sort | const | lit => exact hB

/-- Universe-level instantiation leaves the occurrence test unchanged. -/
theorem hasLooseBVar_instL (ls : List VLevel) (e : Expr) (i : Nat) :
    (e.instL ls).hasLooseBVar i = e.hasLooseBVar i := by
  induction e generalizing i with
  | app f a ihf iha => simp only [instL, hasLooseBVar, ihf, iha]
  | lam t b iht ihb | forallE t b iht ihb => simp only [instL, hasLooseBVar, iht, ihb]
  | letE t v b iht ihv ihb => simp only [instL, hasLooseBVar, iht, ihv, ihb]
  | proj _ _ s ihs => simp only [instL, hasLooseBVar, ihs]
  | bvar | sort | const | lit => rfl

/-! ## 7. Application spines -/

/-- `f a₁ … aₙ` (lean4lean's `VExpr.appN`). -/
def appN (f : Expr) : List Expr → Expr
  | [] => f
  | a :: as => (f.app a).appN as

/-- A map that commutes with application commutes with application spines. -/
theorem appN_hom (f : Expr → Expr) (hf : ∀ x y, f (.app x y) = .app (f x) (f y)) :
    ∀ (h : Expr) (args : List Expr), f (h.appN args) = (f h).appN (args.map f)
  | _, [] => rfl
  | h, a :: as => by
    have ih := appN_hom f hf (.app h a) as
    simp only [appN, List.map_cons] at ih ⊢
    rw [ih, hf]

theorem liftN_appN (h : Expr) (args : List Expr) (n k : Nat) :
    (h.appN args).liftN n k = (h.liftN n k).appN (args.map (·.liftN n k)) :=
  appN_hom (fun e => e.liftN n k) (fun _ _ => rfl) h args

theorem inst_appN (h : Expr) (args : List Expr) (e₀ : Expr) (k : Nat) :
    (h.appN args).inst e₀ k = (h.inst e₀ k).appN (args.map (·.inst e₀ k)) :=
  appN_hom (fun e => e.inst e₀ k) (fun _ _ => rfl) h args

theorem instL_appN (h : Expr) (args : List Expr) (ls : List VLevel) :
    (h.appN args).instL ls = (h.instL ls).appN (args.map (·.instL ls)) :=
  appN_hom (fun e => e.instL ls) (fun _ _ => rfl) h args

end Expr

/-- A default value fixed by a map does not disturb `getD`. -/
theorem getD_map_fix {α : Type} (f : α → α) (l : List α) (d : α) (hd : f d = d) (k : Nat) :
    (l.map f).getD k d = f (l.getD k d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hd]

/-- A map commuting with projections, on parameters followed by projections of `s`. -/
theorem projArgs_map (f : Expr → Expr) (tn : Name) (params : List Expr) (i : Nat) (s : Expr)
    (hf : ∀ j, f (.proj tn j s) = .proj tn j (f s)) :
    (params ++ (List.range i).map (fun j => Expr.proj tn j s)).map f =
      params.map f ++ (List.range i).map (fun j => Expr.proj tn j (f s)) := by
  rw [List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact hf j

/-! ## 8. Literals -/

/-- A natural-number literal as the kernel expands it into constructors: `Nat.zero`, or
`Nat.succ` applied to the literal below. -/
def natLitToConstructor : Nat → Expr
  | 0 => .const natZeroName []
  | k + 1 => .app (.const natSuccName []) (.lit (.natVal k))

/-- The characters of a string literal, as the list `List.cons.{0} Char (Char.ofNat c) …
List.nil.{0} Char`. -/
def charListToConstructor (cs : List Char) : Expr :=
  cs.foldr (fun c acc =>
    .app (.app (.app (.const listConsName [.zero]) (.const charName []))
      (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) acc)
    (.app (.const listNilName [.zero]) (.const charName []))

/-- A string literal as the kernel expands it: `String.ofList` applied to its characters. -/
def strLitToConstructor (s : String) : Expr :=
  .app (.const stringOfListName []) (charListToConstructor s.toList)

/-- `List Char`, the type of a string literal's characters. -/
def listCharTy : Expr := .app (.const listName [.zero]) (.const charName [])

theorem natLitToConstructor_closed (n k : Nat) : (natLitToConstructor n).ClosedN k := by
  cases n with
  | zero => trivial
  | succ m => exact ⟨trivial, trivial⟩

theorem charListToConstructor_closed (cs : List Char) (k : Nat) :
    (charListToConstructor cs).ClosedN k := by
  induction cs with
  | nil => exact ⟨trivial, trivial⟩
  | cons c cs ih => exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ih⟩

theorem strLitToConstructor_closed (s : String) (k : Nat) : (strLitToConstructor s).ClosedN k :=
  ⟨trivial, charListToConstructor_closed _ k⟩

theorem instL_natLitToConstructor (ls : List VLevel) (n : Nat) :
    (natLitToConstructor n).instL ls = natLitToConstructor n := by
  cases n <;> rfl

theorem instL_charListToConstructor (ls : List VLevel) (cs : List Char) :
    (charListToConstructor cs).instL ls = charListToConstructor cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [charListToConstructor, List.foldr_cons] at ih ⊢
    simp only [Expr.instL, List.map_cons, List.map_nil, VLevel.inst, ih]

theorem instL_strLitToConstructor (ls : List VLevel) (s : String) :
    (strLitToConstructor s).instL ls = strLitToConstructor s := by
  simp only [strLitToConstructor, Expr.instL, List.map_nil, instL_charListToConstructor]

/-! ## 9. Equality up to universe-level equivalence -/

/-- `e` and `e'` are the same term, with equivalent universe levels at their sorts and
constants. -/
inductive EqUpToLevels : Expr → Expr → Prop
  | bvar (i : Nat) : EqUpToLevels (.bvar i) (.bvar i)
  | sort {u v : VLevel} : u ≈ v → EqUpToLevels (.sort u) (.sort v)
  | const (c : Name) {us vs : List VLevel} :
      List.Forall₂ (· ≈ ·) us vs → EqUpToLevels (.const c us) (.const c vs)
  | app {f f' a a' : Expr} : EqUpToLevels f f' → EqUpToLevels a a' →
      EqUpToLevels (.app f a) (.app f' a')
  | lam {A A' b b' : Expr} : EqUpToLevels A A' → EqUpToLevels b b' →
      EqUpToLevels (.lam A b) (.lam A' b')
  | forallE {A A' b b' : Expr} : EqUpToLevels A A' → EqUpToLevels b b' →
      EqUpToLevels (.forallE A b) (.forallE A' b')
  | letE {A A' v v' b b' : Expr} : EqUpToLevels A A' → EqUpToLevels v v' → EqUpToLevels b b' →
      EqUpToLevels (.letE A v b) (.letE A' v' b')
  | lit (l : _root_.Lean.Literal) : EqUpToLevels (.lit l) (.lit l)
  | proj (t : Name) (i : Nat) {s s' : Expr} : EqUpToLevels s s' →
      EqUpToLevels (.proj t i s) (.proj t i s')

theorem forall₂_equiv_refl : ∀ us : List VLevel, List.Forall₂ (· ≈ ·) us us
  | [] => .nil
  | _ :: us => .cons rfl (forall₂_equiv_refl us)

theorem EqUpToLevels.refl : ∀ e : Expr, EqUpToLevels e e
  | .bvar i => .bvar i
  | .sort _ => .sort rfl
  | .const c us => .const c (forall₂_equiv_refl us)
  | .app f a => .app (refl f) (refl a)
  | .lam A b => .lam (refl A) (refl b)
  | .forallE A b => .forallE (refl A) (refl b)
  | .letE A v b => .letE (refl A) (refl v) (refl b)
  | .lit l => .lit l
  | .proj t i s => .proj t i (refl s)

theorem EqUpToLevels.symm {e e' : Expr} (h : EqUpToLevels e e') : EqUpToLevels e' e := by
  induction h with
  | bvar i => exact .bvar i
  | sort h => exact .sort (VLevel.equiv_def'.mpr (VLevel.equiv_def'.mp h).symm)
  | const c h => exact .const c (h.flip.imp fun _ _ h' => VLevel.equiv_def'.mpr
      (VLevel.equiv_def'.mp h').symm)
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihb => exact .forallE ihA ihb
  | letE _ _ _ ihA ihv ihb => exact .letE ihA ihv ihb
  | lit l => exact .lit l
  | proj t i _ ihs => exact .proj t i ihs

/-! ## 10. lean4lean's terms inside `Expr` -/

/-- lean4lean's terms are the expressions without `let`, literals and projections. -/
def ofV : VExpr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (ofV f) (ofV a)
  | .lam A b => .lam (ofV A) (ofV b)
  | .forallE A b => .forallE (ofV A) (ofV b)

/-- The erasure to lean4lean, defined exactly on the expressions without `let`, literals and
projections. -/
def toV : Expr → Option VExpr
  | .bvar i => some (.bvar i)
  | .sort u => some (.sort u)
  | .const c us => some (.const c us)
  | .app f a => do pure (.app (← toV f) (← toV a))
  | .lam A b => do pure (.lam (← toV A) (← toV b))
  | .forallE A b => do pure (.forallE (← toV A) (← toV b))
  | .letE .. | .lit _ | .proj .. => none

theorem toV_ofV : ∀ v : VExpr, toV (ofV v) = some v
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a => by simp [ofV, toV, toV_ofV f, toV_ofV a]
  | .lam A b => by simp [ofV, toV, toV_ofV A, toV_ofV b]
  | .forallE A b => by simp [ofV, toV, toV_ofV A, toV_ofV b]

/-- The erasure of a binary node, as a statement about its two children. -/
theorem toV_bind2 {f a : Expr} {g : VExpr → VExpr → VExpr} {v : VExpr}
    (h : (do pure (g (← toV f) (← toV a)) : Option VExpr) = some v) :
    ∃ vf va, toV f = some vf ∧ toV a = some va ∧ v = g vf va := by
  simp only [bind, Option.bind, pure] at h
  cases hf : toV f with
  | none => simp [hf] at h
  | some vf =>
    cases ha : toV a with
    | none => simp [hf, ha] at h
    | some va =>
      simp only [hf, ha, Option.some.injEq] at h
      exact ⟨vf, va, rfl, rfl, h.symm⟩

/-- An expression erases exactly when it is lean4lean's term. -/
theorem eq_ofV_of_toV : ∀ {e : Expr} {v : VExpr}, toV e = some v → e = ofV v
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h => by
    simp only [toV, Option.some.injEq] at h; subst h; rfl
  | .app f a, _, h => by
    obtain ⟨vf, va, hf, ha, rfl⟩ := toV_bind2 h
    simp [ofV, eq_ofV_of_toV hf, eq_ofV_of_toV ha]
  | .lam A b, _, h => by
    obtain ⟨vA, vb, hA, hb, rfl⟩ := toV_bind2 h
    simp [ofV, eq_ofV_of_toV hA, eq_ofV_of_toV hb]
  | .forallE A b, _, h => by
    obtain ⟨vA, vb, hA, hb, rfl⟩ := toV_bind2 h
    simp [ofV, eq_ofV_of_toV hA, eq_ofV_of_toV hb]
  | .letE .., _, h | .lit _, _, h | .proj .., _, h => by simp [toV] at h

theorem toV_eq_some {e : Expr} {v : VExpr} : toV e = some v ↔ e = ofV v :=
  ⟨eq_ofV_of_toV, fun h => h ▸ toV_ofV v⟩

theorem ofV_injective {v v' : VExpr} (h : ofV v = ofV v') : v = v' := by
  have := toV_ofV v
  rw [h, toV_ofV] at this
  exact (Option.some.inj this).symm

theorem ofV_liftN (n : Nat) : ∀ (v : VExpr) (k : Nat), ofV (v.liftN n k) = (ofV v).liftN n k
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by simp only [VExpr.liftN, ofV, Expr.liftN, ofV_liftN n f, ofV_liftN n a]
  | .lam A b, k => by simp only [VExpr.liftN, ofV, Expr.liftN, ofV_liftN n A, ofV_liftN n b]
  | .forallE A b, k => by simp only [VExpr.liftN, ofV, Expr.liftN, ofV_liftN n A, ofV_liftN n b]

theorem ofV_lift (v : VExpr) : ofV v.lift = (ofV v).lift := ofV_liftN 1 v 0

theorem ofV_inst (a : VExpr) : ∀ (v : VExpr) (k : Nat), ofV (v.inst a k) = (ofV v).inst (ofV a) k
  | .bvar i, k => by
    show ofV (VExpr.instVar i a k) = Expr.instVar i (ofV a) k
    unfold VExpr.instVar Expr.instVar
    split
    · rfl
    · split
      · exact ofV_liftN k a 0
      · rfl
  | .sort _, _ | .const _ _, _ => rfl
  | .app f b, k => by simp only [VExpr.inst, ofV, Expr.inst, ofV_inst a f, ofV_inst a b]
  | .lam A b, k => by simp only [VExpr.inst, ofV, Expr.inst, ofV_inst a A, ofV_inst a b]
  | .forallE A b, k => by simp only [VExpr.inst, ofV, Expr.inst, ofV_inst a A, ofV_inst a b]

theorem ofV_instL (ls : List VLevel) : ∀ v : VExpr, ofV (v.instL ls) = (ofV v).instL ls
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a => by simp only [VExpr.instL, ofV, Expr.instL, ofV_instL ls f, ofV_instL ls a]
  | .lam A b => by simp only [VExpr.instL, ofV, Expr.instL, ofV_instL ls A, ofV_instL ls b]
  | .forallE A b => by simp only [VExpr.instL, ofV, Expr.instL, ofV_instL ls A, ofV_instL ls b]

theorem ofV_appN : ∀ (h : VExpr) (args : List VExpr), ofV (h.appN args) = (ofV h).appN (args.map
    ofV)
  | _, [] => rfl
  | h, a :: as => by
    simp only [VExpr.appN, Expr.appN, List.map_cons]
    exact ofV_appN (.app h a) as

theorem levelWF_ofV {U : Nat} : ∀ v : VExpr, (ofV v).LevelWF U ↔ v.LevelWF U
  | .bvar _ | .sort _ | .const _ _ => Iff.rfl
  | .app f a => by simp only [ofV, Expr.LevelWF, VExpr.LevelWF, levelWF_ofV f, levelWF_ofV a]
  | .lam A b => by simp only [ofV, Expr.LevelWF, VExpr.LevelWF, levelWF_ofV A, levelWF_ofV b]
  | .forallE A b => by simp only [ofV, Expr.LevelWF, VExpr.LevelWF, levelWF_ofV A, levelWF_ofV b]

theorem closedN_ofV : ∀ (v : VExpr) (k : Nat), (ofV v).ClosedN k ↔ v.ClosedN k
  | .bvar _, _ | .sort _, _ | .const _ _, _ => Iff.rfl
  | .app f a, k => by simp only [ofV, Expr.ClosedN, VExpr.ClosedN, closedN_ofV f, closedN_ofV a]
  | .lam A b, k => by simp only [ofV, Expr.ClosedN, VExpr.ClosedN, closedN_ofV A, closedN_ofV b]
  | .forallE A b, k => by
    simp only [ofV, Expr.ClosedN, VExpr.ClosedN, closedN_ofV A, closedN_ofV b]

theorem toV_liftN {e : Expr} {v : VExpr} (h : toV e = some v) (n k : Nat) :
    toV (e.liftN n k) = some (v.liftN n k) := by
  rw [toV_eq_some.mp h, ← ofV_liftN, toV_ofV]

theorem toV_inst {e a : Expr} {v va : VExpr} (h : toV e = some v) (ha : toV a = some va) (k : Nat) :
    toV (e.inst a k) = some (v.inst va k) := by
  rw [toV_eq_some.mp h, toV_eq_some.mp ha, ← ofV_inst, toV_ofV]

theorem toV_instL {e : Expr} {v : VExpr} (h : toV e = some v) (ls : List VLevel) :
    toV (e.instL ls) = some (v.instL ls) := by
  rw [toV_eq_some.mp h, ← ofV_instL, toV_ofV]

theorem levelWF_of_toV {U : Nat} {e : Expr} {v : VExpr} (h : toV e = some v) :
    e.LevelWF U ↔ v.LevelWF U := by
  rw [toV_eq_some.mp h]; exact levelWF_ofV v

/-! ## 11. Deciding equality -/

/-- Equality of names, by structural recursion. -/
def nameEqB : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str q t => decide (s = t) && nameEqB p q
  | .num p m, .num q n => decide (m = n) && nameEqB p q
  | _, _ => false

theorem nameEqB_iff : ∀ {a b : Name}, nameEqB a b = true ↔ a = b
  | .anonymous, .anonymous => by simp [nameEqB]
  | .str p s, .str q t => by simp [nameEqB, nameEqB_iff (a := p) (b := q), and_comm]
  | .num p m, .num q n => by simp [nameEqB, nameEqB_iff (a := p) (b := q), and_comm]
  | .anonymous, .str _ _ | .anonymous, .num _ _ | .str _ _, .anonymous | .str _ _, .num _ _
  | .num _ _, .anonymous | .num _ _, .str _ _ => by simp [nameEqB]

/-- Distinct names, compared through `nameEqB`. -/
def namesNodupB : List Name → Bool
  | [] => true
  | n :: ns => !ns.any (nameEqB n) && namesNodupB ns

theorem not_mem_of_any_nameEqB {n : Name} {ns : List Name} (h : ns.any (nameEqB n) = false) :
    n ∉ ns := fun hn => by
  rw [List.any_eq_false] at h
  exact h n hn (nameEqB_iff.mpr rfl)

theorem nodup_of_namesNodupB : ∀ {ns : List Name}, namesNodupB ns = true → ns.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    rw [namesNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_any_nameEqB h.1, nodup_of_namesNodupB h.2⟩

/-- Equality of literals. -/
def litEqB : Lean.Literal → Lean.Literal → Bool
  | .natVal m, .natVal n => decide (m = n)
  | .strVal s, .strVal t => decide (s = t)
  | _, _ => false

theorem litEqB_iff : ∀ {a b : Lean.Literal}, litEqB a b = true ↔ a = b
  | .natVal _, .natVal _ | .strVal _, .strVal _ => by simp [litEqB]
  | .natVal _, .strVal _ | .strVal _, .natVal _ => by simp [litEqB]

/-- Equality of terms, by structural recursion. -/
def Expr.eqB : Expr → Expr → Bool
  | .bvar i, .bvar j => decide (i = j)
  | .sort u, .sort v => decide (u = v)
  | .const c us, .const d vs => nameEqB c d && decide (us = vs)
  | .app f a, .app g b => f.eqB g && a.eqB b
  | .lam A b, .lam A' b' => A.eqB A' && b.eqB b'
  | .forallE A b, .forallE A' b' => A.eqB A' && b.eqB b'
  | .letE A v b, .letE A' v' b' => A.eqB A' && v.eqB v' && b.eqB b'
  | .lit l, .lit l' => litEqB l l'
  | .proj t i s, .proj t' i' s' => nameEqB t t' && decide (i = i') && s.eqB s'
  | _, _ => false

theorem Expr.eqB_iff : ∀ {a b : Expr}, a.eqB b = true ↔ a = b
  | .bvar _, .bvar _ | .sort _, .sort _ => by simp [eqB]
  | .const _ _, .const _ _ => by simp [eqB, nameEqB_iff]
  | .app f a, .app g b => by simp [eqB, eqB_iff (a := f) (b := g), eqB_iff (a := a) (b := b)]
  | .lam A b, .lam A' b' => by simp [eqB, eqB_iff (a := A) (b := A'), eqB_iff (a := b) (b := b')]
  | .forallE A b, .forallE A' b' => by
    simp [eqB, eqB_iff (a := A) (b := A'), eqB_iff (a := b) (b := b')]
  | .letE A v b, .letE A' v' b' => by
    simp [eqB, eqB_iff (a := A) (b := A'), eqB_iff (a := v) (b := v'), eqB_iff (a := b) (b := b'),
      and_assoc]
  | .lit _, .lit _ => by simp [eqB, litEqB_iff]
  | .proj _ _ s, .proj _ _ s' => by simp [eqB, nameEqB_iff, eqB_iff (a := s) (b := s'), and_assoc]
  | .bvar _, .sort _ | .bvar _, .const _ _ | .bvar _, .app _ _ | .bvar _, .lam _ _
  | .bvar _, .forallE _ _ | .bvar _, .letE _ _ _ | .bvar _, .lit _ | .bvar _, .proj _ _ _
  | .sort _, .bvar _ | .sort _, .const _ _ | .sort _, .app _ _ | .sort _, .lam _ _
  | .sort _, .forallE _ _ | .sort _, .letE _ _ _ | .sort _, .lit _ | .sort _, .proj _ _ _
  | .const _ _, .bvar _ | .const _ _, .sort _ | .const _ _, .app _ _ | .const _ _, .lam _ _
  | .const _ _, .forallE _ _ | .const _ _, .letE _ _ _ | .const _ _, .lit _
  | .const _ _, .proj _ _ _
  | .app _ _, .bvar _ | .app _ _, .sort _ | .app _ _, .const _ _ | .app _ _, .lam _ _
  | .app _ _, .forallE _ _ | .app _ _, .letE _ _ _ | .app _ _, .lit _ | .app _ _, .proj _ _ _
  | .lam _ _, .bvar _ | .lam _ _, .sort _ | .lam _ _, .const _ _ | .lam _ _, .app _ _
  | .lam _ _, .forallE _ _ | .lam _ _, .letE _ _ _ | .lam _ _, .lit _ | .lam _ _, .proj _ _ _
  | .forallE _ _, .bvar _ | .forallE _ _, .sort _ | .forallE _ _, .const _ _
  | .forallE _ _, .app _ _ | .forallE _ _, .lam _ _ | .forallE _ _, .letE _ _ _
  | .forallE _ _, .lit _ | .forallE _ _, .proj _ _ _
  | .letE _ _ _, .bvar _ | .letE _ _ _, .sort _ | .letE _ _ _, .const _ _
  | .letE _ _ _, .app _ _ | .letE _ _ _, .lam _ _ | .letE _ _ _, .forallE _ _
  | .letE _ _ _, .lit _ | .letE _ _ _, .proj _ _ _
  | .lit _, .bvar _ | .lit _, .sort _ | .lit _, .const _ _ | .lit _, .app _ _ | .lit _, .lam _ _
  | .lit _, .forallE _ _ | .lit _, .letE _ _ _ | .lit _, .proj _ _ _
  | .proj _ _ _, .bvar _ | .proj _ _ _, .sort _ | .proj _ _ _, .const _ _
  | .proj _ _ _, .app _ _ | .proj _ _ _, .lam _ _ | .proj _ _ _, .forallE _ _
  | .proj _ _ _, .letE _ _ _ | .proj _ _ _, .lit _ => by simp [eqB]

instance : DecidableEq Expr := fun _ _ => decidable_of_iff _ Expr.eqB_iff

end Mettapedia.Languages.Lean.Spec
