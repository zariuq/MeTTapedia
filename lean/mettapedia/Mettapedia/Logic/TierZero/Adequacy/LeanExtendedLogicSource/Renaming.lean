module

public import Mettapedia.Languages.Lean.Spec.Telescope
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Terms

/-!
# Renaming the specification's terms

The specification's terms (`Spec.Expr`), with `let`, literals and projections, are a kind of terms for the page's
patterns (`Terms Expr`). A renaming of their variables is lifted under each binder (`renameExpr`). Lifting is a
renaming (`lift_eq`), renaming commutes with instantiation (`renameExpr_inst`), with the application to several
arguments (`renameExpr_appN`) and with the substitution of arguments for the variables of a telescope
(`renameExpr_substArgs`), and it fixes closed terms (`renameExpr_closed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean4Lean (VLevel liftVar)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec

/-- A renaming of de Bruijn variables, lifted under each binder. -/
def renameExpr (f : ℕ → ℕ) : Expr → Expr
  | .bvar i => .bvar (f i)
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app g a => .app (renameExpr f g) (renameExpr f a)
  | .lam A b => .lam (renameExpr f A) (renameExpr (liftK 1 f) b)
  | .forallE A b => .forallE (renameExpr f A) (renameExpr (liftK 1 f) b)
  | .letE A v b => .letE (renameExpr f A) (renameExpr f v) (renameExpr (liftK 1 f) b)
  | .lit l => .lit l
  | .proj S i e => .proj S i (renameExpr f e)

theorem renameExpr_id (e : Expr) : renameExpr (fun i => i) e = e := by
  induction e with
  | app g a ihg iha => rw [renameExpr, ihg, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => rw [renameExpr, liftK_id, ihA, ihb]
  | letE A v b ihA ihv ihb => rw [renameExpr, liftK_id, ihA, ihv, ihb]
  | proj S i e ih => rw [renameExpr, ih]
  | bvar | sort | const | lit => rfl

theorem renameExpr_comp (f g : ℕ → ℕ) (e : Expr) :
    renameExpr (fun i => g (f i)) e = renameExpr g (renameExpr f e) := by
  induction e generalizing f g with
  | app h a ihh iha => simp only [renameExpr, ihh f g, iha f g]
  | lam A b ihA ihb | forallE A b ihA ihb => simp only [renameExpr, liftK_comp, ihA f g, ihb (liftK 1 f) (liftK 1 g)]
  | letE A v b ihA ihv ihb => simp only [renameExpr, liftK_comp, ihA f g, ihv f g, ihb (liftK 1 f) (liftK 1 g)]
  | proj S i e ih => simp only [renameExpr, ih f g]
  | bvar | sort | const | lit => rfl

/-- The specification's lifting is a renaming. -/
theorem liftN_eq (n : ℕ) (e : Expr) (k : ℕ) : e.liftN n k = renameExpr (liftK k (· + n)) e := by
  induction e generalizing k with
  | bvar i =>
    show Expr.bvar (liftVar n i k) = Expr.bvar (liftK k (· + n) i)
    unfold liftVar liftK
    by_cases h : i < k
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      exact congrArg Expr.bvar (show n + i = i - k + n + k by omega)
  | app g a ihg iha => simp only [Expr.liftN, renameExpr, ihg, iha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [Expr.liftN, renameExpr, ihA, ihb, liftK_liftK, Nat.add_comm 1 k]
  | letE A v b ihA ihv ihb => simp only [Expr.liftN, renameExpr, ihA, ihv, ihb, liftK_liftK, Nat.add_comm 1 k]
  | proj S i e ih => simp only [Expr.liftN, renameExpr, ih]
  | sort | const | lit => rfl

theorem lift_eq (e : Expr) : e.lift = renameExpr (· + 1) e := by rw [Expr.lift, liftN_eq, liftK_zero]

theorem renameExpr_liftN (f : ℕ → ℕ) (k : ℕ) (a : Expr) :
    renameExpr (liftK k f) (a.liftN k) = (renameExpr f a).liftN k := by
  rw [liftN_eq, liftN_eq, liftK_zero, ← renameExpr_comp, ← renameExpr_comp]
  exact congrArg (renameExpr · a) (funext (liftK_add k f))

/-- **Renaming commutes with instantiation**, the renaming lifted past the instantiated variable. -/
theorem renameExpr_inst (f : ℕ → ℕ) (e a : Expr) (k : ℕ) :
    renameExpr (liftK k f) (e.inst a k) = (renameExpr (liftK (k + 1) f) e).inst (renameExpr f a) k := by
  induction e generalizing k with
  | bvar i =>
    show renameExpr (liftK k f) (Expr.instVar i a k) = Expr.instVar (liftK (k + 1) f i) (renameExpr f a) k
    unfold Expr.instVar
    by_cases h : i < k
    · rw [ite_eq_left h, liftK_lt (show i < k + 1 by omega), ite_eq_left h]
      simp only [renameExpr, liftK_lt h]
    · rw [ite_eq_right h]
      by_cases h' : i = k
      · subst h'
        rw [ite_eq_left rfl, liftK_lt (show i < i + 1 by omega), ite_eq_right h, ite_eq_left rfl]
        exact renameExpr_liftN f i a
      · have moved : liftK (k + 1) f i = f (i - (k + 1)) + (k + 1) := by
          unfold liftK
          rw [ite_eq_right (by omega)]
        rw [ite_eq_right h', moved, ite_eq_right (by omega), ite_eq_right (by omega)]
        show Expr.bvar (liftK k f (i - 1)) = _
        unfold liftK
        rw [ite_eq_right (by omega), show i - 1 - k = i - (k + 1) by omega]
        exact congrArg Expr.bvar (by omega)
  | app g x ihg ihx => simp only [Expr.inst, renameExpr, ihg, ihx]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    simp only [Expr.inst, renameExpr, ihA, liftK_liftK]
    rw [Nat.add_comm 1 k, ihb (k + 1), Nat.add_comm 1 (k + 1)]
  | letE A v b ihA ihv ihb =>
    simp only [Expr.inst, renameExpr, ihA, ihv, liftK_liftK]
    rw [Nat.add_comm 1 k, ihb (k + 1), Nat.add_comm 1 (k + 1)]
  | proj S i e ih => simp only [Expr.inst, renameExpr, ih]
  | sort | const | lit => rfl

/-- A body lifted past a new variable, at this variable. -/
theorem inst_lift_bvar (e : Expr) (k : ℕ) : (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.liftN_bvar]
    by_cases h : i < k + 1
    · rw [ite_eq_left h, Expr.inst_bvar]
      by_cases h' : i < k
      · rw [ite_eq_left h']
      · obtain rfl : i = k := by omega
        rw [ite_eq_right h', ite_eq_left rfl, Expr.liftN_bvar, ite_eq_right (Nat.not_lt_zero 0)]
        exact congrArg Expr.bvar (by omega)
    · rw [ite_eq_right h, Expr.inst_bvar, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact congrArg Expr.bvar (by omega)
  | app g a ihg iha => simp only [Expr.liftN, Expr.inst, ihg, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp only [Expr.liftN, Expr.inst, ihA, ihb]
  | letE A v b ihA ihv ihb => simp only [Expr.liftN, Expr.inst, ihA, ihv, ihb]
  | proj S i e ih => simp only [Expr.liftN, Expr.inst, ih]
  | sort | const | lit => rfl

/-- **The specification's terms**, with `let`. -/
instance : Terms Expr where
  bvar := .bvar
  sort := .sort
  app := .app
  lam := .lam
  pi := .forallE
  letE := some fun v A b => .letE A v b
  rename := renameExpr
  inst b t := b.inst t
  rename_id := renameExpr_id
  rename_comp := renameExpr_comp
  rename_bvar _ _ := rfl
  rename_sort _ _ := rfl
  rename_app _ _ _ := rfl
  rename_lam _ _ _ := rfl
  rename_pi _ _ _ := rfl
  rename_letE make h _ _ _ _ := by
    obtain rfl := Option.some.inj h
    rfl
  rename_inst f b t := by simpa only [liftK_zero] using renameExpr_inst f b t 0
  inst_open b := by
    rw [← liftN_eq]
    exact inst_lift_bvar b 0

/-! ## Closed terms, applications and telescopes -/

/-- A term closed below `k` is fixed by every renaming lifted under `k` variables. -/
theorem renameExpr_closedN (f : ℕ → ℕ) (e : Expr) (k : ℕ) (h : e.ClosedN k) : renameExpr (liftK k f) e = e := by
  induction e generalizing k with
  | bvar i => simp only [renameExpr, liftK_lt (show i < k from h)]
  | app g a ihg iha => rw [renameExpr, ihg k h.1, iha k h.2]
  | lam A b ihA ihb | forallE A b ihA ihb =>
    rw [renameExpr, ihA k h.1, liftK_liftK, Nat.add_comm, ihb (k + 1) h.2]
  | letE A v b ihA ihv ihb =>
    rw [renameExpr, ihA k h.1, ihv k h.2.1, liftK_liftK, Nat.add_comm, ihb (k + 1) h.2.2]
  | proj S i e ih => rw [renameExpr, ih k h]
  | sort | const | lit => rfl

/-- A closed term is fixed by every renaming. -/
theorem renameExpr_closed (f : ℕ → ℕ) {e : Expr} (h : e.ClosedN 0) : renameExpr f e = e := by
  simpa only [liftK_zero] using renameExpr_closedN f e 0 h

theorem renameExpr_appN (f : ℕ → ℕ) (h : Expr) (args : List Expr) :
    renameExpr f (h.appN args) = (renameExpr f h).appN (args.map (renameExpr f)) :=
  Expr.appN_hom (renameExpr f) (fun _ _ => rfl) h args

/-- Renaming a term in which arguments are put in for the variables of a telescope. -/
theorem renameExpr_substArgs (f : ℕ → ℕ) : ∀ (args : List Expr) (B : Expr),
    renameExpr f (B.substArgs args) = (renameExpr (liftK args.length f) B).substArgs (args.map (renameExpr f))
  | [], B => by rw [Expr.substArgs_nil, List.length_nil, liftK_zero]; rfl
  | a :: args, B => by
    rw [Expr.substArgs_cons, renameExpr_substArgs f args, renameExpr_inst, List.map_cons, Expr.substArgs_cons,
      List.length_map, List.length_cons]

/-- In a term closed over the telescope only the arguments are renamed. -/
theorem renameExpr_substArgs_closed (f : ℕ → ℕ) (args : List Expr) {B : Expr} (h : B.ClosedN args.length) :
    renameExpr f (B.substArgs args) = B.substArgs (args.map (renameExpr f)) := by
  rw [renameExpr_substArgs, renameExpr_closedN f B _ h]

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
