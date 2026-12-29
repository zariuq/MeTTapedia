module

public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction
public import Mettapedia.Languages.Lean.Spec.NatLitArith

/-!
# Arithmetic of functions in an open context

Only the representation of natural numbers is fixed. Arithmetic functions and their helpers can be local or compound terms. All operation laws must be justified by the same revision, safety level and surrounding context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.LiteralFunctions

open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)
open NatLitArith (litE natE zeroE succE succC binTy boolLit boolE)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g x y a b z i : Expr} {R : Name}

def apply₂ (f x y : Expr) := Expr.app (.app f x) y
def call (f : Expr) (m n : Nat) := apply₂ f (litE m) (litE n)

abbrev HasBinary (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f : Expr) (R : Name) := Derives t U s Γ f f (binTy (.const R []))

structure Basis (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Prop where
  closed : EnvClosed t.visible t.equations
  nat : t.visible.lookup natName = some natInductInfo
  zero : Derives t U s Γ zeroE zeroE natE
  succ : Derives t U s Γ succC succC (.forallE natE natE)

theorem congruence (fn : HasBinary t U s Γ f R)
    (left : Derives t U s Γ x a natE) (right : Derives t U s Γ y b natE) :
    Derives t U s Γ (apply₂ f x y) (apply₂ f a b) (.const R []) :=
  .appDF (.appDF fn left) right

theorem unary (fn : Derives t U s Γ f f (.forallE natE natE))
    (ok : Derives t U s Γ x y natE) :
    Derives t U s Γ (.app f x) (.app f y) natE := .appDF fn ok

theorem Basis.under (ok : Basis t U s Γ) : Basis t U s (.cdecl natE :: Γ) where
  closed := ok.closed
  nat := ok.nat
  zero := ok.zero.weak ok.closed _
  succ := ok.succ.weak ok.closed _

theorem Basis.constructor (ok : Basis t U s Γ) (n : Nat) :
    Derives t U s Γ (litE n) (natLitToConstructor n) natE := by
  induction n with
  | zero => exact .natLitDF ok.nat ok.zero
  | succ n ih =>
    exact .natLitDF ok.nat (unary ok.succ (.trans ih (.symm ih)))

theorem Basis.numeral (ok : Basis t U s Γ) (n : Nat) :
    Derives t U s Γ (litE n) (litE n) natE :=
  .trans (ok.constructor n) (.symm (ok.constructor n))

/-- The newer binder is discharged first. The evidence on its
right can refer to the older binder. -/
theorem Basis.two (ok : Basis t U s Γ) {T : Expr}
    (law : Derives t U s (.cdecl natE :: .cdecl natE :: Γ) x y T) (m n : Nat) :
    Derives t U s Γ ((x.inst (litE n)).inst (litE m))
      ((y.inst (litE n)).inst (litE m)) ((T.inst (litE n)).inst (litE m)) :=
  (law.inst_cdecl ok.closed (ok.under.numeral n)).inst_cdecl ok.closed (ok.numeral m)

def current (f : Expr) := apply₂ f.lift.lift (.bvar 1) (.bvar 0)
def following (f : Expr) := apply₂ f.lift.lift (.bvar 1) (succE (.bvar 0))
def start (f : Expr) := apply₂ f.lift (.bvar 0) zeroE
def supply (i : Expr) (m n : Nat) := (i.inst (litE n)).inst (litE m)

theorem supply_lifted (f : Expr) (m n : Nat) : supply f.lift.lift m n = f := by
  unfold supply
  rw [Expr.inst_lift_self,Expr.inst_lift_self]

theorem supply_call (f : Expr) (m n : Nat) : supply (current f) m n = call f m n := by
  change apply₂ (supply f.lift.lift m n) (litE m) (litE n) = _
  rw [supply_lifted]
  rfl

theorem supply_step (f : Expr) (m n : Nat) :
    supply (following f) m n = apply₂ f (litE m) (succE (litE n)) := by
  change apply₂ (supply f.lift.lift m n) (litE m) (succE (litE n)) = _
  rw [supply_lifted]

theorem supply_start (f : Expr) (m : Nat) : (start f).inst (litE m) = apply₂ f (litE m) zeroE := by
  change apply₂ (f.lift.inst (litE m)) (litE m) zeroE = _
  rw [Expr.inst_lift_self]

/-- These are equations in the actual context, so the function
need not be a constant or even closed. -/
structure Recursion (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f z i : Expr) : Prop where
  typed : HasBinary t U s Γ f natName
  base : Derives t U s (.cdecl natE :: Γ) (start f) z natE
  step : Derives t U s (.cdecl natE :: .cdecl natE :: Γ) (following f) i natE

def Computes (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f : Expr) (result : Nat → Nat → Nat) :=
  ∀ m n, Derives t U s Γ (call f m n) (litE (result m n)) natE

/-- The step may reduce a call at a different first argument. -/
theorem Recursion.induction (ok : Basis t U s Γ) (law : Recursion t U s Γ f z i)
    {r : Nat → Nat → Nat}
    (initial : ∀ m, Derives t U s Γ (z.inst (litE m)) (litE (r m 0)) natE)
    (reduce : ∀ n, (∀ m, Derives t U s Γ (call f m n) (litE (r m n)) natE) →
      ∀ m, Derives t U s Γ (supply i m n) (litE (r m (n+1))) natE) :
    Computes t U s Γ f r := by
  intro m n
  induction n generalizing m with
  | zero =>
    have eq := law.base.inst_cdecl ok.closed (ok.numeral m)
    rw [supply_start] at eq
    exact .trans (congruence law.typed (ok.numeral m) (ok.constructor 0)) (.trans eq (initial m))
  | succ n ih =>
    have eq : Derives t U s Γ (supply (following f) m n) (supply i m n) natE :=
      ok.two law.step m n
    rw [supply_step] at eq
    exact .trans (congruence law.typed (ok.numeral m) (ok.constructor (n+1))) (.trans eq (reduce n ih m))


/-- A helper can be used at an argument known only up to
conversion. A single result at that argument is enough. -/
theorem apply_known {m n : Nat} (typed : HasBinary t U s Γ f natName)
    (left : Derives t U s Γ x (litE m) natE) (right : Derives t U s Γ y (litE n) natE)
    (step : Derives t U s Γ (call f m n) z natE) :
    Derives t U s Γ (apply₂ f x y) z natE :=
  .trans (congruence typed left right) step

def twice (x : Expr) := succE (succE x)

theorem one (ok : Basis t U s Γ) :
    Derives t U s Γ (succE zeroE) (litE 1) natE :=
  .trans (unary ok.succ (.symm (ok.constructor 0))) (.symm (ok.constructor 1))

theorem two (ok : Basis t U s Γ) :
    Derives t U s Γ (twice zeroE) (litE 2) natE :=
  .trans (unary ok.succ (one ok)) (.symm (ok.constructor 2))

def Plus (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f : Expr) :=
  Recursion t U s Γ f (.bvar 0) (succE (current f))

structure Predecessor (t : Theory) (U : Nat) (s : DefinitionSafety)
    (Γ : List LocalDecl) (f : Expr) : Prop where
  typed : Derives t U s Γ f f (.forallE natE natE)
  zero : Derives t U s Γ (.app f zeroE) zeroE natE
  step : Derives t U s (.cdecl natE :: Γ) (.app f.lift (succE (.bvar 0))) (.bvar 0) natE

def Minus (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f g : Expr) :=
  Recursion t U s Γ f (.bvar 0) (.app g.lift.lift (current f))

def Times (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f g : Expr) :=
  Recursion t U s Γ f zeroE (apply₂ g.lift.lift (current f) (.bvar 1))

def Power (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f g : Expr) :=
  Recursion t U s Γ f (succE zeroE) (apply₂ g.lift.lift (current f) (.bvar 1))

def Doubling (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f g : Expr) :=
  Recursion t U s Γ f (.bvar 0)
    (apply₂ f.lift.lift (apply₂ g.lift.lift (twice zeroE) (.bvar 1)) (.bvar 0))

theorem plus (ok : Basis t U s Γ) (law : Plus t U s Γ f) : Computes t U s Γ f Nat.add := by
  apply Recursion.induction ok law
  · intro m
    exact ok.numeral m
  · intro n ih m
    change Derives _ _ _ _ (succE (supply (current f) m n)) _ _
    rw [supply_call]
    exact .trans (unary ok.succ (ih m)) (.symm (ok.constructor (m + n + 1)))

theorem pred (ok : Basis t U s Γ) (law : Predecessor t U s Γ f) (n : Nat) :
    Derives t U s Γ (.app f (litE n)) (litE n.pred) natE := by
  cases n with
  | zero =>
    exact .trans (unary law.typed (ok.constructor 0))
      (.trans law.zero (.symm (ok.constructor 0)))
  | succ n =>
    have step := law.step.inst_cdecl ok.closed (ok.numeral n)
    change Derives t U s Γ (.app (f.lift.inst (litE n)) (succE (litE n))) (litE n) natE at step
    rw [Expr.inst_lift_self] at step
    exact .trans (unary law.typed (ok.constructor (n+1))) step

theorem minus (ok : Basis t U s Γ) (law : Minus t U s Γ f g)
    (helper : Predecessor t U s Γ g) : Computes t U s Γ f Nat.sub := by
  apply Recursion.induction ok law
  · intro m
    exact ok.numeral m
  · intro n ih m
    change Derives _ _ _ _ (.app (supply g.lift.lift m n) (supply (current f) m n)) _ _
    rw [supply_lifted,supply_call]
    exact .trans (unary helper.typed (ih m)) (pred ok helper (m - n))

theorem accumulate (ok : Basis t U s Γ) {r : Nat → Nat → Nat} {e : Nat}
    (law : Recursion t U s Γ f z (apply₂ g.lift.lift (current f) (.bvar 1)))
    (base : ∀ m, Derives t U s Γ (z.inst (litE m)) (litE e) natE)
    (typed : HasBinary t U s Γ g natName) (helper : Computes t U s Γ g r) :
    Computes t U s Γ f (fun m n => Nat.rec (motive := fun _ => Nat) e (fun _ x => r x m) n) := by
  apply law.induction ok base
  intro n ih m
  change Derives _ _ _ _
    (apply₂ (supply g.lift.lift m n) (supply (current f) m n) (litE m)) _ _
  rw [supply_lifted,supply_call]
  exact apply_known typed (ih m) (ok.numeral m) (helper _ _)

theorem times (ok : Basis t U s Γ) (law : Times t U s Γ f g)
    (helper : Plus t U s Γ g) : Computes t U s Γ f Nat.mul := by
  have product := accumulate (e := 0) ok law (fun _ => .symm (ok.constructor 0))
    helper.typed (plus ok helper)
  intro m n
  have same : Nat.rec (motive := fun _ => Nat) 0 (fun _ x => x + m) n = Nat.mul m n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + m) ih
  rw [← same]
  exact product m n

theorem power (ok : Basis t U s Γ) (law : Power t U s Γ f g)
    (typed : HasBinary t U s Γ g natName) (helper : Computes t U s Γ g Nat.mul) :
    Computes t U s Γ f Nat.pow := by
  have raised := accumulate (e := 1) ok law (fun _ => one ok) typed helper
  intro m n
  have same : Nat.rec (motive := fun _ => Nat) 1 (fun _ x => x * m) n = Nat.pow m n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· * m) ih
  rw [← same]
  exact raised m n

theorem doubling (ok : Basis t U s Γ) (law : Doubling t U s Γ f g)
    (typed : HasBinary t U s Γ g natName) (helper : Computes t U s Γ g Nat.mul) :
    Computes t U s Γ f Nat.shiftLeft := by
  apply Recursion.induction ok law
  · intro m
    exact ok.numeral m
  · intro n ih m
    change Derives _ _ _ _ (apply₂ (supply f.lift.lift m n)
      (apply₂ (supply g.lift.lift m n) (twice zeroE) (litE m)) (litE n)) _ _
    rw [supply_lifted,supply_lifted]
    exact apply_known law.typed (apply_known typed (two ok) (ok.numeral m) (helper 2 m))
      (ok.numeral n) (ih (2 * m))


/-- The comparison codomain and its two answers may themselves
depend on the local context. -/
def relationType (R : Expr) := Expr.forallE natE (.forallE natE R.lift.lift)

structure Cases (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f R zz zs sz : Expr) : Prop where
  typed : Derives t U s Γ f f (relationType R)
  base : Derives t U s Γ (apply₂ f zeroE zeroE) zz R
  right : Derives t U s (.cdecl natE :: Γ) (apply₂ f.lift zeroE (succE (.bvar 0))) zs.lift R.lift
  left : Derives t U s (.cdecl natE :: Γ) (apply₂ f.lift (succE (.bvar 0)) zeroE) sz.lift R.lift
  both : Derives t U s (.cdecl natE :: .cdecl natE :: Γ)
    (apply₂ f.lift.lift (succE (.bvar 1)) (succE (.bvar 0))) (current f) R.lift.lift

variable {B zz zs sz : Expr}

theorem case_congr (fn : Derives t U s Γ f f (relationType B))
    (left : Derives t U s Γ x a natE) (right : Derives t U s Γ y b natE) :
    Derives t U s Γ (apply₂ f x y) (apply₂ f a b) B := by
  have one := Derives.appDF fn left
  change Derives _ _ _ _ _ _ (.forallE natE (B.lift.lift.inst x 1)) at one
  have outer : B.lift.lift.inst x 1 = B.lift := by
    unfold Expr.lift
    rw [Expr.liftN_liftN_merge B 1 1 0 0 (by decide) (by decide)]
    exact Expr.inst_liftN_gap B x 1 0 1 (by decide) (by decide)
  rw [outer] at one
  have two := Derives.appDF one right
  rwa [Expr.inst_lift_self] at two

theorem Cases.comparison (law : Cases t U s Γ f B zz zs sz) (ok : Basis t U s Γ)
    (r : Nat → Nat → Expr) (zero : r 0 0 = zz) (right : ∀ n, r 0 (n+1) = zs)
    (left : ∀ m, r (m+1) 0 = sz) (both : ∀ m n, r (m+1) (n+1) = r m n)
    (m n : Nat) : Derives t U s Γ (call f m n) (r m n) B := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [zero]
      exact .trans (case_congr law.typed (ok.constructor 0) (ok.constructor 0)) law.base
    | succ m =>
      have step := law.left.inst_cdecl ok.closed (ok.numeral m)
      change Derives _ _ _ _ (apply₂ (f.lift.inst (litE m)) (succE (litE m)) zeroE)
        (sz.lift.inst (litE m)) (B.lift.inst (litE m)) at step
      rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.inst_lift_self] at step
      rw [left]
      exact .trans (case_congr law.typed (ok.constructor _) (ok.constructor _)) step
  | succ n ih =>
    cases m with
    | zero =>
      have step := law.right.inst_cdecl ok.closed (ok.numeral n)
      change Derives _ _ _ _ (apply₂ (f.lift.inst (litE n)) zeroE (succE (litE n)))
        (zs.lift.inst (litE n)) (B.lift.inst (litE n)) at step
      rw [Expr.inst_lift_self,Expr.inst_lift_self,Expr.inst_lift_self] at step
      rw [right]
      exact .trans (case_congr law.typed (ok.constructor _) (ok.constructor _)) step
    | succ m =>
      have step := ok.two law.both m n
      change Derives _ _ _ _ (apply₂ (supply f.lift.lift m n) (succE (litE m)) (succE (litE n)))
        (supply (current f) m n) (supply B.lift.lift m n) at step
      rw [supply_lifted,supply_call,supply_lifted] at step
      rw [both]
      exact .trans (case_congr law.typed (ok.constructor _) (ok.constructor _)) (.trans step (ih _))

theorem equality (ok : Basis t U s Γ) (law : Cases t U s Γ f B x y y) (m n : Nat) :
    Derives t U s Γ (call f m n) (if Nat.beq m n then x else y) B :=
  law.comparison ok (fun m n => if Nat.beq m n then x else y)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) m n

theorem order (ok : Basis t U s Γ) (law : Cases t U s Γ f B x x y) (m n : Nat) :
    Derives t U s Γ (call f m n) (if Nat.ble m n then x else y) B :=
  law.comparison ok (fun m n => if Nat.ble m n then x else y)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) m n


open NatLitArith (NatOp)

/-- A finite family of typed laws. No particular global function
name is required, including for the helpers. -/
inductive Laws (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    NatOp → Expr → Prop
  | add {f : Expr} : Plus t U s Γ f → Laws t U s Γ .add f
  | sub {f p : Expr} :
      Predecessor t U s Γ p → Minus t U s Γ f p → Laws t U s Γ .sub f
  | mul {f g : Expr} :
      Plus t U s Γ g → Times t U s Γ f g → Laws t U s Γ .mul f
  | pow {f g h : Expr} :
      Plus t U s Γ h → Times t U s Γ g h → Power t U s Γ f g → Laws t U s Γ .pow f
  | shift {f g h : Expr} :
      Plus t U s Γ h → Times t U s Γ g h → Doubling t U s Γ f g → Laws t U s Γ .shiftLeft f
  | eq {f : Expr} :
      Cases t U s Γ f boolE (boolLit true) (boolLit false) (boolLit false) → Laws t U s Γ .beq f
  | le {f : Expr} :
      Cases t U s Γ f boolE (boolLit true) (boolLit true) (boolLit false) → Laws t U s Γ .ble f

variable {op : NatOp}

theorem Laws.binary (law : Laws t U s Γ op f) :
    HasBinary t U s Γ f op.ty := by
  cases law with
  | add h | sub _ h | mul _ h | pow _ _ h | shift _ _ h | eq h | le h => exact h.typed

theorem bool_choice (b : Bool) : (if b then boolLit true else boolLit false) = boolLit b := by
  cases b <;> rfl

theorem Laws.eval (law : Laws t U s Γ op f) (ok : Basis t U s Γ) (m n : Nat) :
    Derives t U s Γ (call f m n) (op.eval m n) (.const op.ty []) := by
  cases law with
  | add h => exact plus ok h m n
  | sub p h => exact minus ok h p m n
  | mul a h => exact times ok h a m n
  | pow a mul h => exact power ok h mul.typed (times ok mul a) m n
  | shift a mul h => exact doubling ok h mul.typed (times ok mul a) m n
  | eq h =>
    have step := equality ok h m n
    rw [bool_choice] at step
    exact step
  | le h =>
    have step := order ok h m n
    rw [bool_choice] at step
    exact step

/-- Only the caller's typed comparisons expose the two literals. -/
theorem Laws.convert {m n : Nat} (law : Laws t U s Γ op f) (ok : Basis t U s Γ)
    (left : Derives t U s Γ x (litE m) natE) (right : Derives t U s Γ y (litE n) natE) :
    Derives t U s Γ (apply₂ f x y) (op.eval m n) (.const op.ty []) :=
  .trans (congruence law.binary left right) (law.eval ok m n)

/-- An uninstalled natural number type rules out the entire basis,
including in the presence of unrelated user equations. -/
theorem absent (missing : t.visible.lookup natName = none) : ¬ Basis t U s Γ := by
  intro ok
  cases missing.symm.trans ok.nat

/-- In a function from the surrounding context the variable at the
outside remains free after both literal arguments have been installed. -/
theorem outside (m n : Nat) :
    supply (current (.bvar 0)) m n = apply₂ (.bvar 0) (litE m) (litE n) :=
  supply_call _ _ _

end Mettapedia.Languages.Lean.Spec.Revision.LiteralFunctions
