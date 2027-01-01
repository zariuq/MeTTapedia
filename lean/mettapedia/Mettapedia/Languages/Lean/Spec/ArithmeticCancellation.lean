module

public import Mettapedia.Languages.Lean.Spec.ArithmeticOffsets

/-!
# Transport and reflection along natural-number offsets

Buying a positive comparison needs only congruence. Going the other
way, in particular transferring a negative answer, needs reflection.
An admitted predecessor supplies a left inverse on every successor.
This avoids assuming constructor injectivity of an arbitrary theory.

The addition law allows an open expression on both sides. The
subtraction law below requires a numeral on the right, since its
defining step applies predecessor *after* the recursive subtraction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.NatLitArith.Setting

open _root_.Lean (DefinitionSafety)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {x y : Expr}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "H" => OpClaim.Holds ext pg E eqs U safety
local notation "chain" => Series ext pg E eqs U safety Γ

variable (S : Setting ext pg E eqs U safety)
include S

theorem plus_succ (add : ∀ c ∈ addClaims, H c) (hx : J Γ x x natE) (hy : J Γ y y natE) :
    J Γ (app2 `Nat.add x (succE y)) (succE (app2 `Nat.add x y)) natE := by
  have move := S.supply (recClaims_holds add).2.2 hx hy
  let z := (y.lift.liftN 0).inst x
  change J Γ (app2 `Nat.add (x.liftN 0) (succE z)) (succE (app2 `Nat.add (x.liftN 0) z)) natE at move
  have hz : z = y := by unfold z; rw [Expr.liftN_zero, Expr.inst_lift_self y x 0]
  rwa [hz, Expr.liftN_zero] at move

/-- Addition maps a chain to a chain, without a premise on what
the head of the second argument will eventually compute to. -/
theorem prefix_add (add : ∀ c ∈ addClaims, H c) (hx : J Γ x x natE)
    {f : Nat → Expr} (F : chain f) : chain (fun n => app2 `Nat.add x (f n)) := by
  have fn := (recClaims_holds add).1.append Γ
  exact ⟨fun i => .appDF (.appDF fn hx) (F.typed i),
    fun i => .trans (.appDF (.appDF fn hx) (F.next i)) (S.plus_succ add hx (F.typed i))⟩

theorem parallel {f g : Nat → Expr} (F : chain f) (G : chain g)
    {m n : Nat} (same : J Γ (f m) (g n) natE) (k : Nat) :
    J Γ (f (m+k)) (g (n+k)) natE := by
  induction k with
  | zero => exact same
  | succ k ih =>
    exact .trans (F.next (m+k))
      (.trans (.appDF (S.hsucc.append Γ) ih) (G.next (n+k)).symm)

/-- In particular, x + (y + n) and (x + y) + n are convertible
for any typed x and y and any *numeral* n. -/
theorem associate (add : ∀ c ∈ addClaims, H c)
    (hx : J Γ x x natE) (hy : J Γ y y natE) (n : Nat) :
    J Γ (app2 `Nat.add x (offset y n)) (offset (app2 `Nat.add x y) n) natE := by
  have left := S.prefix_add add hx (S.offsets add hy)
  have right := S.offsets add (left.typed 0)
  simpa only [Nat.zero_add, show offset y 0 = y by rfl] using S.parallel left right (m := 0) (n := 0) (left.typed 0) n

theorem preceding (pred : ∀ c ∈ predClaims, H c) (hx : J Γ x x natE) :
    J Γ (.app predC (succE x)) x natE := by
  have step := pred ⟨[natE], .app predC (succE (.bvar 0)), .bvar 0, natE⟩ (by simp [predClaims])
  have out := (step.append Γ).inst_cdecl S.henv hx
  change J Γ (.app predC (succE (x.liftN 0))) (x.liftN 0) natE at out
  rwa [Expr.liftN_zero] at out

theorem parallel_iff (pred : ∀ c ∈ predClaims, H c)
    {f g : Nat → Expr} (F : chain f) (G : chain g) (m n k : Nat) :
    J Γ (f (m+k)) (g (n+k)) natE ↔ J Γ (f m) (g n) natE := by
  refine ⟨?_, fun h => S.parallel F G h k⟩
  have fn := (pred ⟨[], predC, predC, .forallE natE natE⟩ (by simp [predClaims])).append Γ
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro h
    have both := (F.next (m+k)).symm.trans (h.trans (G.next (n+k)))
    exact ih ((S.preceding pred (F.typed (m+k))).symm.trans
      (.trans (.appDF fn both) (S.preceding pred (G.typed (n+k)))))

theorem drop_common_iff (pred : ∀ c ∈ predClaims, H c)
    {f g : Nat → Expr} (F : chain f) (G : chain g) (m n : Nat) :
    J Γ (f m) (g n) natE ↔ J Γ (f (m-n)) (g (n-m)) natE := by
  have h := S.parallel_iff pred F G (m-n) (n-m) (min m n)
  rwa [show m - n + min m n = m by omega, show n - m + min m n = n by omega] at h

theorem sub_zero (sub : ∀ c ∈ subClaims, H c) (hx : J Γ x x natE) :
    J Γ (app2 `Nat.sub x (litE 0)) x natE := by
  obtain ⟨fn, base, _⟩ := recClaims_holds sub
  have bz := (base.append Γ).inst_cdecl S.henv hx
  change J Γ (app2 `Nat.sub (x.liftN 0) zeroE) (x.liftN 0) natE at bz
  rw [Expr.liftN_zero] at bz
  exact .trans (.appDF (.appDF (fn.append Γ) hx) (S.lit Γ 0)) bz

theorem sub_next (sub : ∀ c ∈ subClaims, H c) (hx : J Γ x x natE) (i : Nat) :
    J Γ (app2 `Nat.sub x (litE (i+1))) (.app predC (app2 `Nat.sub x (litE i))) natE := by
  obtain ⟨fn, _, step⟩ := recClaims_holds sub
  have move := S.supply step hx (S.litT Γ i)
  change J Γ (app2 `Nat.sub (x.liftN 0) (succE (litE i)))
    (.app predC (app2 `Nat.sub (x.liftN 0) (litE i))) natE at move
  rw [Expr.liftN_zero] at move
  exact .trans (.appDF (.appDF (fn.append Γ) hx) (S.lit Γ (i+1))) move

theorem sub_diagonal (pred : ∀ c ∈ predClaims, H c) (sub : ∀ c ∈ subClaims, H c)
    (hx : J Γ x x natE) (n : Nat) :
    J Γ (app2 `Nat.sub (succE x) (litE (n+1))) (app2 `Nat.sub x (litE n)) natE := by
  have fn := (pred ⟨[], predC, predC, .forallE natE natE⟩ (by simp [predClaims])).append Γ
  have sx : J Γ (succE x) (succE x) natE := .appDF (S.hsucc.append Γ) hx
  induction n with
  | zero =>
    exact .trans (S.sub_next sub sx 0) (.trans (.appDF fn (S.sub_zero sub sx))
      ((S.preceding pred hx).trans (S.sub_zero sub hx).symm))
  | succ n ih =>
    exact .trans (S.sub_next sub sx (n+1)) (.trans (.appDF fn ih) (S.sub_next sub hx n).symm)

theorem sub_cancel (pred : ∀ c ∈ predClaims, H c) (sub : ∀ c ∈ subClaims, H c)
    {f : Nat → Expr} (F : chain f) (m n : Nat) :
    J Γ (app2 `Nat.sub (f m) (litE n)) (app2 `Nat.sub (f (m-n)) (litE (n-m))) natE := by
  have fn := (recClaims_holds sub).1.append Γ
  have steps (i j k : Nat) :
      J Γ (app2 `Nat.sub (f (i+k)) (litE (j+k))) (app2 `Nat.sub (f i) (litE j)) natE := by
    induction k with
    | zero => exact .appDF (.appDF fn (F.typed i)) (S.litT Γ j)
    | succ k ih =>
      exact .trans (.appDF (.appDF fn (F.next (i+k))) (S.litT Γ _))
        ((S.sub_diagonal pred sub (F.typed (i+k)) (j+k)).trans ih)
  have h := steps (m-n) (n-m) (min m n)
  rwa [show m - n + min m n = m by omega, show n - m + min m n = n by omega] at h

end Mettapedia.Languages.Lean.Spec.NatLitArith.Setting
