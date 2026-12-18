module

public import Mettapedia.Languages.Lean.Spec.Telescope
import all Lean.Level

/-!
# Universe instantiation as Lean's kernel performs it

lean4lean's `VLevel.inst` substitutes universe parameters structurally. Lean 4's kernel
instantiates them through `replace` (`src/kernel/level.cpp`, `instantiate`): a sub-level without
parameters is returned as it is, a changed `succ` is rebuilt by `mk_succ`, and a `max` or `imax`
node with a changed child is rebuilt by `mk_max` or `mk_imax` (`update_max`), which simplify:

* `mk_max`: of two explicit levels the deeper one; equal arguments; `zero` on either side; a
  `max` that already contains the other argument; the same base at two offsets;
* `mk_imax`: `mk_max` when the right side is never zero; `imax u 0 = 0`; `imax 0 u = imax 1 u = u`;
  `imax u u = u`.

The kernel copies the declarations of a nested occurrence's container with this instantiation
(`inductive.cpp`, the two `instantiate_lparams` calls of nested elimination), so a generated type
or recursor that is compared exactly with the kernel's must use it. Example: instantiating the
universes `u v` of a field `List.{max u v} (α × β)` at `0 0` gives `List.{0}`, not
`List.{max 0 0}`.

`inst ls l` is level-equivalent to `l.inst ls` (`inst_equiv`), and `Expr.instLK` is equal up to
levels to `Expr.instL` (`instLK_eqUpToLevels`), so every typing fact about the structural
instance transfers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.KernelLevel

open Lean4Lean

/-- `has_param`: the level mentions a universe parameter. -/
def hasParam : VLevel → Bool
  | .zero => false
  | .succ l => hasParam l
  | .max a b => hasParam a || hasParam b
  | .imax a b => hasParam a || hasParam b
  | .param _ => true

/-- `is_explicit`: `succ^k zero`. -/
def isExplicit : VLevel → Bool
  | .zero => true
  | .succ l => isExplicit l
  | _ => false

/-- `to_offset`: `succ^k l` as `(l, k)`, with `l` not a `succ`. -/
def toOffset : VLevel → VLevel × Nat
  | .succ l => ((toOffset l).1, (toOffset l).2 + 1)
  | l => (l, 0)

/-- `is_max l` and one argument of `l` is `m`. -/
def maxHas : VLevel → VLevel → Bool
  | .max a b, m => a == m || b == m
  | _, _ => false

/-- `mk_max`. For explicit levels the kernel compares depths, which are their offsets. -/
def mkMax (l₁ l₂ : VLevel) : VLevel :=
  if isExplicit l₁ && isExplicit l₂ then
    if (toOffset l₂).2 ≤ (toOffset l₁).2 then l₁ else l₂
  else if l₁ == l₂ then l₁
  else if l₁ == .zero then l₂
  else if l₂ == .zero then l₁
  else if maxHas l₂ l₁ then l₂
  else if maxHas l₁ l₂ then l₁
  else if (toOffset l₁).1 == (toOffset l₂).1 then
    if (toOffset l₂).2 < (toOffset l₁).2 then l₁ else l₂
  else .max l₁ l₂

/-- `is_not_zero`. -/
def isNotZero : VLevel → Bool
  | .zero => false
  | .param _ => false
  | .succ _ => true
  | .max a b => isNotZero a || isNotZero b
  | .imax _ b => isNotZero b

/-- `mk_imax`. -/
def mkIMax (l₁ l₂ : VLevel) : VLevel :=
  if isNotZero l₂ then mkMax l₁ l₂
  else if l₂ == .zero then l₂
  else if l₁ == .zero || l₁ == .succ .zero then l₂
  else if l₁ == l₂ then l₁
  else .imax l₁ l₂

/-- The kernel's `instantiate`: unchanged sub-levels (those without parameters) stay as they
are, `succ` is rebuilt, and a `max`/`imax` with a changed child goes through `mk_max`/`mk_imax`.
Parameters are read as `VLevel.inst` reads them. -/
def inst (ls : List VLevel) : VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (inst ls l)
  | .max a b => if hasParam a || hasParam b then mkMax (inst ls a) (inst ls b) else .max a b
  | .imax a b => if hasParam a || hasParam b then mkIMax (inst ls a) (inst ls b) else .imax a b
  | .param i => ls.getD i .zero

/-! ## Unchanged sub-levels -/

theorem inst_of_hasParam_false {ls : List VLevel} :
    ∀ {l : VLevel}, hasParam l = false → inst ls l = l
  | .zero, _ => rfl
  | .succ l, h => by
    rw [inst, inst_of_hasParam_false (l := l) (by simpa only [hasParam] using h)]
  | .max a b, h => by
    simp only [hasParam] at h
    simp only [inst, h, Bool.false_eq_true, ↓reduceIte]
  | .imax a b, h => by
    simp only [hasParam] at h
    simp only [inst, h, Bool.false_eq_true, ↓reduceIte]
  | .param _, h => by simp [hasParam] at h

theorem vinst_of_hasParam_false {ls : List VLevel} :
    ∀ {l : VLevel}, hasParam l = false → l.inst ls = l
  | .zero, _ => rfl
  | .succ l, h => by
    rw [VLevel.inst, vinst_of_hasParam_false (l := l) (by simpa only [hasParam] using h)]
  | .max a b, h => by
    simp only [hasParam, Bool.or_eq_false_iff] at h
    rw [VLevel.inst, vinst_of_hasParam_false h.1, vinst_of_hasParam_false h.2]
  | .imax a b, h => by
    simp only [hasParam, Bool.or_eq_false_iff] at h
    rw [VLevel.inst, vinst_of_hasParam_false h.1, vinst_of_hasParam_false h.2]
  | .param _, h => by simp [hasParam] at h

/-! ## Values of the simplified forms -/

theorem eval_toOffset (ns : List Nat) :
    ∀ l : VLevel, l.eval ns = (toOffset l).1.eval ns + (toOffset l).2
  | .succ l => by
    have h := eval_toOffset ns l
    simp only [toOffset, VLevel.eval]
    omega
  | .zero => rfl
  | .max _ _ => rfl
  | .imax _ _ => rfl
  | .param _ => rfl

theorem toOffset_explicit : ∀ {l : VLevel}, isExplicit l = true → (toOffset l).1 = .zero
  | .zero, _ => rfl
  | .succ l, h => by rw [toOffset]; exact toOffset_explicit (l := l) h
  | .max _ _, h => by simp [isExplicit] at h
  | .imax _ _, h => by simp [isExplicit] at h
  | .param _, h => by simp [isExplicit] at h

theorem eval_explicit (ns : List Nat) {l : VLevel} (h : isExplicit l = true) :
    l.eval ns = (toOffset l).2 := by
  rw [eval_toOffset ns l, toOffset_explicit h]
  simp [VLevel.eval]

theorem eval_le_of_maxHas (ns : List Nat) {l m : VLevel} (h : maxHas l m = true) :
    m.eval ns ≤ l.eval ns := by
  match l, h with
  | .max a b, h =>
    simp only [maxHas, Bool.or_eq_true, beq_iff_eq] at h
    simp only [VLevel.eval]
    rcases h with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

/-- `mk_max` is `max` up to level equivalence. -/
theorem mkMax_equiv (l₁ l₂ : VLevel) : mkMax l₁ l₂ ≈ VLevel.max l₁ l₂ := by
  rw [VLevel.equiv_def]
  intro ns
  have o₁ := eval_toOffset ns l₁
  have o₂ := eval_toOffset ns l₂
  have hmax : (VLevel.max l₁ l₂).eval ns =
      if l₁.eval ns ≤ l₂.eval ns then l₂.eval ns else l₁.eval ns := by
    simp only [VLevel.eval, Nat.max_def]
  rw [hmax]
  unfold mkMax
  by_cases hx : (isExplicit l₁ && isExplicit l₂) = true
  · simp only [Bool.and_eq_true] at hx
    have e₁ := eval_explicit ns hx.1
    have e₂ := eval_explicit ns hx.2
    simp only [hx.1, hx.2, Bool.and_self, ↓reduceIte]
    repeat' split
    all_goals omega
  simp only [hx, Bool.false_eq_true, ↓reduceIte]
  by_cases h₁ : (l₁ == l₂) = true
  · simp only [beq_iff_eq] at h₁
    subst h₁
    simp
  simp only [h₁, Bool.false_eq_true, ↓reduceIte]
  by_cases hz₁ : (l₁ == .zero) = true
  · simp only [beq_iff_eq] at hz₁
    subst hz₁
    simp [VLevel.eval]
  simp only [hz₁, Bool.false_eq_true, ↓reduceIte]
  by_cases hz₂ : (l₂ == .zero) = true
  · simp only [beq_iff_eq] at hz₂
    subst hz₂
    simp only [BEq.rfl, ↓reduceIte, VLevel.eval]
    by_cases h : VLevel.eval ns l₁ ≤ 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]
  simp only [hz₂, Bool.false_eq_true, ↓reduceIte]
  by_cases hm₂ : maxHas l₂ l₁ = true
  · have := eval_le_of_maxHas ns hm₂
    simp only [hm₂, ↓reduceIte]
    split <;> omega
  simp only [hm₂, Bool.false_eq_true, ↓reduceIte]
  by_cases hm₁ : maxHas l₁ l₂ = true
  · have := eval_le_of_maxHas ns hm₁
    simp only [hm₁, ↓reduceIte]
    split <;> omega
  simp only [hm₁, Bool.false_eq_true, ↓reduceIte]
  by_cases hb : ((toOffset l₁).1 == (toOffset l₂).1) = true
  · simp only [beq_iff_eq] at hb
    simp only [hb, BEq.rfl, ↓reduceIte]
    rw [hb] at o₁
    repeat' split
    all_goals omega
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact hmax

theorem isNotZero_eval (ns : List Nat) :
    ∀ {l : VLevel}, isNotZero l = true → l.eval ns ≠ 0
  | .succ l, _ => by simp [VLevel.eval]
  | .max a b, h => by
    simp only [isNotZero, Bool.or_eq_true] at h
    simp only [VLevel.eval, Nat.max_def]
    rcases h with h | h
    · have := isNotZero_eval ns h
      split <;> omega
    · have := isNotZero_eval ns h
      split <;> omega
  | .imax a b, h => by
    simp only [isNotZero] at h
    have := isNotZero_eval ns h
    simp only [VLevel.eval, Lean.Nat.imax, this, ↓reduceIte, Nat.max_def]
    split <;> omega
  | .zero, h => by simp [isNotZero] at h
  | .param _, h => by simp [isNotZero] at h

/-- `mk_imax` is `imax` up to level equivalence. -/
theorem mkIMax_equiv (l₁ l₂ : VLevel) : mkIMax l₁ l₂ ≈ VLevel.imax l₁ l₂ := by
  rw [VLevel.equiv_def]
  intro ns
  have him : (VLevel.imax l₁ l₂).eval ns = if l₂.eval ns = 0 then 0 else
      (if l₁.eval ns ≤ l₂.eval ns then l₂.eval ns else l₁.eval ns) := by
    simp only [VLevel.eval, Lean.Nat.imax, Nat.max_def]
  rw [him]
  unfold mkIMax
  by_cases hn : isNotZero l₂ = true
  · simp only [hn, ↓reduceIte]
    have hm := (VLevel.equiv_def.mp (mkMax_equiv l₁ l₂)) ns
    have h0 := isNotZero_eval ns hn
    rw [hm]
    simp only [VLevel.eval, Nat.max_def]
    repeat' split
    all_goals omega
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (l₂ == .zero) = true
  · simp only [beq_iff_eq] at hz
    subst hz
    simp [VLevel.eval]
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  by_cases ho : (l₁ == .zero || l₁ == .succ .zero) = true
  · simp only [ho, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq] at ho
    rcases ho with rfl | rfl
    · simp only [VLevel.eval]
      by_cases h : l₂.eval ns = 0
      · simp [h]
      · simp [h]
    · simp only [VLevel.eval]
      by_cases h : l₂.eval ns = 0
      · simp [h]
      · have h1 : 1 ≤ l₂.eval ns := Nat.one_le_iff_ne_zero.mpr h
        simp [h, h1]
  simp only [ho, Bool.false_eq_true, ↓reduceIte]
  by_cases he : (l₁ == l₂) = true
  · simp only [beq_iff_eq] at he
    subst he
    simp only [BEq.rfl, ↓reduceIte]
    repeat' split
    all_goals omega
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    exact him

/-- **The kernel's instantiation is level-equivalent to the structural one.** -/
theorem inst_equiv (ls : List VLevel) : ∀ l : VLevel, inst ls l ≈ l.inst ls
  | .zero => rfl
  | .param _ => rfl
  | .succ l => VLevel.succ_congr (inst_equiv ls l)
  | .max a b => by
    by_cases h : (hasParam a || hasParam b) = true
    · simp only [inst, h, ↓reduceIte, VLevel.inst]
      exact (VLevel.equiv_congr_left (mkMax_equiv _ _)).mpr
        (VLevel.max_congr (inst_equiv ls a) (inst_equiv ls b))
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
      simp only [inst, h.1, h.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, VLevel.inst,
        vinst_of_hasParam_false h.1, vinst_of_hasParam_false h.2]
      rfl
  | .imax a b => by
    by_cases h : (hasParam a || hasParam b) = true
    · simp only [inst, h, ↓reduceIte, VLevel.inst]
      exact (VLevel.equiv_congr_left (mkIMax_equiv _ _)).mpr
        (VLevel.imax_congr (inst_equiv ls a) (inst_equiv ls b))
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
      simp only [inst, h.1, h.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, VLevel.inst,
        vinst_of_hasParam_false h.1, vinst_of_hasParam_false h.2]
      rfl

/-! ## Scope -/

theorem mkMax_wf {U : Nat} {l₁ l₂ : VLevel} (h₁ : l₁.WF U) (h₂ : l₂.WF U) :
    (mkMax l₁ l₂).WF U := by
  unfold mkMax
  split
  · split
    · exact h₁
    · exact h₂
  split
  · exact h₁
  split
  · exact h₂
  split
  · exact h₁
  split
  · exact h₂
  split
  · exact h₁
  split
  · split
    · exact h₁
    · exact h₂
  · exact ⟨h₁, h₂⟩

theorem mkIMax_wf {U : Nat} {l₁ l₂ : VLevel} (h₁ : l₁.WF U) (h₂ : l₂.WF U) :
    (mkIMax l₁ l₂).WF U := by
  unfold mkIMax
  split
  · exact mkMax_wf h₁ h₂
  split
  · exact h₂
  split
  · exact h₂
  split
  · exact h₁
  · exact ⟨h₁, h₂⟩

/-- A level without parameters is in scope everywhere. -/
theorem wf_of_hasParam_false {U : Nat} : ∀ {l : VLevel}, hasParam l = false → l.WF U
  | .zero, _ => trivial
  | .succ l, h => wf_of_hasParam_false (l := l) (by simpa only [hasParam] using h)
  | .max a b, h => by
    simp only [hasParam, Bool.or_eq_false_iff] at h
    exact ⟨wf_of_hasParam_false h.1, wf_of_hasParam_false h.2⟩
  | .imax a b, h => by
    simp only [hasParam, Bool.or_eq_false_iff] at h
    exact ⟨wf_of_hasParam_false h.1, wf_of_hasParam_false h.2⟩
  | .param _, h => by simp [hasParam] at h

/-- Instantiating with levels in scope gives a level in scope (as `VLevel.WF.inst`). -/
theorem inst_wf {U : Nat} {ls : List VLevel} (H : ∀ l ∈ ls, l.WF U) :
    ∀ l : VLevel, (inst ls l).WF U
  | .zero => trivial
  | .succ l => inst_wf H l
  | .max a b => by
    by_cases h : (hasParam a || hasParam b) = true
    · simp only [inst, h, ↓reduceIte]
      exact mkMax_wf (inst_wf H a) (inst_wf H b)
    · simp only [Bool.not_eq_true] at h
      simp only [inst, h, Bool.false_eq_true, ↓reduceIte]
      exact wf_of_hasParam_false (l := .max a b) (by simpa only [hasParam] using h)
  | .imax a b => by
    by_cases h : (hasParam a || hasParam b) = true
    · simp only [inst, h, ↓reduceIte]
      exact mkIMax_wf (inst_wf H a) (inst_wf H b)
    · simp only [Bool.not_eq_true] at h
      simp only [inst, h, Bool.false_eq_true, ↓reduceIte]
      exact wf_of_hasParam_false (l := .imax a b) (by simpa only [hasParam] using h)
  | .param i => by
    simp only [inst, List.getD_eq_getElem?_getD]
    cases e : ls[i]? with
    | none => trivial
    | some l => exact H l (List.mem_of_getElem? e)

end Mettapedia.Languages.Lean.Spec.KernelLevel

namespace Mettapedia.Languages.Lean.Spec.Expr

open Lean4Lean

variable (ls : List VLevel) in
/-- The kernel's `instantiate_lparams`: every sort and constant level instantiated by
`KernelLevel.inst`, the term structure unchanged. -/
def instLK : Expr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort (KernelLevel.inst ls u)
  | .const c us => .const c (us.map (KernelLevel.inst ls))
  | .app f a => .app f.instLK a.instLK
  | .lam A b => .lam A.instLK b.instLK
  | .forallE A b => .forallE A.instLK b.instLK
  | .letE A v b => .letE A.instLK v.instLK b.instLK
  | .lit l => .lit l
  | .proj t i s => .proj t i s.instLK

private theorem forall₂_inst_equiv (ls : List VLevel) :
    ∀ us : List VLevel,
      List.Forall₂ (· ≈ ·) (us.map (KernelLevel.inst ls)) (us.map (VLevel.inst ls))
  | [] => .nil
  | u :: us => .cons (KernelLevel.inst_equiv ls u) (forall₂_inst_equiv ls us)

/-- **The kernel's term instantiation equals the structural one up to levels**, so typing and
conversion facts about `e.instL ls` transfer to `e.instLK ls`. -/
theorem instLK_eqUpToLevels (ls : List VLevel) :
    ∀ e : Expr, EqUpToLevels (e.instLK ls) (e.instL ls)
  | .bvar i => .bvar i
  | .sort u => .sort (KernelLevel.inst_equiv ls u)
  | .const c us => .const c (forall₂_inst_equiv ls us)
  | .app f a => .app (instLK_eqUpToLevels ls f) (instLK_eqUpToLevels ls a)
  | .lam A b => .lam (instLK_eqUpToLevels ls A) (instLK_eqUpToLevels ls b)
  | .forallE A b => .forallE (instLK_eqUpToLevels ls A) (instLK_eqUpToLevels ls b)
  | .letE A v b =>
    .letE (instLK_eqUpToLevels ls A) (instLK_eqUpToLevels ls v) (instLK_eqUpToLevels ls b)
  | .lit l => .lit l
  | .proj t i s => .proj t i (instLK_eqUpToLevels ls s)

theorem ClosedN.instLK {e : Expr} {k : Nat} (h : e.ClosedN k) (ls : List VLevel) :
    (e.instLK ls).ClosedN k := by
  induction e generalizing k with
  | bvar i => exact h
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb => exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ s ihs => exact ihs h
  | sort | const | lit => trivial

theorem LevelWF.instLK {U : Nat} {ls : List VLevel} (h : ∀ l ∈ ls, l.WF U) (e : Expr) :
    (e.instLK ls).LevelWF U := by
  induction e with
  | bvar | lit => trivial
  | sort u => exact KernelLevel.inst_wf h u
  | const c us =>
    intro l hl
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact KernelLevel.inst_wf h l'
  | app f a ihf iha => exact ⟨ihf, iha⟩
  | lam t b iht ihb | forallE t b iht ihb => exact ⟨iht, ihb⟩
  | letE t v b iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj _ _ s ihs => exact ihs

theorem instLK_forallTel (ls : List VLevel) : ∀ (Δ : List Expr) (B : Expr),
    (forallTel Δ B).instLK ls = forallTel (Δ.map (·.instLK ls)) (B.instLK ls)
  | [], _ => rfl
  | A :: Δ, B => by simp [instLK, forallTel, instLK_forallTel ls Δ B]

end Mettapedia.Languages.Lean.Spec.Expr

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-! ## Equality up to levels survives the operations that build declarations -/

theorem EqUpToLevels.liftN' {e e' : Expr} (h : EqUpToLevels e e') (n : Nat) :
    ∀ k : Nat, EqUpToLevels (e.liftN n k) (e'.liftN n k) := by
  induction h with
  | bvar i => intro k; exact EqUpToLevels.refl _
  | sort hu => intro k; exact .sort hu
  | const c hus => intro k; exact .const c hus
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam _ _ ihA ihb => intro k; exact .lam (ihA k) (ihb (k + 1))
  | forallE _ _ ihA ihb => intro k; exact .forallE (ihA k) (ihb (k + 1))
  | letE _ _ _ ihA ihv ihb => intro k; exact .letE (ihA k) (ihv k) (ihb (k + 1))
  | lit l => intro k; exact .lit l
  | proj t i _ ihs => intro k; exact .proj t i (ihs k)

theorem EqUpToLevels.inst' {e e' a a' : Expr} (h : EqUpToLevels e e') (ha : EqUpToLevels a a') :
    ∀ k : Nat, EqUpToLevels (e.inst a k) (e'.inst a' k) := by
  induction h with
  | bvar i =>
    intro k
    simp only [Expr.inst, Expr.instVar]
    split
    · exact .bvar i
    · split
      · exact ha.liftN' k 0
      · exact .bvar (i - 1)
  | sort hu => intro k; exact .sort hu
  | const c hus => intro k; exact .const c hus
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam _ _ ihA ihb => intro k; exact .lam (ihA k) (ihb (k + 1))
  | forallE _ _ ihA ihb => intro k; exact .forallE (ihA k) (ihb (k + 1))
  | letE _ _ _ ihA ihv ihb => intro k; exact .letE (ihA k) (ihv k) (ihb (k + 1))
  | lit l => intro k; exact .lit l
  | proj t i _ ihs => intro k; exact .proj t i (ihs k)

theorem EqUpToLevels.substArgs' {B B' : Expr} (h : EqUpToLevels B B') :
    ∀ as : List Expr, EqUpToLevels (B.substArgs as) (B'.substArgs as)
  | [] => h
  | a :: as => EqUpToLevels.substArgs' (h.inst' (EqUpToLevels.refl a) as.length) as

/-- A term equal up to levels to a telescope is a telescope of the same length whose body is
equal up to levels. -/
theorem EqUpToLevels.forallTel_inv :
    ∀ {ps : List Expr} {b X : Expr}, EqUpToLevels (Expr.forallTel ps b) X →
      ∃ ps' b', X = Expr.forallTel ps' b' ∧ ps'.length = ps.length ∧ EqUpToLevels b b'
  | [], _, X, h => ⟨[], X, rfl, rfl, h⟩
  | A :: ps, b, X, h => by
    cases h with
    | forallE hA hb =>
      obtain ⟨ps', b', rfl, len, hb'⟩ := EqUpToLevels.forallTel_inv hb
      exact ⟨_ :: ps', b', rfl, by simp [len], hb'⟩

end Mettapedia.Languages.Lean.Spec
