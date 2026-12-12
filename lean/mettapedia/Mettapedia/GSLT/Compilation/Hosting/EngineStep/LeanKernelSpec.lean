module

public import TCalcSpec.LeanKernel.Spec
public import TCalcSpec.Naturals
import Batteries.Logic

/-!
# Strict Locally-Nameless Lean 4 Specification & Direct Projection to `TCalcSpec.LeanKernel.Spec`

Defines a faithful, fresh-binder, exact-schema locally-nameless specification
(`FExpr`, `FEnv`, `FHasType`, `FIsDefEq`, `FValidDeclStep`, `FValidEnvExt`,
`FTheoremPublication`) parameterized by:

* unbounded `Nat` eigenvariables (matching higher-order fresh openings bijectively with no
  inherent `2^64` depth cap),
* cofinite binder openings (`∃ avoid : List Nat, ∀ k ∉ avoid, ...`) blocking variable capture
  in `lamCong`, `forallCong`, and `letCong`,
* an explicit `allowPI : Bool` flag separating the proof-irrelevance-free conversion core from
  full conversion with `proofIrrel`,
* exact canonical schemas for `Eq`, `Eq.refl`, `Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind`,
* an explicit `VerifiedIndBlock` witness on `addInductive` recording distinctness, freshness,
  formation sorting of every inductive type, shared parameter telescope, common universe sort,
  constructor typing, universe bounds, strict positivity (for safe blocks), nested-inductive
  witness typing, metadata flags, and recursor synthesis match.

Provides a **direct, constructor-by-constructor** forgetful projection into
`TCalcSpec.LeanKernel.Spec` (`HasType`, `IsDefEq`, `ValidDeclStep`, `ValidEnvExt`,
`TheoremPublication`) for every derivation whose simultaneous live binder depth fits in
`UInt64` (`cap ≤ UInt64.size`), together with machine-checked non-collapse and separation
controls contrasting the known defects of raw `Spec.IsDefEq` and `Spec.ValidDeclStep.addInductive`.

All proofs are sorry-free and use only standard Lean axioms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelSpec

/-- Congruence of a three-argument function, the three-argument case of `congrArg₂`. -/
private theorem congrArg₃ {α β γ δ : Sort _} (f : α → β → γ → δ) {a a' : α} {b b' : β} {c c' : γ}
    (ha : a = a') (hb : b = b') (hc : c = c') : f a b c = f a' b' c' := by
  subst ha; subst hb; subst hc; rfl

open TCalcSpec.LeanKernel
open TCalcSpec.LeanKernel.Level
open TCalcSpec.LeanKernel.Spec

/-! ## 1. Locally-Nameless `FExpr` with Unbounded `Nat` Free Variables -/

/-- Locally-nameless Lean 4 kernel expression with unbounded `Nat` free variables
    (binder names, binder infos, and `let` nonDep flags are erased as ignored by the kernel). -/
inductive FExpr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | sort (lvl : KLevel)
  | const (name : KName) (us : List KLevel)
  | app (fn arg : FExpr)
  | lam (ty body : FExpr)
  | forallE (ty body : FExpr)
  | letE (ty val body : FExpr)
  | natLit (n : Nat)
  | strLit (s : String)
  | proj (typeName : KName) (idx : Nat) (struct : FExpr)
  deriving Repr, DecidableEq, Inhabited

namespace FExpr

/-- All free-variable identifiers occurring in `e`. -/
def fvars : FExpr → List Nat
  | .bvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => []
  | .fvar k => [k]
  | .app f a | .lam f a | .forallE f a => f.fvars ++ a.fvars
  | .letE t v b => t.fvars ++ v.fvars ++ b.fvars
  | .proj _ _ s => s.fvars

/-- All constant names occurring in `e` (including projection structure names). -/
def constNames : FExpr → List KName
  | .bvar _ | .fvar _ | .sort _ | .natLit _ | .strLit _ => []
  | .const nm _ => [nm]
  | .app f a | .lam f a | .forallE f a => f.constNames ++ a.constNames
  | .letE t v b => t.constNames ++ v.constNames ++ b.constNames
  | .proj tn _ s => tn :: s.constNames

/-- Lift loose bound variables `≥ cutoff` by `delta`. -/
def lift (delta : Nat) : FExpr → Nat → FExpr
  | .bvar i, cutoff => if i ≥ cutoff then .bvar (i + delta) else .bvar i
  | .fvar k, _ => .fvar k
  | .sort l, _ => .sort l
  | .const nm ls, _ => .const nm ls
  | .app f x, cutoff => .app (f.lift delta cutoff) (x.lift delta cutoff)
  | .lam ty b, cutoff => .lam (ty.lift delta cutoff) (b.lift delta (cutoff + 1))
  | .forallE ty b, cutoff => .forallE (ty.lift delta cutoff) (b.lift delta (cutoff + 1))
  | .letE ty v b, cutoff =>
      .letE (ty.lift delta cutoff) (v.lift delta cutoff) (b.lift delta (cutoff + 1))
  | .natLit n, _ => .natLit n
  | .strLit s, _ => .strLit s
  | .proj tn i s, cutoff => .proj tn i (s.lift delta cutoff)

/-- Single bound-variable instantiation `e[offset := repl]` (exact mirror of `RawExpr.inst1`). -/
def inst1 (e repl : FExpr) (offset : Nat := 0) : FExpr :=
  match e with
  | .bvar i =>
      if i < offset then .bvar i
      else if i == offset then if offset > 0 then repl.lift offset 0 else repl
      else .bvar (i - 1)
  | .fvar k => .fvar k
  | .sort l => .sort l
  | .const nm ls => .const nm ls
  | .app f x => .app (f.inst1 repl offset) (x.inst1 repl offset)
  | .lam ty b => .lam (ty.inst1 repl offset) (b.inst1 repl (offset + 1))
  | .forallE ty b => .forallE (ty.inst1 repl offset) (b.inst1 repl (offset + 1))
  | .letE ty v b => .letE (ty.inst1 repl offset) (v.inst1 repl offset) (b.inst1 repl (offset + 1))
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .proj tn i s => .proj tn i (s.inst1 repl offset)

/-- Abstract free variable `fid` to `bvar offset`. -/
def abstract1 (fid : Nat) : FExpr → Nat → FExpr
  | .bvar i, _ => .bvar i
  | .fvar k, offset => if k == fid then .bvar offset else .fvar k
  | .sort l, _ => .sort l
  | .const nm ls, _ => .const nm ls
  | .app f x, offset => .app (f.abstract1 fid offset) (x.abstract1 fid offset)
  | .lam ty b, offset => .lam (ty.abstract1 fid offset) (b.abstract1 fid (offset + 1))
  | .forallE ty b, offset => .forallE (ty.abstract1 fid offset) (b.abstract1 fid (offset + 1))
  | .letE ty v b, offset =>
      .letE (ty.abstract1 fid offset) (v.abstract1 fid offset) (b.abstract1 fid (offset + 1))
  | .natLit n, _ => .natLit n
  | .strLit s, _ => .strLit s
  | .proj tn i s, offset => .proj tn i (s.abstract1 fid offset)

/-- Parallel universe parameter substitution. -/
def substLevels (ps : List KName) (ls : List KLevel) : FExpr → FExpr
  | .bvar i => .bvar i
  | .fvar k => .fvar k
  | .sort u => .sort (Level.substParams ps ls u)
  | .const nm us => .const nm (us.map (Level.substParams ps ls))
  | .app f x => .app (f.substLevels ps ls) (x.substLevels ps ls)
  | .lam ty b => .lam (ty.substLevels ps ls) (b.substLevels ps ls)
  | .forallE ty b => .forallE (ty.substLevels ps ls) (b.substLevels ps ls)
  | .letE ty v b => .letE (ty.substLevels ps ls) (v.substLevels ps ls) (b.substLevels ps ls)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .proj tn i s => .proj tn i (s.substLevels ps ls)

/-- Apply a spine of arguments `f a_0 ... a_{n-1}`. -/
def mkAppList (f : FExpr) (args : List FExpr) : FExpr :=
  args.foldl FExpr.app f

/-- Erase `FExpr` to `TCalcSpec.LeanKernel.RawExpr` under a free-variable renaming `ρ`. -/
def toRaw (ρ : Nat → UInt64) : FExpr → RawExpr
  | .bvar i => .bvar i
  | .fvar k => .fvar (ρ k)
  | .sort u => .sort u
  | .const nm us => .const nm us
  | .app f x => .app (f.toRaw ρ) (x.toRaw ρ)
  | .lam ty b => .lam .anonymous (ty.toRaw ρ) (b.toRaw ρ) .default
  | .forallE ty b => .forallE .anonymous (ty.toRaw ρ) (b.toRaw ρ) .default
  | .letE ty v b => .letE .anonymous (ty.toRaw ρ) (v.toRaw ρ) (b.toRaw ρ) false
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .proj tn i s => .proj tn i (s.toRaw ρ)

/-- Closed `FExpr` to `RawExpr` (default renaming `UInt64.ofNat`). -/
abbrev toRawClosed (e : FExpr) : RawExpr := e.toRaw UInt64.ofNat

theorem toRaw_eq_of_fvars {ρ₁ ρ₂ : Nat → UInt64} :
    ∀ {e : FExpr}, (∀ k ∈ e.fvars, ρ₁ k = ρ₂ k) → e.toRaw ρ₁ = e.toRaw ρ₂
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .fvar k, h => congrArg RawExpr.fvar (h k List.mem_cons_self)
  | .app f a, h => by
      simp only [toRaw, fvars, List.mem_append] at h ⊢
      exact congrArg₂ RawExpr.app (toRaw_eq_of_fvars fun k hk => h k (Or.inl hk))
        (toRaw_eq_of_fvars fun k hk => h k (Or.inr hk))
  | .lam d b, h => by
      simp only [toRaw, fvars, List.mem_append] at h ⊢
      exact congrArg₂ (fun x y => RawExpr.lam .anonymous x y .default)
        (toRaw_eq_of_fvars fun k hk => h k (Or.inl hk))
        (toRaw_eq_of_fvars fun k hk => h k (Or.inr hk))
  | .forallE d b, h => by
      simp only [toRaw, fvars, List.mem_append] at h ⊢
      exact congrArg₂ (fun x y => RawExpr.forallE .anonymous x y .default)
        (toRaw_eq_of_fvars fun k hk => h k (Or.inl hk))
        (toRaw_eq_of_fvars fun k hk => h k (Or.inr hk))
  | .letE t v b, h => by
      simp only [toRaw, fvars, List.mem_append] at h ⊢
      exact congrArg₃ (fun x y z => RawExpr.letE .anonymous x y z false)
        (toRaw_eq_of_fvars fun k hk => h k (Or.inl (Or.inl hk)))
        (toRaw_eq_of_fvars fun k hk => h k (Or.inl (Or.inr hk)))
        (toRaw_eq_of_fvars fun k hk => h k (Or.inr hk))
  | .proj tn i s, h => congrArg (RawExpr.proj tn i) (toRaw_eq_of_fvars h)

theorem toRaw_lift (ρ : Nat → UInt64) (delta : Nat) :
    ∀ (e : FExpr) (c : Nat), (e.lift delta c).toRaw ρ = (e.toRaw ρ).lift delta c
  | .bvar i, c => by by_cases h : i ≥ c <;> simp [lift, toRaw, RawExpr.lift, h]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, c => by simp [lift, toRaw, RawExpr.lift, toRaw_lift]
  | .lam d b, c => by simp [lift, toRaw, RawExpr.lift, toRaw_lift]
  | .forallE d b, c => by simp [lift, toRaw, RawExpr.lift, toRaw_lift]
  | .letE t v b, c => by simp [lift, toRaw, RawExpr.lift, toRaw_lift]
  | .proj tn i s, c => by simp [lift, toRaw, RawExpr.lift, toRaw_lift]

theorem toRaw_inst1 (ρ : Nat → UInt64) :
    ∀ (e repl : FExpr) (off : Nat),
      (e.inst1 repl off).toRaw ρ = (e.toRaw ρ).inst1 (repl.toRaw ρ) off
  | .bvar i, repl, off => by
      simp only [inst1, toRaw, RawExpr.inst1, RawExpr.instRev, List.length_singleton]
      by_cases hlt : i < off
      · simp [hlt, toRaw]
      · by_cases heq : i = off
        · rcases heq with rfl
          simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Nat.sub_self,
            Nat.zero_lt_one, List.getElem?_cons_zero]
          by_cases hpos : i > 0
          · simp [hpos, toRaw_lift]
          · simp [hpos]
        · have hne : (i == off) = false := beq_false_of_ne heq
          have hge : ¬ (i - off < 1) := by omega
          simp [hlt, hne, hge, toRaw]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, repl, off => by
      simp only [inst1, toRaw, RawExpr.inst1, RawExpr.instRev]
      exact congrArg₂ RawExpr.app (toRaw_inst1 ρ f repl off) (toRaw_inst1 ρ a repl off)
  | .lam d b, repl, off => by
      simp only [inst1, toRaw, RawExpr.inst1, RawExpr.instRev]
      exact congrArg₂ (fun x y => RawExpr.lam .anonymous x y .default)
        (toRaw_inst1 ρ d repl off) (toRaw_inst1 ρ b repl (off + 1))
  | .forallE d b, repl, off => by
      simp only [inst1, toRaw, RawExpr.inst1, RawExpr.instRev]
      exact congrArg₂ (fun x y => RawExpr.forallE .anonymous x y .default)
        (toRaw_inst1 ρ d repl off) (toRaw_inst1 ρ b repl (off + 1))
  | .letE t v b, repl, off => by
      simp only [inst1, toRaw, RawExpr.inst1, RawExpr.instRev]
      exact congrArg₃ (fun x y z => RawExpr.letE .anonymous x y z false)
        (toRaw_inst1 ρ t repl off) (toRaw_inst1 ρ v repl off) (toRaw_inst1 ρ b repl (off + 1))
  | .proj tn i s, repl, off => by
      simp only [inst1, toRaw, RawExpr.inst1, RawExpr.instRev]
      exact congrArg (RawExpr.proj tn i) (toRaw_inst1 ρ s repl off)

theorem toRaw_abstract1 {ρ : Nat → UInt64} {fid : Nat} :
    ∀ {e : FExpr} (off : Nat), (∀ k ∈ e.fvars, ρ k = ρ fid → k = fid) →
      (e.abstract1 fid off).toRaw ρ = (e.toRaw ρ).abstract1 (ρ fid) off
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .fvar k, off, hinj => by
      simp only [abstract1, toRaw, RawExpr.abstract1]
      by_cases hk : k = fid
      · subst hk; simp [toRaw]
      · have hne : ρ k ≠ ρ fid := fun h => hk (hinj k List.mem_cons_self h)
        simp [beq_false_of_ne hk, beq_false_of_ne hne, toRaw]
  | .app f a, off, hinj => by
      simp only [abstract1, toRaw, RawExpr.abstract1, fvars, List.mem_append] at hinj ⊢
      exact congrArg₂ RawExpr.app
        (toRaw_abstract1 off fun k hk => hinj k (Or.inl hk))
        (toRaw_abstract1 off fun k hk => hinj k (Or.inr hk))
  | .lam d b, off, hinj => by
      simp only [abstract1, toRaw, RawExpr.abstract1, fvars, List.mem_append] at hinj ⊢
      exact congrArg₂ (fun x y => RawExpr.lam .anonymous x y .default)
        (toRaw_abstract1 off fun k hk => hinj k (Or.inl hk))
        (toRaw_abstract1 (off + 1) fun k hk => hinj k (Or.inr hk))
  | .forallE d b, off, hinj => by
      simp only [abstract1, toRaw, RawExpr.abstract1, fvars, List.mem_append] at hinj ⊢
      exact congrArg₂ (fun x y => RawExpr.forallE .anonymous x y .default)
        (toRaw_abstract1 off fun k hk => hinj k (Or.inl hk))
        (toRaw_abstract1 (off + 1) fun k hk => hinj k (Or.inr hk))
  | .letE t v b, off, hinj => by
      simp only [abstract1, toRaw, RawExpr.abstract1, fvars, List.mem_append] at hinj ⊢
      exact congrArg₃ (fun x y z => RawExpr.letE .anonymous x y z false)
        (toRaw_abstract1 off fun k hk => hinj k (Or.inl (Or.inl hk)))
        (toRaw_abstract1 off fun k hk => hinj k (Or.inl (Or.inr hk)))
        (toRaw_abstract1 (off + 1) fun k hk => hinj k (Or.inr hk))
  | .proj tn i s, off, hinj =>
      congrArg (RawExpr.proj tn i) (toRaw_abstract1 off hinj)

theorem toRaw_substLevels (ρ : Nat → UInt64) (ps : List KName) (ls : List KLevel) :
    ∀ e : FExpr, (e.substLevels ps ls).toRaw ρ = (e.toRaw ρ).substLevels ps ls
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by simp [substLevels, toRaw, RawExpr.substLevels, toRaw_substLevels]
  | .lam d b => by simp [substLevels, toRaw, RawExpr.substLevels, toRaw_substLevels]
  | .forallE d b => by simp [substLevels, toRaw, RawExpr.substLevels, toRaw_substLevels]
  | .letE t v b => by simp [substLevels, toRaw, RawExpr.substLevels, toRaw_substLevels]
  | .proj tn i s => by simp [substLevels, toRaw, RawExpr.substLevels, toRaw_substLevels]

theorem toRaw_mkAppList (ρ : Nat → UInt64) (f : FExpr) (args : List FExpr) :
    (f.mkAppList args).toRaw ρ = (f.toRaw ρ).mkAppList (args.map (toRaw ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem mkAppList_append (f : FExpr) (xs ys : List FExpr) :
    f.mkAppList (xs ++ ys) = (f.mkAppList xs).mkAppList ys :=
  List.foldl_append

theorem fvars_lift (delta : Nat) : ∀ (e : FExpr) (c : Nat), (e.lift delta c).fvars = e.fvars
  | .bvar i, c => by unfold lift; split <;> rfl
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, c => by simp [lift, fvars, fvars_lift]
  | .lam d b, c => by simp [lift, fvars, fvars_lift]
  | .forallE d b, c => by simp [lift, fvars, fvars_lift]
  | .letE t v b, c => by simp [lift, fvars, fvars_lift]
  | .proj _ _ s, c => fvars_lift delta s c

theorem fvars_inst1_sub :
    ∀ (e repl : FExpr) (off k : Nat),
      k ∈ (e.inst1 repl off).fvars → k ∈ e.fvars ∨ k ∈ repl.fvars
  | .bvar i, repl, off, k, hk => by
      simp only [inst1] at hk
      split at hk
      · cases hk
      · split at hk
        · split at hk
          · rw [fvars_lift] at hk; exact Or.inr hk
          · exact Or.inr hk
        · cases hk
  | .fvar j, _, _, k, hk => Or.inl hk
  | .sort _, _, _, _, hk | .const _ _, _, _, _, hk
  | .natLit _, _, _, _, hk | .strLit _, _, _, _, hk => nomatch hk
  | .app f a, repl, off, k, hk | .lam f a, repl, off, k, hk | .forallE f a, repl, off, k, hk => by
      simp only [inst1, fvars, List.mem_append] at hk ⊢
      rcases hk with h | h
      · exact (fvars_inst1_sub f repl _ k h).imp Or.inl id
      · exact (fvars_inst1_sub a repl _ k h).imp Or.inr id
  | .letE t v b, repl, off, k, hk => by
      simp only [inst1, fvars, List.mem_append] at hk ⊢
      rcases hk with (h | h) | h
      · exact (fvars_inst1_sub t repl off k h).imp (Or.inl ∘ Or.inl) id
      · exact (fvars_inst1_sub v repl off k h).imp (Or.inl ∘ Or.inr) id
      · exact (fvars_inst1_sub b repl (off + 1) k h).imp Or.inr id
  | .proj _ _ s, repl, off, k, hk => fvars_inst1_sub s repl off k hk

theorem fvars_abstract1_sub (fid : Nat) :
    ∀ (e : FExpr) (off k : Nat),
      k ∈ (e.abstract1 fid off).fvars → k ∈ e.fvars ∧ k ≠ fid
  | .bvar _, _, _, hk | .sort _, _, _, hk | .const _ _, _, _, hk
  | .natLit _, _, _, hk | .strLit _, _, _, hk => nomatch hk
  | .fvar j, off, k, hk => by
      simp only [abstract1] at hk
      by_cases h : j = fid
      · subst h; simp [fvars] at hk
      · simp [beq_false_of_ne h, fvars] at hk; subst hk; exact ⟨List.mem_cons_self, h⟩
  | .app f a, off, k, hk | .lam f a, off, k, hk | .forallE f a, off, k, hk => by
      simp only [abstract1, fvars, List.mem_append] at hk ⊢
      rcases hk with h | h
      · exact ⟨Or.inl (fvars_abstract1_sub fid f _ k h).1, (fvars_abstract1_sub fid f _ k h).2⟩
      · exact ⟨Or.inr (fvars_abstract1_sub fid a _ k h).1, (fvars_abstract1_sub fid a _ k h).2⟩
  | .letE t v b, off, k, hk => by
      simp only [abstract1, fvars, List.mem_append] at hk ⊢
      rcases hk with (h | h) | h
      · exact ⟨Or.inl (Or.inl (fvars_abstract1_sub fid t off k h).1), (fvars_abstract1_sub fid t off k h).2⟩
      · exact ⟨Or.inl (Or.inr (fvars_abstract1_sub fid v off k h).1), (fvars_abstract1_sub fid v off k h).2⟩
      · exact ⟨Or.inr (fvars_abstract1_sub fid b (off + 1) k h).1, (fvars_abstract1_sub fid b (off + 1) k h).2⟩
  | .proj _ _ s, off, k, hk => fvars_abstract1_sub fid s off k hk

theorem fvars_substLevels (ps : List KName) (ls : List KLevel) :
    ∀ e : FExpr, (e.substLevels ps ls).fvars = e.fvars
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a | .lam f a | .forallE f a => by simp [substLevels, fvars, fvars_substLevels]
  | .letE t v b => by simp [substLevels, fvars, fvars_substLevels]
  | .proj _ _ s => fvars_substLevels ps ls s

theorem fvars_mkAppList (f : FExpr) (args : List FExpr) (k : Nat) :
    k ∈ (f.mkAppList args).fvars ↔ k ∈ f.fvars ∨ ∃ a ∈ args, k ∈ a.fvars := by
  induction args generalizing f with
  | nil => simp [mkAppList]
  | cons a as ih =>
      simp only [mkAppList, List.foldl_cons] at ih ⊢
      rw [ih (.app f a)]
      simp only [fvars, List.mem_append, List.mem_cons]
      constructor
      · rintro ((hf | ha) | ⟨x, hx, hkx⟩)
        · exact Or.inl hf
        · exact Or.inr ⟨a, Or.inl rfl, ha⟩
        · exact Or.inr ⟨x, Or.inr hx, hkx⟩
      · rintro (hf | ⟨x, rfl | hx, hkx⟩)
        · exact Or.inl (Or.inl hf)
        · exact Or.inl (Or.inr hkx)
        · exact Or.inr ⟨x, hx, hkx⟩

/-- Structural `bvar`-occurrence test at depth `offset` (`noBVar e 0 = true` means `inst1` is identity). -/
def noBVar : FExpr → Nat → Bool
  | .bvar i, off => i != off
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => true
  | .app f a, off => f.noBVar off && a.noBVar off
  | .lam d b, off | .forallE d b, off => d.noBVar off && b.noBVar (off + 1)
  | .letE t v b, off => t.noBVar off && v.noBVar off && b.noBVar (off + 1)
  | .proj _ _ s, off => s.noBVar off

/-- No loose `bvar` ≥ `depth`. -/
def closedAt : FExpr → Nat → Bool
  | .bvar i, d => decide (i < d)
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => true
  | .app f a, d => f.closedAt d && a.closedAt d
  | .lam t b, d | .forallE t b, d => t.closedAt d && b.closedAt (d + 1)
  | .letE t v b, d => t.closedAt d && v.closedAt d && b.closedAt (d + 1)
  | .proj _ _ s, d => s.closedAt d

theorem inst1_eq_self_of_closedAt {e repl : FExpr} :
    ∀ {off : Nat}, e.closedAt off = true → e.inst1 repl off = e := by
  induction e with
  | bvar i =>
      intro off h; simp only [closedAt, decide_eq_true_eq] at h; simp [inst1, h]
  | fvar _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
  | app f a ihf iha =>
      intro off h; simp only [closedAt, Bool.and_eq_true] at h
      simp [inst1, ihf h.1, iha h.2]
  | lam d b ihd ihb | forallE d b ihd ihb =>
      intro off h; simp only [closedAt, Bool.and_eq_true] at h
      simp [inst1, ihd h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
      intro off h; simp only [closedAt, Bool.and_eq_true] at h
      simp [inst1, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj tn i s ihs =>
      intro off h; simp [inst1, ihs h]

theorem toRaw_inst1_eq_of_closed {ρ : Nat → UInt64} {e : FExpr}
    (hc : ∀ x : FExpr, e.inst1 x 0 = e) (r : RawExpr) :
    (e.toRaw ρ).inst1 r 0 = e.toRaw ρ := by
  have hgo : ∀ (t : FExpr) (off : Nat), (∀ x : FExpr, t.inst1 x off = t) →
      (t.toRaw ρ).inst1 r off = t.toRaw ρ := by
    intro t; induction t with
    | bvar i =>
        intro off h
        have h0 := h (.natLit 0)
        simp only [inst1] at h0
        by_cases hlt : i < off
        · simp [toRaw, RawExpr.inst1, RawExpr.instRev, hlt]
        · by_cases heq : i = off
          · rcases heq with rfl
            simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, lift, ite_self] at h0
            cases h0
          · have hne : (i == off) = false := beq_false_of_ne heq
            simp only [hlt, ↓reduceIte, hne] at h0
            have := FExpr.bvar.inj h0; omega
    | fvar _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
    | app f a ihf iha =>
        intro off h
        simp only [toRaw, RawExpr.inst1, RawExpr.instRev]
        exact congrArg₂ RawExpr.app
          (ihf off fun x => (FExpr.app.inj (h x)).1)
          (iha off fun x => (FExpr.app.inj (h x)).2)
    | lam d b ihd ihb =>
        intro off h
        simp only [toRaw, RawExpr.inst1, RawExpr.instRev]
        exact congrArg₂ (fun x y => RawExpr.lam .anonymous x y .default)
          (ihd off fun x => (FExpr.lam.inj (h x)).1)
          (ihb (off + 1) fun x => (FExpr.lam.inj (h x)).2)
    | forallE d b ihd ihb =>
        intro off h
        simp only [toRaw, RawExpr.inst1, RawExpr.instRev]
        exact congrArg₂ (fun x y => RawExpr.forallE .anonymous x y .default)
          (ihd off fun x => (FExpr.forallE.inj (h x)).1)
          (ihb (off + 1) fun x => (FExpr.forallE.inj (h x)).2)
    | letE t v b iht ihv ihb =>
        intro off h
        simp only [toRaw, RawExpr.inst1, RawExpr.instRev]
        exact congrArg₃ (fun x y z => RawExpr.letE .anonymous x y z false)
          (iht off fun x => (FExpr.letE.inj (h x)).1)
          (ihv off fun x => (FExpr.letE.inj (h x)).2.1)
          (ihb (off + 1) fun x => (FExpr.letE.inj (h x)).2.2)
    | proj tn i s ihs =>
        intro off h
        simp only [toRaw, RawExpr.inst1, RawExpr.instRev]
        exact congrArg (RawExpr.proj tn i) (ihs off fun x => (FExpr.proj.inj (h x)).2.2)
  exact hgo e 0 hc

end FExpr

/-- Structural equality on `FExpr` modulo semantic universe level equivalence. -/
inductive FAlphaEq : FExpr → FExpr → Prop where
  | bvar (i : Nat) : FAlphaEq (.bvar i) (.bvar i)
  | fvar (k : Nat) : FAlphaEq (.fvar k) (.fvar k)
  | sort (u v : KLevel) (h : Level.SemEq u v) : FAlphaEq (.sort u) (.sort v)
  | const (nm : KName) (us vs : List KLevel) (h : LevelListSemEq us vs) :
      FAlphaEq (.const nm us) (.const nm vs)
  | app {f₁ f₂ a₁ a₂} : FAlphaEq f₁ f₂ → FAlphaEq a₁ a₂ → FAlphaEq (.app f₁ a₁) (.app f₂ a₂)
  | lam {d₁ d₂ b₁ b₂} : FAlphaEq d₁ d₂ → FAlphaEq b₁ b₂ → FAlphaEq (.lam d₁ b₁) (.lam d₂ b₂)
  | forallE {d₁ d₂ b₁ b₂} :
      FAlphaEq d₁ d₂ → FAlphaEq b₁ b₂ → FAlphaEq (.forallE d₁ b₁) (.forallE d₂ b₂)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂} :
      FAlphaEq t₁ t₂ → FAlphaEq v₁ v₂ → FAlphaEq b₁ b₂ →
      FAlphaEq (.letE t₁ v₁ b₁) (.letE t₂ v₂ b₂)
  | natLit (n : Nat) : FAlphaEq (.natLit n) (.natLit n)
  | strLit (s : String) : FAlphaEq (.strLit s) (.strLit s)
  | proj (tn : KName) (idx : Nat) {s₁ s₂} :
      FAlphaEq s₁ s₂ → FAlphaEq (.proj tn idx s₁) (.proj tn idx s₂)

theorem FAlphaEq.refl : ∀ e : FExpr, FAlphaEq e e
  | .bvar i => .bvar i
  | .fvar k => .fvar k
  | .sort u => .sort u u (fun _ => rfl)
  | .const nm us => .const nm us us (LevelListSemEq.refl us)
  | .app f a => .app (refl f) (refl a)
  | .lam d b => .lam (refl d) (refl b)
  | .forallE d b => .forallE (refl d) (refl b)
  | .letE t v b => .letE (refl t) (refl v) (refl b)
  | .natLit n => .natLit n
  | .strLit s => .strLit s
  | .proj tn i s => .proj tn i (refl s)

theorem FAlphaEq.symm {a b : FExpr} (h : FAlphaEq a b) : FAlphaEq b a := by
  induction h with
  | bvar i => exact .bvar i
  | fvar k => exact .fvar k
  | sort u v hu => exact .sort v u (fun ρ => (hu ρ).symm)
  | const nm us vs hus => exact .const nm vs us hus.symm
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihd ihb => exact .lam ihd ihb
  | forallE _ _ ihd ihb => exact .forallE ihd ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | natLit n => exact .natLit n
  | strLit s => exact .strLit s
  | proj tn i _ ihs => exact .proj tn i ihs

theorem FAlphaEq.trans {a b c : FExpr} (h₁ : FAlphaEq a b) (h₂ : FAlphaEq b c) : FAlphaEq a c := by
  induction h₁ generalizing c with
  | bvar i => cases h₂; exact .bvar i
  | fvar k => cases h₂; exact .fvar k
  | sort u v hu => cases h₂ with | sort _ w hv => exact .sort u w (fun ρ => (hu ρ).trans (hv ρ))
  | const nm us vs hus => cases h₂ with | const _ _ ws hvs => exact .const nm us ws (hus.trans hvs)
  | app _ _ ihf iha => cases h₂ with | app hf ha => exact .app (ihf hf) (iha ha)
  | lam _ _ ihd ihb => cases h₂ with | lam hd hb => exact .lam (ihd hd) (ihb hb)
  | forallE _ _ ihd ihb => cases h₂ with | forallE hd hb => exact .forallE (ihd hd) (ihb hb)
  | letE _ _ _ iht ihv ihb => cases h₂ with | letE ht hv hb => exact .letE (iht ht) (ihv hv) (ihb hb)
  | natLit n => cases h₂; exact .natLit n
  | strLit s => cases h₂; exact .strLit s
  | proj tn i _ ihs => cases h₂ with | proj _ _ hs => exact .proj tn i (ihs hs)

theorem FAlphaEq.fvars_eq {a b : FExpr} (h : FAlphaEq a b) : a.fvars = b.fvars := by
  induction h with
  | bvar _ | fvar _ | sort _ _ _ | const _ _ _ _ | natLit _ | strLit _ => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => simp [FExpr.fvars, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [FExpr.fvars, ih1, ih2, ih3]
  | proj _ _ _ ih => exact ih

theorem FAlphaEq.toRaw (ρ : Nat → UInt64) {a b : FExpr} (h : FAlphaEq a b) :
    RawAlphaEq (a.toRaw ρ) (b.toRaw ρ) := by
  induction h with
  | bvar i => exact .bvar i
  | fvar k => exact .fvar (ρ k)
  | sort u v hu => exact .sort u v hu
  | const nm us vs hus => exact .const nm us vs hus
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam _ _ _ _ ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE _ _ _ _ ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE _ _ _ _ ih1 ih2 ih3
  | natLit n => exact .natLit n
  | strLit s => exact .strLit s
  | proj tn i _ ih => exact .proj tn i ih

/-- Pure structural `String` literal expansion matching `Spec.strLitToRaw`. -/
def strLitToFExpr (s : String) : FExpr :=
  let listChar := .const KName.charName []
  let nilExpr := .app (.const KName.listNilName [.zero]) listChar
  let charList := s.toList.foldr (fun c acc =>
    let charExpr := .app (.const KName.charOfNat []) (.natLit c.toNat)
    .app (.app (.app (.const KName.listConsName [.zero]) listChar) charExpr) acc) nilExpr
  .app (.const KName.stringOfList []) charList

theorem strLitToFExpr_toRaw (ρ : Nat → UInt64) (s : String) :
    (strLitToFExpr s).toRaw ρ = strLitToRaw s := by
  unfold strLitToFExpr strLitToRaw
  apply congrArg (RawExpr.app (.const KName.stringOfList []))
  induction s.toList with
  | nil => rfl
  | cons c cs ih => simp only [List.foldr_cons, FExpr.toRaw, ih]

theorem strLitToFExpr_fvars (s : String) : (strLitToFExpr s).fvars = [] := by
  unfold strLitToFExpr; simp only [FExpr.fvars, List.nil_append]
  induction s.toList with
  | nil => rfl
  | cons c cs ih => simp [List.foldr_cons, FExpr.fvars, ih]

/-! ## 2. Canonical Quotient & Equality Schemas -/

def expectedEqTy (u : KName) : FExpr :=
  .forallE (.sort (.param u))
    (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))

def expectedEqReflTy (u : KName) : FExpr :=
  .forallE (.sort (.param u))
    (.forallE (.bvar 0)
      (.app (.app (.app (.const KName.eqName [.param u]) (.bvar 1)) (.bvar 0)) (.bvar 0)))

def expectedQuotTy (u : KName) : FExpr :=
  .forallE (.sort (.param u))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.sort (.param u)))

def expectedQuotMkTy (u : KName) : FExpr :=
  .forallE (.sort (.param u))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.bvar 1)
        (.app (.app (.const KName.quotName [.param u]) (.bvar 2)) (.bvar 1))))

def expectedQuotLiftTy (u v : KName) : FExpr :=
  .forallE (.sort (.param u))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE (.sort (.param v))
        (.forallE (.forallE (.bvar 2) (.bvar 1))
          (.forallE
            (.forallE (.bvar 3)
              (.forallE (.bvar 4)
                (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
                  (.app (.app (.app (.const KName.eqName [.param v]) (.bvar 4))
                    (.app (.bvar 3) (.bvar 2)))
                    (.app (.bvar 3) (.bvar 1))))))
            (.forallE (.app (.app (.const KName.quotName [.param u]) (.bvar 4)) (.bvar 3))
              (.bvar 3))))))

def expectedQuotIndTy (u : KName) : FExpr :=
  .forallE (.sort (.param u))
    (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
      (.forallE
        (.forallE (.app (.app (.const KName.quotName [.param u]) (.bvar 1)) (.bvar 0)) (.sort .zero))
        (.forallE
          (.forallE (.bvar 2)
            (.app (.bvar 1)
              (.app (.app (.app (.const KName.quotMkName [.param u]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
          (.forallE (.app (.app (.const KName.quotName [.param u]) (.bvar 3)) (.bvar 2))
            (.app (.bvar 2) (.bvar 0))))))

/-- Exact canonical quotient schema predicate. -/
def QuotSchemaMatch (nm : KName) (lps : List KName) (ty : FExpr) (kind : QuotKind) : Prop :=
  match kind with
  | .type => nm = KName.quotName ∧ ∃ u, lps = [u] ∧ FAlphaEq ty (expectedQuotTy u)
  | .ctor => nm = KName.quotMkName ∧ ∃ u, lps = [u] ∧ FAlphaEq ty (expectedQuotMkTy u)
  | .lift => nm = KName.quotLiftName ∧ ∃ u v, lps = [u, v] ∧ u ≠ v ∧ FAlphaEq ty (expectedQuotLiftTy u v)
  | .ind  => nm = KName.quotIndName ∧ ∃ u, lps = [u] ∧ FAlphaEq ty (expectedQuotIndTy u)

/-! ## 3. Environment & Finite Local Context -/

structure FRecRule where
  ctor    : KName
  nfields : Nat
  rhs     : FExpr
  deriving Repr

def FRecRule.toRaw (r : FRecRule) : RawRecRule :=
  ⟨r.ctor, r.nfields, r.rhs.toRawClosed⟩

inductive FConstInfo where
  | axiomInfo  (name : KName) (lparams : List KName) (type : FExpr) (isUnsafe : Bool)
  | defnInfo   (name : KName) (lparams : List KName) (type value : FExpr) (safety : Safety)
  | thmInfo    (name : KName) (lparams : List KName) (type value : FExpr)
  | opaqueInfo (name : KName) (lparams : List KName) (type value : FExpr) (isUnsafe : Bool)
  | quotInfo   (name : KName) (lparams : List KName) (type : FExpr) (kind : QuotKind)
  | inductInfo (name : KName) (lparams : List KName) (type : FExpr)
               (numParams numIndices numNested : Nat) (all ctors : List KName)
               (isRec isReflexive isUnsafe : Bool)
  | ctorInfo   (name : KName) (lparams : List KName) (type : FExpr)
               (induct : KName) (cidx numParams numFields : Nat) (isUnsafe : Bool)
  | recInfo    (name : KName) (lparams : List KName) (type : FExpr)
               (all : List KName) (numParams numIndices numMotives numMinors : Nat)
               (rules : List FRecRule) (k isUnsafe : Bool)
  deriving Repr

namespace FConstInfo

def name : FConstInfo → KName
  | .axiomInfo n .. | .defnInfo n .. | .thmInfo n .. | .opaqueInfo n ..
  | .quotInfo n .. | .inductInfo n .. | .ctorInfo n .. | .recInfo n .. => n

def levelParams : FConstInfo → List KName
  | .axiomInfo _ ls .. | .defnInfo _ ls .. | .thmInfo _ ls .. | .opaqueInfo _ ls ..
  | .quotInfo _ ls .. | .inductInfo _ ls .. | .ctorInfo _ ls .. | .recInfo _ ls .. => ls

def type : FConstInfo → FExpr
  | .axiomInfo _ _ t .. | .defnInfo _ _ t .. | .thmInfo _ _ t .. | .opaqueInfo _ _ t ..
  | .quotInfo _ _ t .. | .inductInfo _ _ t .. | .ctorInfo _ _ t .. | .recInfo _ _ t .. => t

def deltaValue? : FConstInfo → Option FExpr
  | .defnInfo _ _ _ v _ => some v
  | .thmInfo _ _ _ v => some v
  | _ => none

def isUnsafe : FConstInfo → Bool
  | .axiomInfo _ _ _ u => u
  | .defnInfo _ _ _ _ s => s == .unsafe_
  | .thmInfo .. | .quotInfo .. => false
  | .opaqueInfo _ _ _ _ u => u
  | .inductInfo _ _ _ _ _ _ _ _ _ _ u => u
  | .ctorInfo _ _ _ _ _ _ _ u => u
  | .recInfo _ _ _ _ _ _ _ _ _ _ u => u

def isPartial : FConstInfo → Bool
  | .defnInfo _ _ _ _ s => s == .partial_
  | _ => false

/-- All stored expressions in `ci` have zero free variables. -/
def fvarsClosed : FConstInfo → Prop
  | .axiomInfo _ _ t _ | .quotInfo _ _ t _ | .inductInfo _ _ t .. | .ctorInfo _ _ t .. =>
      t.fvars = []
  | .defnInfo _ _ t v _ | .thmInfo _ _ t v | .opaqueInfo _ _ t v _ =>
      t.fvars = [] ∧ v.fvars = []
  | .recInfo _ _ t _ _ _ _ _ rules _ _ =>
      t.fvars = [] ∧ ∀ r ∈ rules, r.rhs.fvars = []

def toRaw : FConstInfo → RawConstInfo
  | .axiomInfo n ls t u => .axiomInfo n ls t.toRawClosed u
  | .defnInfo n ls t v s => .defnInfo n ls t.toRawClosed v.toRawClosed s
  | .thmInfo n ls t v => .thmInfo n ls t.toRawClosed v.toRawClosed
  | .opaqueInfo n ls t v u => .opaqueInfo n ls t.toRawClosed v.toRawClosed u
  | .quotInfo n ls t k => .quotInfo n ls t.toRawClosed k
  | .inductInfo n ls t np ni nn all cs ir ifl u =>
      .inductInfo n ls t.toRawClosed np ni nn all cs ir ifl u
  | .ctorInfo n ls t ind ci np nf u =>
      .ctorInfo n ls t.toRawClosed ind ci np nf u
  | .recInfo n ls t all np ni nmot nmin rs k u =>
      .recInfo n ls t.toRawClosed all np ni nmot nmin (rs.map FRecRule.toRaw) k u

theorem toRaw_name (ci : FConstInfo) : ci.toRaw.name = ci.name := by
  cases ci <;> rfl

theorem toRaw_levelParams (ci : FConstInfo) : ci.toRaw.levelParams = ci.levelParams := by
  cases ci <;> rfl

theorem toRaw_type (ci : FConstInfo) : ci.toRaw.type = ci.type.toRawClosed := by
  cases ci <;> rfl

theorem toRaw_deltaValue? (ci : FConstInfo) :
    ci.toRaw.deltaValue? = ci.deltaValue?.map FExpr.toRawClosed := by
  cases ci <;> rfl

theorem toRaw_isUnsafe (ci : FConstInfo) : ci.toRaw.isUnsafe = ci.isUnsafe := by
  cases ci <;> rfl

theorem toRaw_isPartial (ci : FConstInfo) : ci.toRaw.isPartial = ci.isPartial := by
  cases ci <;> rfl

end FConstInfo

structure FEnv where
  lookup   : KName → Option FConstInfo
  quotInit : Bool

def FEnv.empty : FEnv := ⟨fun _ => none, false⟩

def FEnv.extend (E : FEnv) (ci : FConstInfo) : FEnv :=
  { E with lookup := fun n => if n == ci.name then some ci else E.lookup n }

def FEnv.fvarsClosed (E : FEnv) : Prop :=
  ∀ nm ci, E.lookup nm = some ci → ci.fvarsClosed

def FEnv.toRaw (E : FEnv) : RawEnv :=
  ⟨fun n => (E.lookup n).map FConstInfo.toRaw, E.quotInit⟩

theorem FEnv.toRaw_extend (E : FEnv) (ci : FConstInfo) :
    (E.extend ci).toRaw = E.toRaw.extend ci.toRaw := by
  simp only [FEnv.toRaw, FEnv.extend, RawEnv.extend, FConstInfo.toRaw_name]
  congr 1; funext n; split <;> rfl

theorem FEnv.toRaw_foldl_extend (xs : List FConstInfo) (E : FEnv) :
    (xs.foldl FEnv.extend E).toRaw = (xs.map FConstInfo.toRaw).foldl RawEnv.extend E.toRaw := by
  induction xs generalizing E with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, FEnv.toRaw_extend, ih]

inductive FLocalDecl where
  | cdecl (type : FExpr)
  | ldecl (type val : FExpr)
  deriving Repr

def FLocalDecl.type : FLocalDecl → FExpr
  | .cdecl t | .ldecl t _ => t

def FLocalDecl.val? : FLocalDecl → Option FExpr
  | .cdecl _ => none
  | .ldecl _ v => some v

def FLocalDecl.fvars : FLocalDecl → List Nat
  | .cdecl t => t.fvars
  | .ldecl t v => t.fvars ++ v.fvars

def FLocalDecl.toRaw (ρ : Nat → UInt64) : FLocalDecl → RawLocalDecl
  | .cdecl t => .cdecl (t.toRaw ρ)
  | .ldecl t v => .ldecl (t.toRaw ρ) (v.toRaw ρ)

abbrev FLCtx := List (Nat × FLocalDecl)

def FLCtx.lookup (Γ : FLCtx) (k : Nat) : Option FLocalDecl :=
  (Γ.find? (·.1 == k)).map Prod.snd

def FLCtx.dom (Γ : FLCtx) : List Nat := Γ.map Prod.fst

/-- All free variables of every entry in `Γ` belong to `Γ.dom`, and `Γ.dom` is duplicate-free. -/
def FLCtx.wf (Γ : FLCtx) : Prop :=
  Γ.dom.Nodup ∧ ∀ p ∈ Γ, ∀ k ∈ p.2.fvars, k ∈ Γ.dom

/-- Single-step `Nat` literal reduction on `FExpr` (exact mirror of `Spec.NatLitStep`). -/
inductive FNatLitStep : FExpr → FExpr → Prop where
  | succ (n : Nat) :
      FNatLitStep (.app (.const KName.natSuccName []) (.natLit n)) (.natLit (n + 1))
  | succZero :
      FNatLitStep (.app (.const KName.natSuccName []) (.const KName.natZeroName [])) (.natLit 1)
  | binOp (nm : KName) (op : Nat → Nat → Nat) (a b : Nat) (ea eb : FExpr)
      (ha : ea = .natLit a ∨ (a = 0 ∧ ea = .const KName.natZeroName []))
      (hb : eb = .natLit b ∨ (b = 0 ∧ eb = .const KName.natZeroName []))
      (hop : (nm = KName.natAddName ∧ op = Nat.add) ∨
             (nm = KName.natSubName ∧ op = Nat.sub) ∨
             (nm = KName.natMulName ∧ op = Nat.mul) ∨
             (nm = KName.natPowName ∧ op = Nat.pow) ∨
             (nm = KName.natGcdName ∧ op = Nat.gcd) ∨
             (nm = KName.natModName ∧ op = Nat.mod) ∨
             (nm = KName.natDivName ∧ op = Nat.div) ∨
             (nm = KName.natLandName ∧ op = Nat.land) ∨
             (nm = KName.natLorName ∧ op = Nat.lor) ∨
             (nm = KName.natXorName ∧ op = Nat.xor) ∨
             (nm = KName.natShlName ∧ op = Nat.shiftLeft) ∨
             (nm = KName.natShrName ∧ op = Nat.shiftRight)) :
      FNatLitStep (.app (.app (.const nm []) ea) eb) (.natLit (op a b))
  | binPred (nm : KName) (pred : Nat → Nat → Bool) (a b : Nat) (ea eb : FExpr)
      (ha : ea = .natLit a ∨ (a = 0 ∧ ea = .const KName.natZeroName []))
      (hb : eb = .natLit b ∨ (b = 0 ∧ eb = .const KName.natZeroName []))
      (hpred : (nm = KName.natBeqName ∧ pred = Nat.beq) ∨
               (nm = KName.natBleName ∧ pred = Nat.ble)) :
      FNatLitStep (.app (.app (.const nm []) ea) eb)
        (.const (if pred a b then KName.boolTrueName else KName.boolFalseName) [])

theorem FNatLitStep.toRaw (ρ : Nat → UInt64) {a b : FExpr} (h : FNatLitStep a b) :
    NatLitStep (a.toRaw ρ) (b.toRaw ρ) := by
  cases h with
  | succ n => exact .succ n
  | succZero => exact .succZero
  | binOp nm op a b ea eb ha hb hop =>
      exact .binOp nm op a b (ea.toRaw ρ) (eb.toRaw ρ)
        (ha.elim (fun h => Or.inl (h ▸ rfl)) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2 ▸ rfl⟩))
        (hb.elim (fun h => Or.inl (h ▸ rfl)) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2 ▸ rfl⟩))
        hop
  | binPred nm pred a b ea eb ha hb hpred =>
      exact .binPred nm pred a b (ea.toRaw ρ) (eb.toRaw ρ)
        (ha.elim (fun h => Or.inl (h ▸ rfl)) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2 ▸ rfl⟩))
        (hb.elim (fun h => Or.inl (h ▸ rfl)) (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2 ▸ rfl⟩))
        hpred

/-! ## 4. Strict Fresh-Binder Typing & Conversion (`FHasType`, `FIsDefEq`) -/

mutual

/-- Cofinite fresh-binder typing judgment parameterized by `allowPI` and live-context cap `cap`. -/
inductive FHasType (allowPI : Bool) (E : FEnv) (ps : List KName) (safety : Safety) (cap : Nat) :
    FLCtx → FExpr → FExpr → Prop where
  | sort (Γ : FLCtx) (u : KLevel) (hscope : Level.paramsInScope ps u = true) :
      FHasType allowPI E ps safety cap Γ (.sort u) (.sort (.succ u))
  | fvar (Γ : FLCtx) (fid : Nat) (d : FLocalDecl) (h : Γ.lookup fid = some d) :
      FHasType allowPI E ps safety cap Γ (.fvar fid) d.type
  | const (Γ : FLCtx) (nm : KName) (ls : List KLevel) (ci : FConstInfo)
      (hfind : E.lookup nm = some ci)
      (hlen : ls.length = ci.levelParams.length)
      (hsafe : ci.isUnsafe = true → safety = .unsafe_)
      (hpart : ci.isPartial = true → safety ≠ .safe)
      (hscope : ∀ l ∈ ls, Level.paramsInScope ps l = true) :
      FHasType allowPI E ps safety cap Γ (.const nm ls) (ci.type.substLevels ci.levelParams ls)
  | app {Γ f a dType body aType}
      (hf : FHasType allowPI E ps safety cap Γ f (.forallE dType body))
      (ha : FHasType allowPI E ps safety cap Γ a aType)
      (hconv : FIsDefEq allowPI E ps safety cap Γ aType dType) :
      FHasType allowPI E ps safety cap Γ (.app f a) (body.inst1 a)
  | lam {Γ dom body u bodyTy} (avoid : List Nat)
      (hcap : Γ.length < cap)
      (hbodyTyClosed : bodyTy.closedAt 1 = true)
      (hdom : FHasType allowPI E ps safety cap Γ dom (.sort u))
      (hbody : ∀ k, k ∉ avoid →
        FHasType allowPI E ps safety cap ((k, .cdecl dom) :: Γ)
          (body.inst1 (.fvar k)) (bodyTy.inst1 (.fvar k))) :
      FHasType allowPI E ps safety cap Γ (.lam dom body) (.forallE dom bodyTy)
  | forallE {Γ dom body u v} (avoid : List Nat)
      (hcap : Γ.length < cap)
      (hdom : FHasType allowPI E ps safety cap Γ dom (.sort u))
      (hbody : ∀ k, k ∉ avoid →
        FHasType allowPI E ps safety cap ((k, .cdecl dom) :: Γ)
          (body.inst1 (.fvar k)) (.sort v)) :
      FHasType allowPI E ps safety cap Γ (.forallE dom body) (.sort (.imax u v))
  | letE {Γ ty val body u valTy bodyTy} (avoid : List Nat)
      (hcap : Γ.length < cap)
      (hbodyTyClosed : bodyTy.closedAt 1 = true)
      (hty : FHasType allowPI E ps safety cap Γ ty (.sort u))
      (hval : FHasType allowPI E ps safety cap Γ val valTy)
      (hconv : FIsDefEq allowPI E ps safety cap Γ valTy ty)
      (hbody : ∀ k, k ∉ avoid →
        FHasType allowPI E ps safety cap ((k, .ldecl ty val) :: Γ)
          (body.inst1 (.fvar k)) (bodyTy.inst1 (.fvar k))) :
      FHasType allowPI E ps safety cap Γ (.letE ty val body) (.letE ty val bodyTy)
  | natLit (Γ : FLCtx) (n : Nat) (hNat : (E.lookup KName.natName).isSome = true) :
      FHasType allowPI E ps safety cap Γ (.natLit n) (.const KName.natName [])
  | strLit (Γ : FLCtx) (s : String)
      (hStr : (E.lookup KName.stringName).isSome = true)
      (hChar : (E.lookup KName.charOfNat).isSome = true)
      (hOfList : (E.lookup KName.stringOfList).isSome = true) :
      FHasType allowPI E ps safety cap Γ (.strLit s) (.const KName.stringName [])
  | proj {Γ tn idx s sTy indLvls indArgs fieldTy}
      (hs : FHasType allowPI E ps safety cap Γ s sTy)
      (hstruct : FIsDefEq allowPI E ps safety cap Γ sTy ((FExpr.const tn indLvls).mkAppList indArgs))
      (hvalid : FProjFieldType allowPI E ps safety cap Γ tn idx s indLvls indArgs fieldTy) :
      FHasType allowPI E ps safety cap Γ (.proj tn idx s) fieldTy
  | conv {Γ e T₁ T₂}
      (he : FHasType allowPI E ps safety cap Γ e T₁)
      (heq : FIsDefEq allowPI E ps safety cap Γ T₁ T₂) :
      FHasType allowPI E ps safety cap Γ e T₂

/-- Cofinite fresh-binder conversion judgment. Binder congruence rules quantify cofinitely
    over `k ∉ avoid`, preventing the `fresh_eq` variable-capture collapse of raw `Spec.IsDefEq`.
    When `allowPI = false`, `proofIrrel` is excluded and closed universes are proved separated. -/
inductive FIsDefEq (allowPI : Bool) (E : FEnv) (ps : List KName) (safety : Safety) (cap : Nat) :
    FLCtx → FExpr → FExpr → Prop where
  | alpha {Γ t s} (h : FAlphaEq t s) : FIsDefEq allowPI E ps safety cap Γ t s
  | symm {Γ t s} (h : FIsDefEq allowPI E ps safety cap Γ t s) :
      FIsDefEq allowPI E ps safety cap Γ s t
  | trans {Γ t m s}
      (h₁ : FIsDefEq allowPI E ps safety cap Γ t m)
      (h₂ : FIsDefEq allowPI E ps safety cap Γ m s) :
      FIsDefEq allowPI E ps safety cap Γ t s
  | appCong {Γ f₁ f₂ a₁ a₂}
      (hf : FIsDefEq allowPI E ps safety cap Γ f₁ f₂)
      (ha : FIsDefEq allowPI E ps safety cap Γ a₁ a₂) :
      FIsDefEq allowPI E ps safety cap Γ (.app f₁ a₁) (.app f₂ a₂)
  | lamCong {Γ d₁ d₂ b₁ b₂} (avoid : List Nat)
      (hcap : Γ.length < cap)
      (hd : FIsDefEq allowPI E ps safety cap Γ d₁ d₂)
      (hb : ∀ k, k ∉ avoid →
        FIsDefEq allowPI E ps safety cap ((k, .cdecl d₂) :: Γ)
          (b₁.inst1 (.fvar k)) (b₂.inst1 (.fvar k))) :
      FIsDefEq allowPI E ps safety cap Γ (.lam d₁ b₁) (.lam d₂ b₂)
  | forallCong {Γ d₁ d₂ b₁ b₂} (avoid : List Nat)
      (hcap : Γ.length < cap)
      (hd : FIsDefEq allowPI E ps safety cap Γ d₁ d₂)
      (hb : ∀ k, k ∉ avoid →
        FIsDefEq allowPI E ps safety cap ((k, .cdecl d₂) :: Γ)
          (b₁.inst1 (.fvar k)) (b₂.inst1 (.fvar k))) :
      FIsDefEq allowPI E ps safety cap Γ (.forallE d₁ b₁) (.forallE d₂ b₂)
  | letCong {Γ t₁ t₂ v₁ v₂ b₁ b₂} (avoid : List Nat)
      (hcap : Γ.length < cap)
      (ht : FIsDefEq allowPI E ps safety cap Γ t₁ t₂)
      (hv : FIsDefEq allowPI E ps safety cap Γ v₁ v₂)
      (hb : ∀ k, k ∉ avoid →
        FIsDefEq allowPI E ps safety cap ((k, .ldecl t₂ v₂) :: Γ)
          (b₁.inst1 (.fvar k)) (b₂.inst1 (.fvar k))) :
      FIsDefEq allowPI E ps safety cap Γ (.letE t₁ v₁ b₁) (.letE t₂ v₂ b₂)
  | projCong {Γ tn idx s₁ s₂}
      (hs : FIsDefEq allowPI E ps safety cap Γ s₁ s₂) :
      FIsDefEq allowPI E ps safety cap Γ (.proj tn idx s₁) (.proj tn idx s₂)
  | beta (Γ ty body arg) :
      FIsDefEq allowPI E ps safety cap Γ (.app (.lam ty body) arg) (body.inst1 arg)
  | zetaLet (Γ ty val body) :
      FIsDefEq allowPI E ps safety cap Γ (.letE ty val body) (body.inst1 val)
  | zetaFVar {Γ fid ty val} (h : Γ.lookup fid = some (.ldecl ty val)) :
      FIsDefEq allowPI E ps safety cap Γ (.fvar fid) val
  | delta {Γ nm ls ci val}
      (hfind : E.lookup nm = some ci)
      (hval : ci.deltaValue? = some val)
      (hlen : ls.length = ci.levelParams.length) :
      FIsDefEq allowPI E ps safety cap Γ (.const nm ls) (val.substLevels ci.levelParams ls)
  | iota {Γ recNm recLps ls recTy all nP nI nMot nMin rules k uFlag ctorNm ctorLs
          recArgs ctorArgs rule}
      (hrec : E.lookup recNm = some (.recInfo recNm recLps recTy all nP nI nMot nMin rules k uFlag))
      (hlen : ls.length = recLps.length)
      (hrule : rule ∈ rules ∧ rule.ctor = ctorNm)
      (hmajorIdx : nP + nMot + nMin + nI < recArgs.length)
      (hmajorEq : recArgs[nP + nMot + nMin + nI]? = some ((FExpr.const ctorNm ctorLs).mkAppList ctorArgs))
      (hfields : rule.nfields ≤ ctorArgs.length) :
      FIsDefEq allowPI E ps safety cap Γ
        ((FExpr.const recNm ls).mkAppList recArgs)
        ((((rule.rhs.substLevels recLps ls).mkAppList (recArgs.take (nP + nMot + nMin))).mkAppList
          (ctorArgs.drop (ctorArgs.length - rule.nfields))).mkAppList
          (recArgs.drop (nP + nMot + nMin + nI + 1)))
  | kRule {Γ recNm recLps recTy all nP nI nMot nMin rules uRec major majorTy indNm indLps indTy
           nP' nI' nNest' all' ctors' isRec' isRefl' uInd ls ctorNm} {indArgs : List FExpr}
      (hrec : E.lookup recNm = some (.recInfo recNm recLps recTy all nP nI nMot nMin rules true uRec))
      (hmatch : indNm = match recNm with | .str pre _ => pre | _ => all.headD .anonymous)
      (hind : E.lookup indNm = some (.inductInfo indNm indLps indTy nP' nI' nNest' all' ctors' isRec' isRefl' uInd))
      (hctorHead : ctors'.head? = some ctorNm)
      (hlen : nP ≤ indArgs.length)
      (hmajor : FHasType allowPI E ps safety cap Γ major majorTy)
      (hmajorTy : FIsDefEq allowPI E ps safety cap Γ majorTy ((FExpr.const indNm ls).mkAppList indArgs))
      (hctorTy : FHasType allowPI E ps safety cap Γ ((FExpr.const ctorNm ls).mkAppList (indArgs.take nP))
        ((FExpr.const indNm ls).mkAppList indArgs)) :
      FIsDefEq allowPI E ps safety cap Γ major ((FExpr.const ctorNm ls).mkAppList (indArgs.take nP))
  | quotLift {Γ ls mkLs α r β f h α' r' a} (hq : E.quotInit = true) :
      FIsDefEq allowPI E ps safety cap Γ
        ((FExpr.const KName.quotLiftName ls).mkAppList [α, r, β, f, h,
          (FExpr.const KName.quotMkName mkLs).mkAppList [α', r', a]])
        (.app f a)
  | quotInd {Γ ls mkLs α r β h α' r' a} (hq : E.quotInit = true) :
      FIsDefEq allowPI E ps safety cap Γ
        ((FExpr.const KName.quotIndName ls).mkAppList [α, r, β, h,
          (FExpr.const KName.quotMkName mkLs).mkAppList [α', r', a]])
        (.app h a)
  | projRed {Γ tn idx ctorNm ctorLs ctorLps ctorTy ctorArgs indNm cidx nParams nFields uFlag arg}
      (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy indNm cidx nParams nFields uFlag))
      (harg : ctorArgs[nParams + idx]? = some arg) :
      FIsDefEq allowPI E ps safety cap Γ
        (.proj tn idx ((FExpr.const ctorNm ctorLs).mkAppList ctorArgs)) arg
  | etaFun {Γ f dom cod}
      (hf : FHasType allowPI E ps safety cap Γ f (.forallE dom cod)) :
      FIsDefEq allowPI E ps safety cap Γ f (.lam dom (.app (f.lift 1 0) (.bvar 0)))
  | etaStruct {Γ s indNm ctorNm ls params fields indLps indTy nPInd allInd isRefl uFlag ctorLps ctorTy cidx cP uCtor}
      (hind : E.lookup indNm = some (.inductInfo indNm indLps indTy nPInd 0 0 allInd [ctorNm] false isRefl uFlag))
      (hall : allInd.length = 1)
      (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy indNm cidx cP fields.length uCtor))
      (hplen : params.length ≥ cP)
      (hs : FHasType allowPI E ps safety cap Γ s ((FExpr.const indNm ls).mkAppList params))
      (hfields : ∀ i (hi : i < fields.length),
          FIsDefEq allowPI E ps safety cap Γ (.proj indNm i s) fields[i]) :
      FIsDefEq allowPI E ps safety cap Γ s ((FExpr.const ctorNm ls).mkAppList (params.take cP ++ fields))
  | etaStructCtor {Γ t sTy indNm ctorNm ls params fields indLps indTy nPInd allInd isRefl uFlag ctorLps ctorTy cidx uCtor}
      (hind : E.lookup indNm = some (.inductInfo indNm indLps indTy nPInd 0 0 allInd [ctorNm] false isRefl uFlag))
      (hall : allInd.length = 1)
      (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy indNm cidx params.length fields.length uCtor))
      (ht : FHasType allowPI E ps safety cap Γ t sTy)
      (hs : FHasType allowPI E ps safety cap Γ ((FExpr.const ctorNm ls).mkAppList (params ++ fields)) sTy)
      (hfields : ∀ i (hi : i < fields.length),
          FIsDefEq allowPI E ps safety cap Γ (.proj indNm i t) fields[i]) :
      FIsDefEq allowPI E ps safety cap Γ t ((FExpr.const ctorNm ls).mkAppList (params ++ fields))
  | etaUnit {Γ t s indNm ctorNm ls params indLps indTy nPInd allInd isRefl uFlag ctorLps ctorTy cidx cP cFlag}
      (hind : E.lookup indNm = some (.inductInfo indNm indLps indTy nPInd 0 0 allInd [ctorNm] false isRefl uFlag))
      (hall : allInd.length = 1)
      (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy indNm cidx cP 0 cFlag))
      (ht : FHasType allowPI E ps safety cap Γ t ((FExpr.const indNm ls).mkAppList params))
      (hs : FHasType allowPI E ps safety cap Γ s ((FExpr.const indNm ls).mkAppList params)) :
      FIsDefEq allowPI E ps safety cap Γ t s
  | proofIrrel {Γ t s P} (hpi : allowPI = true)
      (ht : FHasType allowPI E ps safety cap Γ t P)
      (hs : FHasType allowPI E ps safety cap Γ s P)
      (hP : FHasType allowPI E ps safety cap Γ P (.sort .zero)) :
      FIsDefEq allowPI E ps safety cap Γ t s
  | natLitZero (Γ : FLCtx) :
      FIsDefEq allowPI E ps safety cap Γ (.natLit 0) (.const KName.natZeroName [])
  | natLitSucc (Γ : FLCtx) (n : Nat) :
      FIsDefEq allowPI E ps safety cap Γ (.natLit (n + 1)) (.app (.const KName.natSuccName []) (.natLit n))
  | natLitOp {Γ t s} (h : FNatLitStep t s) :
      FIsDefEq allowPI E ps safety cap Γ t s
  | strLitExp (Γ : FLCtx) (s : String) :
      FIsDefEq allowPI E ps safety cap Γ (.strLit s) (strLitToFExpr s)

inductive FCtorTelescopeStep (allowPI : Bool) (E : FEnv) (ps : List KName) (safety : Safety) (cap : Nat) :
    FLCtx → Bool → List (FExpr × Bool) → FExpr → FExpr → Prop where
  | nil (Γ : FLCtx) (maybeProp : Bool) (r : FExpr) :
      FCtorTelescopeStep allowPI E ps safety cap Γ maybeProp [] r r
  | cons {Γ : FLCtx} {maybeProp : Bool} {arg : FExpr} {checkPropDep : Bool}
      {rest : List (FExpr × Bool)} {r r' dom body}
      (hwhnf : FIsDefEq allowPI E ps safety cap Γ r (.forallE dom body))
      (hdepProp : maybeProp = true → checkPropDep = true →
        (∃ x, body.inst1 x ≠ body) → FHasType allowPI E ps safety cap Γ dom (.sort .zero))
      (hnext : FCtorTelescopeStep allowPI E ps safety cap Γ maybeProp rest (body.inst1 arg) r') :
      FCtorTelescopeStep allowPI E ps safety cap Γ maybeProp ((arg, checkPropDep) :: rest) r r'

inductive FProjFieldType (allowPI : Bool) (E : FEnv) (ps : List KName) (safety : Safety) (cap : Nat) :
    FLCtx → KName → Nat → FExpr → List KLevel → List FExpr → FExpr → Prop where
  | mk {Γ tn idx s indLvls indArgs indLps indTy nP nI nNest allInd isRec isRefl ctorNm ctorLps ctorTy
        cidx cP nF uInd uCtor structLvl rAfter dom body}
      (hind : E.lookup tn = some (.inductInfo tn indLps indTy nP nI nNest allInd [ctorNm] isRec isRefl uInd))
      (hctor : E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn cidx cP nF uCtor))
      (hargsLen : indArgs.length = nP + nI)
      (hlvlLen : indLvls.length = ctorLps.length)
      (hsort : FHasType allowPI E ps safety cap Γ ((FExpr.const tn indLvls).mkAppList indArgs) (.sort structLvl))
      (htel : FCtorTelescopeStep allowPI E ps safety cap Γ (!Level.isNeverZero structLvl)
        ((indArgs.take nP).map (·, false) ++ ((List.range idx).map fun i => (.proj tn i s, true)))
        (ctorTy.substLevels ctorLps indLvls) rAfter)
      (hfinal : FIsDefEq allowPI E ps safety cap Γ rAfter (.forallE dom body))
      (hpropSafe : Level.isNeverZero structLvl = false →
        FHasType allowPI E ps safety cap Γ dom (.sort .zero)) :
      FProjFieldType allowPI E ps safety cap Γ tn idx s indLvls indArgs dom

end

/-- Unbounded faithful typing (no `2^64` depth cap). -/
def FaithfulHasType (allowPI : Bool) (E : FEnv) (ps : List KName) (safety : Safety)
    (Γ : FLCtx) (e T : FExpr) : Prop :=
  ∃ cap, FHasType allowPI E ps safety cap Γ e T

/-- Unbounded faithful conversion (no `2^64` depth cap). -/
def FaithfulIsDefEq (allowPI : Bool) (E : FEnv) (ps : List KName) (safety : Safety)
    (Γ : FLCtx) (t s : FExpr) : Prop :=
  ∃ cap, FIsDefEq allowPI E ps safety cap Γ t s

/-! ## 5. Strict Inductive Block & Declaration Admission (`FValidDeclStep`) -/

/-- Exact verified inductive block witness forbidding arbitrary/unrelated entries in `added`. -/
structure VerifiedIndBlock (allowPI : Bool) (E : FEnv) (lparams : List KName) (isUnsafe : Bool)
    (cap : Nat) (inds ctors recs : List FConstInfo) : Prop where
  nonemptyInds  : inds ≠ []
  distinctLps   : lparams.Nodup
  allIndKind    : ∀ ci ∈ inds, ∃ n t np ni nn all cs ir ifl,
                    ci = .inductInfo n lparams t np ni nn all cs ir ifl isUnsafe ∧
                    all = inds.map FConstInfo.name ∧
                    (∃ u, FHasType allowPI E lparams (if isUnsafe then .unsafe_ else .safe) cap [] t (.sort u)) ∧
                    ci.fvarsClosed
  allCtorKind   : ∀ ci ∈ ctors, ∃ n t ind cidx np nf,
                    ci = .ctorInfo n lparams t ind cidx np nf isUnsafe ∧
                    ind ∈ inds.map FConstInfo.name ∧
                    ci.fvarsClosed
  allRecKind    : ∀ ci ∈ recs, ∃ n rlps t all np ni nmot nmin rs kf,
                    ci = .recInfo n rlps t all np ni nmot nmin rs kf isUnsafe ∧
                    all = inds.map FConstInfo.name ∧
                    rlps.Nodup ∧
                    ci.fvarsClosed
  allFresh      : ∀ ci ∈ inds ++ ctors ++ recs, E.lookup ci.name = none
  allDistinct   : ((inds ++ ctors ++ recs).map FConstInfo.name).Nodup
  kRuleShape    : ∀ n rlps t all np ni nmot nmin rs u,
                    .recInfo n rlps t all np ni nmot nmin rs true u ∈ recs →
                    ∃ indNm indTy cNm cTy rhs isRec isRefl,
                      inds = [.inductInfo indNm lparams indTy np ni 0 [indNm] [cNm] isRec isRefl u] ∧
                      ctors = [.ctorInfo cNm lparams cTy indNm 0 np 0 u] ∧
                      n = .str indNm "rec" ∧
                      rs = [⟨cNm, 0, rhs⟩]
  structShape   : ∀ indNm indTy np cNm isRefl u,
                    .inductInfo indNm lparams indTy np 0 0 [indNm] [cNm] false isRefl u ∈ inds →
                    ∃ cTy nf,
                      .ctorInfo cNm lparams cTy indNm 0 np nf u ∈ ctors ∧
                      ∀ n rlps t all np' ni' nmot nmin rs kf u',
                        .recInfo n rlps t all np' ni' nmot nmin rs kf u' ∈ recs →
                        ∃ rhs, rs = [⟨cNm, nf, rhs⟩]

/-- Strict canonical `Eq` + `Eq.refl` prerequisite for quotient admission. -/
def EqPrereqOk (E : FEnv) : Prop :=
  ∃ u u' ety rnm rty nn isRec isRefl isU nf isUc,
    E.lookup KName.eqName = some (.inductInfo KName.eqName [u] ety 2 1 nn [KName.eqName] [rnm] isRec isRefl isU) ∧
    E.lookup rnm = some (.ctorInfo rnm [u'] rty KName.eqName 0 2 nf isUc) ∧
    FAlphaEq ety (expectedEqTy u) ∧
    FAlphaEq rty (expectedEqReflTy u')

/-- Strict declaration step closing the unchecked-entry inductive hole and pinning quotient schemas. -/
inductive FValidDeclStep (allowPI : Bool) (policy : KAxiomPolicy) (cap : Nat) :
    FEnv → FEnv → Prop where
  | addAxiom {E : FEnv} (nm : KName) (lparams : List KName) (ty : FExpr)
      (isUnsafe : Bool) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hdist : lparams.Nodup)
      (hclosed : ty.fvars = [])
      (hunsafe : isUnsafe = true → policy.allowUnsafe = true)
      (hallow : match policy.allowedAxioms with | some wl => nm ∈ wl | none => True)
      (hty : FHasType allowPI E lparams (if isUnsafe then .unsafe_ else .safe) cap [] ty (.sort u)) :
      FValidDeclStep allowPI policy cap E (E.extend (.axiomInfo nm lparams ty isUnsafe))
  | addDef {E : FEnv} (nm : KName) (lparams : List KName) (ty val valTy : FExpr)
      (safety : Safety) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hdist : lparams.Nodup)
      (hclosedT : ty.fvars = []) (hclosedV : val.fvars = [])
      (hunsafe : safety = .unsafe_ → policy.allowUnsafe = true)
      (hpart : safety = .partial_ → policy.allowPartial = true)
      (hty : FHasType allowPI E lparams safety cap [] ty (.sort u))
      (hval : FHasType allowPI E lparams safety cap [] val valTy)
      (hconv : FIsDefEq allowPI E lparams safety cap [] valTy ty) :
      FValidDeclStep allowPI policy cap E (E.extend (.defnInfo nm lparams ty val safety))
  | addThm {E : FEnv} (nm : KName) (lparams : List KName) (ty val valTy : FExpr) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hdist : lparams.Nodup)
      (hclosedT : ty.fvars = []) (hclosedV : val.fvars = [])
      (hty : FHasType allowPI E lparams .safe cap [] ty (.sort u))
      (hprop : Level.SemEq u .zero)
      (hval : FHasType allowPI E lparams .safe cap [] val valTy)
      (hconv : FIsDefEq allowPI E lparams .safe cap [] valTy ty) :
      FValidDeclStep allowPI policy cap E (E.extend (.thmInfo nm lparams ty val))
  | addOpaque {E : FEnv} (nm : KName) (lparams : List KName) (ty val valTy : FExpr)
      (isUnsafe : Bool) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hdist : lparams.Nodup)
      (hclosedT : ty.fvars = []) (hclosedV : val.fvars = [])
      (hunsafe : isUnsafe = true → policy.allowUnsafe = true)
      (hty : FHasType allowPI E lparams (if isUnsafe then .unsafe_ else .safe) cap [] ty (.sort u))
      (hval : FHasType allowPI E lparams (if isUnsafe then .unsafe_ else .safe) cap [] val valTy)
      (hconv : FIsDefEq allowPI E lparams (if isUnsafe then .unsafe_ else .safe) cap [] valTy ty) :
      FValidDeclStep allowPI policy cap E (E.extend (.opaqueInfo nm lparams ty val isUnsafe))
  | addQuot {E : FEnv} (nm : KName) (lparams : List KName) (ty : FExpr) (kind : QuotKind)
      (hfresh : E.lookup nm = none)
      (hdist : lparams.Nodup)
      (hclosed : ty.fvars = [])
      (hpre : EqPrereqOk E)
      (hsig : QuotSchemaMatch nm lparams ty kind) :
      FValidDeclStep allowPI policy cap E
        { (E.extend (.quotInfo nm lparams ty kind)) with
          quotInit := if kind == .ind then true else E.quotInit }
  | addInductive {E : FEnv} (lparams : List KName) (isUnsafe : Bool)
      (inds ctors recs : List FConstInfo)
      (hunsafe : isUnsafe = true → policy.allowUnsafe = true)
      (hblk : VerifiedIndBlock allowPI E lparams isUnsafe cap inds ctors recs) :
      FValidDeclStep allowPI policy cap E ((inds ++ ctors ++ recs).foldl FEnv.extend E)

inductive FValidEnvExt (allowPI : Bool) (policy : KAxiomPolicy) (cap : Nat) :
    FEnv → FEnv → Prop where
  | refl (E : FEnv) : FValidEnvExt allowPI policy cap E E
  | step {E₁ E₂ E₃ : FEnv} :
      FValidEnvExt allowPI policy cap E₁ E₂ →
      FValidDeclStep allowPI policy cap E₂ E₃ →
      FValidEnvExt allowPI policy cap E₁ E₃

/-! ## 6. Monotonicity & Free-Variable Renaming Helpers -/

theorem FValidDeclStep.fvarsClosed {allowPI policy cap E E'}
    (hE : E.fvarsClosed) (hst : FValidDeclStep allowPI policy cap E E') : E'.fvarsClosed := by
  have extClosed : ∀ (B : FEnv) (ci : FConstInfo), B.fvarsClosed → ci.fvarsClosed →
      (B.extend ci).fvarsClosed := by
    intro B ci hB hci nm x hx
    simp only [FEnv.extend] at hx
    split at hx
    · cases Option.some.inj hx; exact hci
    · exact hB nm x hx
  cases hst with
  | addAxiom _ _ _ _ _ _ _ hc _ _ _ => exact extClosed _ _ hE hc
  | addDef _ _ _ _ _ _ _ _ _ hct hcv _ _ _ _ _ => exact extClosed _ _ hE ⟨hct, hcv⟩
  | addThm _ _ _ _ _ _ _ _ hct hcv _ _ _ _ => exact extClosed _ _ hE ⟨hct, hcv⟩
  | addOpaque _ _ _ _ _ _ _ _ _ hct hcv _ _ _ _ => exact extClosed _ _ hE ⟨hct, hcv⟩
  | addQuot nm lps ty kind _ _ hc _ _ =>
      exact extClosed _ (.quotInfo nm lps ty kind) hE hc
  | addInductive _ _ inds ctors recs _ hblk =>
      have hall : ∀ ci ∈ inds ++ ctors ++ recs, ci.fvarsClosed := by
        intro ci hci
        simp only [List.mem_append] at hci
        rcases hci with (h | h) | h
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hblk.allIndKind ci h; exact hc
        · obtain ⟨_, _, _, _, _, _, _, _, hc⟩ := hblk.allCtorKind ci h; exact hc
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := hblk.allRecKind ci h; exact hc
      have hfold : ∀ (xs : List FConstInfo) (B : FEnv),
          B.fvarsClosed → (∀ ci ∈ xs, ci.fvarsClosed) → (xs.foldl FEnv.extend B).fvarsClosed := by
        intro xs; induction xs with
        | nil => intro B hB _; exact hB
        | cons c cs ih =>
            intro B hB hcs
            exact ih (B.extend c) (extClosed B c hB (hcs c List.mem_cons_self))
              (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      exact hfold (inds ++ ctors ++ recs) E hE hall

theorem FValidEnvExt.fvarsClosed {allowPI policy cap E E'}
    (hE : E.fvarsClosed) (h : FValidEnvExt allowPI policy cap E E') : E'.fvarsClosed := by
  induction h with
  | refl => exact hE
  | step _ hst ih => exact hst.fvarsClosed ih

/- Cap-monotonicity and `allowPI`-monotonicity on `FHasType` / `FIsDefEq`. -/
mutual

private theorem mono_cap_hasType {a₁ a₂ : Bool} (ha : a₁ = true → a₂ = true)
    {E : FEnv} {ps : List KName} {safety : Safety} {c₁ c₂ : Nat} (hc : c₁ ≤ c₂)
    {Γ e T} (h : FHasType a₁ E ps safety c₁ Γ e T) :
    FHasType a₂ E ps safety c₂ Γ e T :=
  match h with
  | .sort Γ u hs => .sort Γ u hs
  | .fvar Γ fid d h => .fvar Γ fid d h
  | .const Γ nm ls ci hf hl hs hp hsc => .const Γ nm ls ci hf hl hs hp hsc
  | .app hf harg hconv =>
      .app (mono_cap_hasType ha hc hf) (mono_cap_hasType ha hc harg) (mono_cap_defEq ha hc hconv)
  | .lam av hcp hcl hdom hbody =>
      .lam av (Nat.lt_of_lt_of_le hcp hc) hcl (mono_cap_hasType ha hc hdom)
        (fun k hk => mono_cap_hasType ha hc (hbody k hk))
  | .forallE av hcp hdom hbody =>
      .forallE av (Nat.lt_of_lt_of_le hcp hc) (mono_cap_hasType ha hc hdom)
        (fun k hk => mono_cap_hasType ha hc (hbody k hk))
  | .letE av hcp hcl hty hval hconv hbody =>
      .letE av (Nat.lt_of_lt_of_le hcp hc) hcl (mono_cap_hasType ha hc hty)
        (mono_cap_hasType ha hc hval) (mono_cap_defEq ha hc hconv)
        (fun k hk => mono_cap_hasType ha hc (hbody k hk))
  | .natLit Γ n hn => .natLit Γ n hn
  | .strLit Γ s h1 h2 h3 => .strLit Γ s h1 h2 h3
  | .proj hs hst hv =>
      .proj (mono_cap_hasType ha hc hs) (mono_cap_defEq ha hc hst) (mono_cap_proj ha hc hv)
  | .conv he hconv =>
      .conv (mono_cap_hasType ha hc he) (mono_cap_defEq ha hc hconv)

private theorem mono_cap_defEq {a₁ a₂ : Bool} (ha : a₁ = true → a₂ = true)
    {E : FEnv} {ps : List KName} {safety : Safety} {c₁ c₂ : Nat} (hc : c₁ ≤ c₂)
    {Γ t s} (h : FIsDefEq a₁ E ps safety c₁ Γ t s) :
    FIsDefEq a₂ E ps safety c₂ Γ t s :=
  match h with
  | .alpha h => .alpha h
  | .symm h => .symm (mono_cap_defEq ha hc h)
  | .trans h1 h2 => .trans (mono_cap_defEq ha hc h1) (mono_cap_defEq ha hc h2)
  | .appCong h1 h2 => .appCong (mono_cap_defEq ha hc h1) (mono_cap_defEq ha hc h2)
  | .lamCong av hcp hd hb =>
      .lamCong av (Nat.lt_of_lt_of_le hcp hc) (mono_cap_defEq ha hc hd)
        (fun k hk => mono_cap_defEq ha hc (hb k hk))
  | .forallCong av hcp hd hb =>
      .forallCong av (Nat.lt_of_lt_of_le hcp hc) (mono_cap_defEq ha hc hd)
        (fun k hk => mono_cap_defEq ha hc (hb k hk))
  | .letCong av hcp ht hv hb =>
      .letCong av (Nat.lt_of_lt_of_le hcp hc) (mono_cap_defEq ha hc ht) (mono_cap_defEq ha hc hv)
        (fun k hk => mono_cap_defEq ha hc (hb k hk))
  | .projCong h => .projCong (mono_cap_defEq ha hc h)
  | .beta Γ ty b arg => .beta Γ ty b arg
  | .zetaLet Γ ty v b => .zetaLet Γ ty v b
  | .zetaFVar h => .zetaFVar h
  | .delta hf hv hl => .delta hf hv hl
  | .iota hr hl hru hm hme hfl => .iota hr hl hru hm hme hfl
  | .kRule hr hm hi hch hl hm' hmt hct =>
      .kRule hr hm hi hch hl (mono_cap_hasType ha hc hm') (mono_cap_defEq ha hc hmt)
        (mono_cap_hasType ha hc hct)
  | .quotLift hq => .quotLift hq
  | .quotInd hq => .quotInd hq
  | .projRed hct harg => .projRed hct harg
  | .etaFun hf => .etaFun (mono_cap_hasType ha hc hf)
  | .etaStruct hi hall hct hpl hs hf =>
      .etaStruct hi hall hct hpl (mono_cap_hasType ha hc hs)
        (fun i hi' => mono_cap_defEq ha hc (hf i hi'))
  | .etaStructCtor hi hall hct ht hs hf =>
      .etaStructCtor hi hall hct (mono_cap_hasType ha hc ht) (mono_cap_hasType ha hc hs)
        (fun i hi' => mono_cap_defEq ha hc (hf i hi'))
  | .etaUnit hi hall hct ht hs =>
      .etaUnit hi hall hct (mono_cap_hasType ha hc ht) (mono_cap_hasType ha hc hs)
  | .proofIrrel hpi ht hs hp =>
      .proofIrrel (ha hpi) (mono_cap_hasType ha hc ht) (mono_cap_hasType ha hc hs)
        (mono_cap_hasType ha hc hp)
  | .natLitZero Γ => .natLitZero Γ
  | .natLitSucc Γ n => .natLitSucc Γ n
  | .natLitOp h => .natLitOp h
  | .strLitExp Γ s => .strLitExp Γ s

private theorem mono_cap_tel {a₁ a₂ : Bool} (ha : a₁ = true → a₂ = true)
    {E : FEnv} {ps : List KName} {safety : Safety} {c₁ c₂ : Nat} (hc : c₁ ≤ c₂)
    {Γ mb xs r r'} (h : FCtorTelescopeStep a₁ E ps safety c₁ Γ mb xs r r') :
    FCtorTelescopeStep a₂ E ps safety c₂ Γ mb xs r r' :=
  match h with
  | .nil Γ mb r => .nil Γ mb r
  | .cons hw hd hn =>
      .cons (mono_cap_defEq ha hc hw)
        (fun h1 h2 h3 => mono_cap_hasType ha hc (hd h1 h2 h3))
        (mono_cap_tel ha hc hn)

private theorem mono_cap_proj {a₁ a₂ : Bool} (ha : a₁ = true → a₂ = true)
    {E : FEnv} {ps : List KName} {safety : Safety} {c₁ c₂ : Nat} (hc : c₁ ≤ c₂)
    {Γ tn idx s ls args dom} (h : FProjFieldType a₁ E ps safety c₁ Γ tn idx s ls args dom) :
    FProjFieldType a₂ E ps safety c₂ Γ tn idx s ls args dom :=
  match h with
  | .mk hi hct hal hll hs ht hf hp =>
      .mk hi hct hal hll (mono_cap_hasType ha hc hs) (mono_cap_tel ha hc ht)
        (mono_cap_defEq ha hc hf) (fun h1 => mono_cap_hasType ha hc (hp h1))

end

theorem FHasType.mono_cap {a₁ a₂ : Bool} (ha : a₁ = true → a₂ = true)
    {E ps safety c₁ c₂ Γ e T} (hc : c₁ ≤ c₂)
    (h : FHasType a₁ E ps safety c₁ Γ e T) : FHasType a₂ E ps safety c₂ Γ e T :=
  mono_cap_hasType ha hc h

theorem FIsDefEq.mono_cap {a₁ a₂ : Bool} (ha : a₁ = true → a₂ = true)
    {E ps safety c₁ c₂ Γ t s} (hc : c₁ ≤ c₂)
    (h : FIsDefEq a₁ E ps safety c₁ Γ t s) : FIsDefEq a₂ E ps safety c₂ Γ t s :=
  mono_cap_defEq ha hc h

/-! ## 7. Direct Constructor-by-Constructor Projection to `TCalcSpec.LeanKernel.Spec` -/

private def freshNat (xs : List Nat) : Nat :=
  xs.foldl max 0 + 1

private theorem freshNat_not_mem (xs : List Nat) : freshNat xs ∉ xs := by
  have hle : ∀ (ys : List Nat) (acc x : Nat), x ∈ ys → x ≤ ys.foldl max acc := by
    intro ys; induction ys with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
        intro acc x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · have hmono : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl max a := by
            intro zs; induction zs with
            | nil => intro a; exact Nat.le_refl a
            | cons z zs ihz =>
                intro a; exact Nat.le_trans (Nat.le_max_left a z) (ihz (max a z))
          exact Nat.le_trans (Nat.le_max_right acc x) (hmono ys (max acc x))
        · exact ih (max acc y) x htl
  intro hm
  have := hle xs 0 (freshNat xs) hm
  unfold freshNat at this; omega

/-- Agreement between a finite `FLCtx`, a total renaming `ρ : Nat → UInt64`, and a `RawLCtx`
    whose occupied indices are `< Γ.length`, mapping all out-of-context variables to the sentinel
    `UInt64.ofNat (UInt64.size - 1)` so `UInt64.ofNat Γ.length` is fresh for EVERY `j : Nat`
    whenever `Γ.length + 1 < UInt64.size`. -/
private structure RenCtx (Γ : FLCtx) (ρ : Nat → UInt64) (R : RawLCtx) : Prop where
  lookup_eq : ∀ k d, Γ.lookup k = some d → R (ρ k) = some (d.toRaw ρ)
  none_above : ∀ m : Nat, Γ.length ≤ m → m < UInt64.size → R (UInt64.ofNat m) = none
  lt_len : ∀ k ∈ Γ.dom, (ρ k).toNat < Γ.length
  out_sentinel : ∀ k, k ∉ Γ.dom → ρ k = UInt64.ofNat (UInt64.size - 1)

private theorem toNat_ofNat_lt {n : Nat} (h : n < UInt64.size) : (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem renCtx_ne_fresh {Γ : FLCtx} {ρ : Nat → UInt64} {R : RawLCtx}
    (hrc : RenCtx Γ ρ R) (hsz : Γ.length + 1 < UInt64.size) (j : Nat) :
    ρ j ≠ UInt64.ofNat Γ.length := by
  intro heq
  have hnat := congrArg UInt64.toNat heq
  rw [toNat_ofNat_lt (by omega)] at hnat
  by_cases hm : j ∈ Γ.dom
  · exact Nat.ne_of_lt (hrc.lt_len j hm) hnat
  · rw [hrc.out_sentinel j hm, toNat_ofNat_lt (by decide)] at hnat
    omega

private theorem rawExpr_abstract1_inst1 (fid : UInt64) (ρ : Nat → UInt64) :
    ∀ (t : FExpr) (o : Nat), t.closedAt (o + 1) = true → (∀ j ∈ t.fvars, ρ j ≠ fid) →
      ((t.toRaw ρ).inst1 (.fvar fid) o).abstract1 fid o = t.toRaw ρ
  | .bvar i, o, hcl, _ => by
      simp only [FExpr.closedAt, decide_eq_true_eq] at hcl
      simp only [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, List.length_singleton]
      by_cases hlt : i < o
      · simp [hlt, RawExpr.abstract1]
      · have heq : i = o := by omega
        rcases heq with rfl
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_lt_one,
          List.getElem?_cons_zero]
        by_cases hpos : i > 0
        · simp [hpos, RawExpr.lift, RawExpr.abstract1]
        · simp [hpos, RawExpr.abstract1]
  | .fvar j, o, _, hf => by
      have hne := hf j List.mem_cons_self
      simp [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, RawExpr.abstract1, beq_false_of_ne hne]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .natLit _, _, _, _ | .strLit _, _, _, _ => rfl
  | .app f a, o, hcl, hf => by
      simp only [FExpr.closedAt, Bool.and_eq_true] at hcl
      simp only [FExpr.fvars, List.mem_append] at hf
      simp only [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, RawExpr.abstract1]
      exact congrArg₂ RawExpr.app
        (rawExpr_abstract1_inst1 fid ρ f o hcl.1 fun j hj => hf j (Or.inl hj))
        (rawExpr_abstract1_inst1 fid ρ a o hcl.2 fun j hj => hf j (Or.inr hj))
  | .lam d b, o, hcl, hf => by
      simp only [FExpr.closedAt, Bool.and_eq_true] at hcl
      simp only [FExpr.fvars, List.mem_append] at hf
      simp only [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, RawExpr.abstract1]
      exact congrArg₂ (fun x y => RawExpr.lam .anonymous x y .default)
        (rawExpr_abstract1_inst1 fid ρ d o hcl.1 fun j hj => hf j (Or.inl hj))
        (rawExpr_abstract1_inst1 fid ρ b (o + 1) hcl.2 fun j hj => hf j (Or.inr hj))
  | .forallE d b, o, hcl, hf => by
      simp only [FExpr.closedAt, Bool.and_eq_true] at hcl
      simp only [FExpr.fvars, List.mem_append] at hf
      simp only [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, RawExpr.abstract1]
      exact congrArg₂ (fun x y => RawExpr.forallE .anonymous x y .default)
        (rawExpr_abstract1_inst1 fid ρ d o hcl.1 fun j hj => hf j (Or.inl hj))
        (rawExpr_abstract1_inst1 fid ρ b (o + 1) hcl.2 fun j hj => hf j (Or.inr hj))
  | .letE t v b, o, hcl, hf => by
      simp only [FExpr.closedAt, Bool.and_eq_true] at hcl
      simp only [FExpr.fvars, List.mem_append] at hf
      simp only [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, RawExpr.abstract1]
      exact congrArg₃ (fun x y z => RawExpr.letE .anonymous x y z false)
        (rawExpr_abstract1_inst1 fid ρ t o hcl.1.1 fun j hj => hf j (Or.inl (Or.inl hj)))
        (rawExpr_abstract1_inst1 fid ρ v o hcl.1.2 fun j hj => hf j (Or.inl (Or.inr hj)))
        (rawExpr_abstract1_inst1 fid ρ b (o + 1) hcl.2 fun j hj => hf j (Or.inr hj))
  | .proj tn i s, o, hcl, hf => by
      simp only [FExpr.closedAt] at hcl
      simp only [FExpr.toRaw, RawExpr.inst1, RawExpr.instRev, RawExpr.abstract1]
      exact congrArg (RawExpr.proj tn i) (rawExpr_abstract1_inst1 fid ρ s o hcl hf)

private theorem renCtx_extend {Γ : FLCtx} {ρ : Nat → UInt64} {R : RawLCtx}
    (hrc : RenCtx Γ ρ R) {k : Nat} (hkDom : k ∉ Γ.dom)
    (hsz : Γ.length + 1 < UInt64.size) (d : FLocalDecl) (hd : ∀ j ∈ d.fvars, j ≠ k)
    (hΓf : ∀ p ∈ Γ, ∀ j ∈ p.2.fvars, j ≠ k) :
    let fid := UInt64.ofNat Γ.length
    let ρ' := fun x => if x == k then fid else ρ x
    R fid = none ∧
    RenCtx ((k, d) :: Γ) ρ' (R.extend fid (d.toRaw ρ)) := by
  intro fid ρ'
  have hfidNat : fid.toNat = Γ.length := toNat_ofNat_lt (by omega)
  refine ⟨hrc.none_above Γ.length (Nat.le_refl _) (by omega), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x dx hx
    simp only [FLCtx.lookup, List.find?_cons] at hx
    by_cases hxk : x = k
    · rcases hxk with rfl
      simp only [beq_self_eq_true, Option.map_some, Option.some.injEq] at hx
      rcases hx with rfl
      have hdEq : d.toRaw ρ' = d.toRaw ρ := by
        cases d with
        | cdecl t =>
            exact congrArg RawLocalDecl.cdecl (FExpr.toRaw_eq_of_fvars fun j hj => by
              simp [ρ', hd j hj])
        | ldecl t v =>
            simp only [FLocalDecl.fvars, List.mem_append] at hd
            exact congrArg₂ RawLocalDecl.ldecl
              (FExpr.toRaw_eq_of_fvars fun j hj => by simp [ρ', hd j (Or.inl hj)])
              (FExpr.toRaw_eq_of_fvars fun j hj => by simp [ρ', hd j (Or.inr hj)])
      rw [hdEq]
      simp [RawLCtx.extend, ρ']
    · have hne : (k == x) = false := beq_false_of_ne (Ne.symm hxk)
      simp only [hne] at hx
      have hneFid : ρ x ≠ fid := renCtx_ne_fresh hrc hsz x
      have hdxEq : dx.toRaw ρ' = dx.toRaw ρ := by
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hpm := List.mem_of_find?_eq_some hp
        cases hpd : p.2 with
        | cdecl t =>
            exact congrArg RawLocalDecl.cdecl (FExpr.toRaw_eq_of_fvars fun j hj => by
              simp [ρ', hΓf p hpm j (by rw [hpd]; exact hj)])
        | ldecl t v =>
            exact congrArg₂ RawLocalDecl.ldecl
              (FExpr.toRaw_eq_of_fvars fun j hj => by
                simp [ρ', hΓf p hpm j (by rw [hpd]; exact List.mem_append_left _ hj)])
              (FExpr.toRaw_eq_of_fvars fun j hj => by
                simp [ρ', hΓf p hpm j (by rw [hpd]; exact List.mem_append_right _ hj)])
      rw [hdxEq]
      simp only [RawLCtx.extend, ρ', beq_false_of_ne hxk, Bool.false_eq_true, ↓reduceIte,
        beq_false_of_ne hneFid]
      exact hrc.lookup_eq x dx hx
  · intro m hm hms
    have hne : UInt64.ofNat m ≠ fid := by
      intro heq; have := congrArg UInt64.toNat heq
      rw [toNat_ofNat_lt hms, hfidNat] at this
      simp only [List.length_cons] at hm; omega
    simp only [RawLCtx.extend, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hrc.none_above m (by simp only [List.length_cons] at hm; omega) hms
  · intro x hx
    simp only [FLCtx.dom, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | htl
    · simp [ρ', hfidNat]
    · by_cases hxk : x = k
      · rcases hxk with rfl; exact (hkDom htl).elim
      · simp only [ρ', beq_false_of_ne hxk, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_lt (hrc.lt_len x htl)
  · intro x hx
    simp only [FLCtx.dom, List.map_cons, List.mem_cons, not_or] at hx
    simp only [ρ', beq_false_of_ne hx.1, Bool.false_eq_true, ↓reduceIte]
    exact hrc.out_sentinel x hx.2

private def allCtxFVars (Γ : FLCtx) : List Nat :=
  Γ.dom ++ (Γ.map fun p => p.2.fvars).flatten

private theorem not_mem_dom_of_not_allCtx {Γ : FLCtx} {k : Nat} (h : k ∉ allCtxFVars Γ) :
    k ∉ Γ.dom := fun hm => h (List.mem_append_left _ hm)

private theorem not_mem_entry_of_not_allCtx {Γ : FLCtx} {k : Nat} (h : k ∉ allCtxFVars Γ)
    (p : Nat × FLocalDecl) (hp : p ∈ Γ) (j : Nat) (hj : j ∈ p.2.fvars) : j ≠ k := by
  intro heq; subst heq
  exact h (List.mem_append_right _ (List.mem_flatten.mpr ⟨p.2.fvars, List.mem_map_of_mem hp, hj⟩))

private theorem renCtx_empty :
    RenCtx [] (fun _ => UInt64.ofNat (UInt64.size - 1)) RawLCtx.empty where
  lookup_eq _ _ h := by simp [FLCtx.lookup] at h
  none_above _ _ _ := rfl
  lt_len _ h := nomatch h
  out_sentinel _ _ := rfl

private theorem toRaw_closed_eq (ρ : Nat → UInt64) {e : FExpr} (hc : e.fvars = []) :
    e.toRaw ρ = e.toRawClosed :=
  FExpr.toRaw_eq_of_fvars fun k hk => by rw [hc] at hk; cases hk

private theorem fvars_type_of_constClosed {ci : FConstInfo} (hc : ci.fvarsClosed) :
    ci.type.fvars = [] := by
  cases ci <;> first | exact hc | exact hc.1

private theorem fvars_delta_of_constClosed {ci : FConstInfo} {v : FExpr}
    (hc : ci.fvarsClosed) (hv : ci.deltaValue? = some v) : v.fvars = [] := by
  cases ci <;> simp [FConstInfo.deltaValue?] at hv
  all_goals subst hv; exact hc.2

/-- Helper instantiating a `toRaw` term under a single-variable update `ρ' = upd k fid`. -/
private theorem toRaw_inst1_fresh {ρ : Nat → UInt64} {k : Nat} {fid : UInt64}
    {e : FExpr} (hk : k ∉ e.fvars) :
    (e.inst1 (.fvar k)).toRaw (fun x => if x == k then fid else ρ x) =
      (e.toRaw ρ).inst1 (.fvar fid) := by
  rw [FExpr.toRaw_inst1]
  simp only [FExpr.toRaw, beq_self_eq_true, ↓reduceIte]
  have he : e.toRaw (fun x => if x == k then fid else ρ x) = e.toRaw ρ :=
    FExpr.toRaw_eq_of_fvars fun j hj => by
      have hne : j ≠ k := fun h => hk (h ▸ hj)
      simp [beq_false_of_ne hne]
  rw [he]

/- Direct, constructor-by-constructor forgetful projection into `TCalcSpec.LeanKernel.Spec`
   (never uses `ConversionControls.all_conversion`!) for any derivation with simultaneous
   live binder depth `cap < UInt64.size`. -/
mutual

private theorem toSpec_hasType {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps : List KName} {safety : Safety} {cap : Nat} (hcapU : cap < UInt64.size)
    {Γ e T} (h : FHasType allowPI E ps safety cap Γ e T) {ρ R} :
    RenCtx Γ ρ R → HasType E.toRaw ps safety R (e.toRaw ρ) (T.toRaw ρ) :=
  match h with
  | .sort _ u hs => fun _ => .sort R u hs
  | .fvar _ fid d h => fun hrc => by
      have hl := hrc.lookup_eq fid d h
      have ht : (d.toRaw ρ).type = d.type.toRaw ρ := by cases d <;> rfl
      rw [← ht]; exact .fvar R (ρ fid) (d.toRaw ρ) hl
  | .const _ nm ls ci hf hl hs hp hsc => fun _ => by
      have hfind' : E.toRaw.lookup nm = some ci.toRaw := by simp [FEnv.toRaw, hf]
      have hc := fvars_type_of_constClosed (hEc nm ci hf)
      rw [FExpr.toRaw_substLevels, toRaw_closed_eq ρ hc, ← ci.toRaw_type, ← ci.toRaw_levelParams]
      exact .const R nm ls ci.toRaw hfind' (by rw [ci.toRaw_levelParams]; exact hl)
        (by rw [ci.toRaw_isUnsafe]; exact hs) (by rw [ci.toRaw_isPartial]; exact hp) hsc
  | .app hf harg hconv => fun hrc => by
      rw [FExpr.toRaw_inst1]
      exact .app (toSpec_hasType hEc hcapU hf hrc) (toSpec_hasType hEc hcapU harg hrc)
        (toSpec_defEq hEc hcapU hconv hrc)
  | .lam (dom := dom) (body := body) (bodyTy := bodyTy) av hcp hcl hdom hbody => fun hrc => by
      let k := freshNat (av ++ allCtxFVars Γ ++ dom.fvars ++ body.fvars ++ bodyTy.fvars)
      have hk := freshNat_not_mem (av ++ allCtxFVars Γ ++ dom.fvars ++ body.fvars ++ bodyTy.fvars)
      simp only [List.mem_append, not_or] at hk
      have hsz : Γ.length + 1 < UInt64.size := by omega
      obtain ⟨hfr, hrc'⟩ := renCtx_extend hrc (not_mem_dom_of_not_allCtx hk.1.1.1.2) hsz
        (.cdecl dom) (fun j hj heq => hk.1.1.2 (heq ▸ hj))
        (not_mem_entry_of_not_allCtx hk.1.1.1.2)
      have hbd := toSpec_hasType hEc hcapU (hbody k hk.1.1.1.1) hrc'
      rw [toRaw_inst1_fresh hk.1.2, toRaw_inst1_fresh hk.2] at hbd
      have habs : ((bodyTy.toRaw ρ).inst1 (.fvar (UInt64.ofNat Γ.length))).abstract1
          (UInt64.ofNat Γ.length) 0 = bodyTy.toRaw ρ :=
        rawExpr_abstract1_inst1 _ ρ bodyTy 0 hcl (fun j _ => renCtx_ne_fresh hrc hsz j)
      have hlam := HasType.lam (nm := .anonymous) (bi := .default)
        (toSpec_hasType hEc hcapU hdom hrc) hfr hbd
      rw [habs] at hlam; exact hlam
  | .forallE (dom := dom) (body := body) av hcp hdom hbody => fun hrc => by
      let k := freshNat (av ++ allCtxFVars Γ ++ dom.fvars ++ body.fvars)
      have hk := freshNat_not_mem (av ++ allCtxFVars Γ ++ dom.fvars ++ body.fvars)
      simp only [List.mem_append, not_or] at hk
      have hsz : Γ.length + 1 < UInt64.size := by omega
      obtain ⟨hfr, hrc'⟩ := renCtx_extend hrc (not_mem_dom_of_not_allCtx hk.1.1.2) hsz
        (.cdecl dom) (fun j hj heq => hk.1.2 (heq ▸ hj))
        (not_mem_entry_of_not_allCtx hk.1.1.2)
      have hbd := toSpec_hasType hEc hcapU (hbody k hk.1.1.1) hrc'
      rw [toRaw_inst1_fresh hk.2] at hbd
      exact .forallE (toSpec_hasType hEc hcapU hdom hrc) hfr hbd
  | .letE (ty := ty) (val := val) (body := body) (bodyTy := bodyTy) av hcp hcl hty hval hconv hbody =>
      fun hrc => by
      let k := freshNat (av ++ allCtxFVars Γ ++ ty.fvars ++ val.fvars ++ body.fvars ++ bodyTy.fvars)
      have hk := freshNat_not_mem (av ++ allCtxFVars Γ ++ ty.fvars ++ val.fvars ++ body.fvars ++ bodyTy.fvars)
      simp only [List.mem_append, not_or] at hk
      have hsz : Γ.length + 1 < UInt64.size := by omega
      obtain ⟨hfr, hrc'⟩ := renCtx_extend hrc (not_mem_dom_of_not_allCtx hk.1.1.1.1.2) hsz
        (.ldecl ty val) (fun j hj heq => by
          simp only [FLocalDecl.fvars, List.mem_append] at hj
          rcases hj with h | h
          · exact hk.1.1.1.2 (heq ▸ h)
          · exact hk.1.1.2 (heq ▸ h))
        (not_mem_entry_of_not_allCtx hk.1.1.1.1.2)
      have hbd := toSpec_hasType hEc hcapU (hbody k hk.1.1.1.1.1) hrc'
      rw [toRaw_inst1_fresh hk.1.2, toRaw_inst1_fresh hk.2] at hbd
      have habs : ((bodyTy.toRaw ρ).inst1 (.fvar (UInt64.ofNat Γ.length))).abstract1
          (UInt64.ofNat Γ.length) 0 = bodyTy.toRaw ρ :=
        rawExpr_abstract1_inst1 _ ρ bodyTy 0 hcl (fun j _ => renCtx_ne_fresh hrc hsz j)
      have hlet := HasType.letE (nm := .anonymous) (nd := false)
        (toSpec_hasType hEc hcapU hty hrc)
        (toSpec_hasType hEc hcapU hval hrc) (toSpec_defEq hEc hcapU hconv hrc) hfr hbd
      rw [habs] at hlet; exact hlet
  | .natLit _ n hn => fun _ => .natLit R n (by simp [FEnv.toRaw, hn])
  | .strLit _ s h1 h2 h3 => fun _ => .strLit R s (by simp [FEnv.toRaw, h1])
      (by simp [FEnv.toRaw, h2]) (by simp [FEnv.toRaw, h3])
  | .proj hs hst hv => fun hrc => by
      have hst' := toSpec_defEq hEc hcapU hst hrc
      rw [FExpr.toRaw_mkAppList] at hst'
      exact .proj (toSpec_hasType hEc hcapU hs hrc) hst' (toSpec_proj hEc hcapU hv hrc)
  | .conv he hc => fun hrc =>
      .conv (toSpec_hasType hEc hcapU he hrc) (toSpec_defEq hEc hcapU hc hrc)

private theorem toSpec_defEq {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps : List KName} {safety : Safety} {cap : Nat} (hcapU : cap < UInt64.size)
    {Γ t s} (h : FIsDefEq allowPI E ps safety cap Γ t s) {ρ R} :
    RenCtx Γ ρ R → IsDefEq E.toRaw ps safety R (t.toRaw ρ) (s.toRaw ρ) :=
  match h with
  | .alpha h => fun _ => .alpha (h.toRaw ρ)
  | .symm h => fun hrc => .symm (toSpec_defEq hEc hcapU h hrc)
  | .trans h1 h2 => fun hrc =>
      .trans (toSpec_defEq hEc hcapU h1 hrc) (toSpec_defEq hEc hcapU h2 hrc)
  | .appCong h1 h2 => fun hrc =>
      .appCong (toSpec_defEq hEc hcapU h1 hrc) (toSpec_defEq hEc hcapU h2 hrc)
  | .lamCong (d₂ := d₂) (b₁ := b₁) (b₂ := b₂) av hcp hd hb => fun hrc => by
      let k := freshNat (av ++ allCtxFVars Γ ++ d₂.fvars ++ b₁.fvars ++ b₂.fvars)
      have hk := freshNat_not_mem (av ++ allCtxFVars Γ ++ d₂.fvars ++ b₁.fvars ++ b₂.fvars)
      simp only [List.mem_append, not_or] at hk
      have hsz : Γ.length + 1 < UInt64.size := by omega
      obtain ⟨hfr, hrc'⟩ := renCtx_extend hrc (not_mem_dom_of_not_allCtx hk.1.1.1.2) hsz
        (.cdecl d₂) (fun j hj heq => hk.1.1.2 (heq ▸ hj))
        (not_mem_entry_of_not_allCtx hk.1.1.1.2)
      have hbd := toSpec_defEq hEc hcapU (hb k hk.1.1.1.1) hrc'
      rw [toRaw_inst1_fresh hk.1.2, toRaw_inst1_fresh hk.2] at hbd
      exact .lamCong (toSpec_defEq hEc hcapU hd hrc) hfr hbd
  | .forallCong (d₂ := d₂) (b₁ := b₁) (b₂ := b₂) av hcp hd hb => fun hrc => by
      let k := freshNat (av ++ allCtxFVars Γ ++ d₂.fvars ++ b₁.fvars ++ b₂.fvars)
      have hk := freshNat_not_mem (av ++ allCtxFVars Γ ++ d₂.fvars ++ b₁.fvars ++ b₂.fvars)
      simp only [List.mem_append, not_or] at hk
      have hsz : Γ.length + 1 < UInt64.size := by omega
      obtain ⟨hfr, hrc'⟩ := renCtx_extend hrc (not_mem_dom_of_not_allCtx hk.1.1.1.2) hsz
        (.cdecl d₂) (fun j hj heq => hk.1.1.2 (heq ▸ hj))
        (not_mem_entry_of_not_allCtx hk.1.1.1.2)
      have hbd := toSpec_defEq hEc hcapU (hb k hk.1.1.1.1) hrc'
      rw [toRaw_inst1_fresh hk.1.2, toRaw_inst1_fresh hk.2] at hbd
      exact .forallCong (toSpec_defEq hEc hcapU hd hrc) hfr hbd
  | .letCong (t₂ := t₂) (v₂ := v₂) (b₁ := b₁) (b₂ := b₂) av hcp ht hv hb => fun hrc => by
      let k := freshNat (av ++ allCtxFVars Γ ++ t₂.fvars ++ v₂.fvars ++ b₁.fvars ++ b₂.fvars)
      have hk := freshNat_not_mem (av ++ allCtxFVars Γ ++ t₂.fvars ++ v₂.fvars ++ b₁.fvars ++ b₂.fvars)
      simp only [List.mem_append, not_or] at hk
      have hsz : Γ.length + 1 < UInt64.size := by omega
      obtain ⟨hfr, hrc'⟩ := renCtx_extend hrc (not_mem_dom_of_not_allCtx hk.1.1.1.1.2) hsz
        (.ldecl t₂ v₂) (fun j hj heq => by
          simp only [FLocalDecl.fvars, List.mem_append] at hj
          rcases hj with h | h
          · exact hk.1.1.1.2 (heq ▸ h)
          · exact hk.1.1.2 (heq ▸ h))
        (not_mem_entry_of_not_allCtx hk.1.1.1.1.2)
      have hbd := toSpec_defEq hEc hcapU (hb k hk.1.1.1.1.1) hrc'
      rw [toRaw_inst1_fresh hk.1.2, toRaw_inst1_fresh hk.2] at hbd
      exact .letCong (toSpec_defEq hEc hcapU ht hrc) (toSpec_defEq hEc hcapU hv hrc) hfr hbd
  | .projCong hs => fun hrc => .projCong (toSpec_defEq hEc hcapU hs hrc)
  | .beta _ ty b arg => fun _ => by
      rw [FExpr.toRaw_inst1]; exact .beta R .anonymous (ty.toRaw ρ) (b.toRaw ρ) .default (arg.toRaw ρ)
  | .zetaLet _ ty v b => fun _ => by
      rw [FExpr.toRaw_inst1]; exact .zetaLet R .anonymous (ty.toRaw ρ) (v.toRaw ρ) (b.toRaw ρ) false
  | .zetaFVar h => fun hrc => .zetaFVar (hrc.lookup_eq _ _ h)
  | .delta hf hv hl => fun _ => by
      have hcv := fvars_delta_of_constClosed (hEc _ _ hf) hv
      rw [FExpr.toRaw_substLevels, toRaw_closed_eq ρ hcv, ← FConstInfo.toRaw_levelParams]
      exact .delta (by simp [FEnv.toRaw, hf]) (by simp [FConstInfo.toRaw_deltaValue?, hv])
        (by rw [FConstInfo.toRaw_levelParams]; exact hl)
  | .iota (recNm := recNm) (recLps := recLps) (ls := ls) (recTy := recTy) (all := all)
      (nP := nP) (nI := nI) (nMot := nMot) (nMin := nMin) (rules := rules) (k := k)
      (uFlag := uFlag) (ctorNm := ctorNm) (ctorLs := ctorLs)
      (recArgs := recArgs) (ctorArgs := ctorArgs) (rule := rule)
      hr hl hru hm hme hfl => fun _ => by
      have hrcClosed := (hEc recNm _ hr).2 rule hru.1
      have hr' : E.toRaw.lookup recNm =
          some (.recInfo recNm recLps recTy.toRawClosed all nP nI nMot nMin
            (rules.map FRecRule.toRaw) k uFlag) := by
        simp [FEnv.toRaw, hr, FConstInfo.toRaw]
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw_substLevels, toRaw_closed_eq ρ hrcClosed,
        List.map_take, List.map_drop]
      have hlenC : (ctorArgs.map (FExpr.toRaw ρ)).length = ctorArgs.length := List.length_map ..
      have hio := IsDefEq.iota (E := E.toRaw) (ps := ps) (safety := safety) (Γ := R)
        (recNm := recNm) (ls := ls) (recArgs := recArgs.map (FExpr.toRaw ρ))
        (ctorNm := ctorNm) (ctorLs := ctorLs) (ctorArgs := ctorArgs.map (FExpr.toRaw ρ))
        (rule := rule.toRaw)
        hr' hl ⟨List.mem_map_of_mem hru.1, hru.2⟩
        (by simpa using hm)
        (by simp [hme, FExpr.toRaw_mkAppList, FExpr.toRaw])
        (by simpa [FRecRule.toRaw] using hfl)
      simpa [FRecRule.toRaw, hlenC, FExpr.toRaw] using hio
  | .kRule (recNm := recNm) (recLps := recLps) (recTy := recTy) (all := all)
      (nP := nP) (nI := nI) (nMot := nMot) (nMin := nMin) (rules := rules) (uRec := uRec)
      (indNm := indNm) (indLps := indLps) (indTy := indTy) (nP' := nP') (nI' := nI')
      (nNest' := nNest') (all' := all') (ctors' := ctors') (isRec' := isRec') (isRefl' := isRefl')
      (uInd := uInd) (ls := ls) (ctorNm := ctorNm) (indArgs := indArgs)
      hr hm hi hch hl hmaj hmajTy hctorTy => fun hrc => by
      have hr' : E.toRaw.lookup recNm =
          some (.recInfo recNm recLps recTy.toRawClosed all nP nI nMot nMin
            (rules.map FRecRule.toRaw) true uRec) := by
        simp [FEnv.toRaw, hr, FConstInfo.toRaw]
      have hi' : E.toRaw.lookup indNm =
          some (.inductInfo indNm indLps indTy.toRawClosed nP' nI' nNest' all' ctors'
            isRec' isRefl' uInd) := by
        simp [FEnv.toRaw, hi, FConstInfo.toRaw]
      have hmt' := toSpec_defEq hEc hcapU hmajTy hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw] at hmt'
      have hct' := toSpec_hasType hEc hcapU hctorTy hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw, List.map_take] at hct'
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw, List.map_take]
      exact .kRule hr' (by cases recNm <;> exact hm) hi' hch (by simpa using hl)
        (toSpec_hasType hEc hcapU hmaj hrc) hmt' hct'
  | .quotLift hq => fun _ => by
      simpa [FExpr.toRaw_mkAppList, FExpr.toRaw] using
        (IsDefEq.quotLift (E := E.toRaw) (ps := ps) (safety := safety) (Γ := R) hq)
  | .quotInd hq => fun _ => by
      simpa [FExpr.toRaw_mkAppList, FExpr.toRaw] using
        (IsDefEq.quotInd (E := E.toRaw) (ps := ps) (safety := safety) (Γ := R) hq)
  | .projRed (ctorNm := ctorNm) (ctorLps := ctorLps) (ctorTy := ctorTy)
      (indNm := indNm) (cidx := cidx) (nParams := nParams) (nFields := nFields) (uFlag := uFlag)
      hct harg => fun _ => by
      have hct' : E.toRaw.lookup ctorNm =
          some (.ctorInfo ctorNm ctorLps ctorTy.toRawClosed indNm cidx nParams nFields uFlag) := by
        simp [FEnv.toRaw, hct, FConstInfo.toRaw]
      rw [FExpr.toRaw, FExpr.toRaw_mkAppList, FExpr.toRaw]
      exact .projRed hct' (by simp [harg])
  | .etaFun hf => fun hrc => by
      have := IsDefEq.etaFun (toSpec_hasType hEc hcapU hf hrc)
      simpa [FExpr.toRaw, FExpr.toRaw_lift] using this
  | .etaStruct (indNm := indNm) (ctorNm := ctorNm) (params := params) (fields := fields)
      (indLps := indLps) (indTy := indTy) (nPInd := nPInd) (allInd := allInd) (isRefl := isRefl)
      (uFlag := uFlag) (ctorLps := ctorLps) (ctorTy := ctorTy) (cidx := cidx) (cP := cP)
      (uCtor := uCtor) hi hall hct hpl hs hf => fun hrc => by
      have hi' : E.toRaw.lookup indNm =
          some (.inductInfo indNm indLps indTy.toRawClosed nPInd 0 0 allInd [ctorNm] false isRefl uFlag) := by
        simp [FEnv.toRaw, hi, FConstInfo.toRaw]
      have hct' : E.toRaw.lookup ctorNm =
          some (.ctorInfo ctorNm ctorLps ctorTy.toRawClosed indNm cidx cP
            (fields.map (FExpr.toRaw ρ)).length uCtor) := by
        simp [FEnv.toRaw, hct, FConstInfo.toRaw]
      have hs' := toSpec_hasType hEc hcapU hs hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw] at hs'
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw, List.map_append, List.map_take]
      exact .etaStruct hi' hall hct' (by simpa using hpl) hs' (fun i hi' => by
        have hlt : i < fields.length := by simpa [List.length_map] using hi'
        simpa [FExpr.toRaw] using toSpec_defEq hEc hcapU (hf i hlt) hrc)
  | .etaStructCtor (indNm := indNm) (ctorNm := ctorNm) (params := params) (fields := fields)
      (indLps := indLps) (indTy := indTy) (nPInd := nPInd) (allInd := allInd) (isRefl := isRefl)
      (uFlag := uFlag) (ctorLps := ctorLps) (ctorTy := ctorTy) (cidx := cidx) (uCtor := uCtor)
      hi hall hct ht hs hf => fun hrc => by
      have hi' : E.toRaw.lookup indNm =
          some (.inductInfo indNm indLps indTy.toRawClosed nPInd 0 0 allInd [ctorNm] false isRefl uFlag) := by
        simp [FEnv.toRaw, hi, FConstInfo.toRaw]
      have hct' : E.toRaw.lookup ctorNm =
          some (.ctorInfo ctorNm ctorLps ctorTy.toRawClosed indNm cidx
            (params.map (FExpr.toRaw ρ)).length (fields.map (FExpr.toRaw ρ)).length uCtor) := by
        simp [FEnv.toRaw, hct, FConstInfo.toRaw]
      have hs' := toSpec_hasType hEc hcapU hs hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw, List.map_append] at hs'
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw, List.map_append]
      exact .etaStructCtor hi' hall hct' (toSpec_hasType hEc hcapU ht hrc) hs' (fun i hi' => by
        have hlt : i < fields.length := by simpa [List.length_map] using hi'
        simpa [FExpr.toRaw] using toSpec_defEq hEc hcapU (hf i hlt) hrc)
  | .etaUnit (indNm := indNm) (ctorNm := ctorNm) (indLps := indLps) (indTy := indTy)
      (nPInd := nPInd) (allInd := allInd) (isRefl := isRefl) (uFlag := uFlag)
      (ctorLps := ctorLps) (ctorTy := ctorTy) (cidx := cidx) (cP := cP) (cFlag := cFlag)
      hi hall hct ht hs => fun hrc => by
      have hi' : E.toRaw.lookup indNm =
          some (.inductInfo indNm indLps indTy.toRawClosed nPInd 0 0 allInd [ctorNm] false isRefl uFlag) := by
        simp [FEnv.toRaw, hi, FConstInfo.toRaw]
      have hct' : E.toRaw.lookup ctorNm =
          some (.ctorInfo ctorNm ctorLps ctorTy.toRawClosed indNm cidx cP 0 cFlag) := by
        simp [FEnv.toRaw, hct, FConstInfo.toRaw]
      have ht' := toSpec_hasType hEc hcapU ht hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw] at ht'
      have hs' := toSpec_hasType hEc hcapU hs hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw] at hs'
      exact .etaUnit hi' hall hct' ht' hs'
  | .proofIrrel _ ht hs hp => fun hrc =>
      .proofIrrel (toSpec_hasType hEc hcapU ht hrc) (toSpec_hasType hEc hcapU hs hrc)
        (toSpec_hasType hEc hcapU hp hrc)
  | .natLitZero _ => fun _ => .natLitZero R
  | .natLitSucc _ n => fun _ => .natLitSucc R n
  | .natLitOp h => fun _ => .natLitOp (h.toRaw ρ)
  | .strLitExp _ s => fun _ => by rw [strLitToFExpr_toRaw]; exact .strLitExp R s

private theorem toSpec_tel {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps : List KName} {safety : Safety} {cap : Nat} (hcapU : cap < UInt64.size)
    {Γ mb xs r r'} (h : FCtorTelescopeStep allowPI E ps safety cap Γ mb xs r r') {ρ R} :
    RenCtx Γ ρ R →
      CtorTelescopeStep E.toRaw ps safety R mb (xs.map fun p => (p.1.toRaw ρ, p.2))
        (r.toRaw ρ) (r'.toRaw ρ) :=
  match h with
  | .nil _ mb r => fun _ => .nil R mb (r.toRaw ρ)
  | .cons (body := body) hw hd hn => fun hrc => by
      simp only [List.map_cons]
      refine .cons (toSpec_defEq hEc hcapU hw hrc)
        (fun hmb hcpd ⟨rx, hrx⟩ => toSpec_hasType hEc hcapU (hd hmb hcpd ?_) hrc) ?_
      · exact Classical.byContradiction fun hall =>
          hrx (FExpr.toRaw_inst1_eq_of_closed (fun x =>
            Classical.byContradiction fun hne => hall ⟨x, hne⟩) rx)
      · have hn' := toSpec_tel hEc hcapU hn hrc; rwa [FExpr.toRaw_inst1] at hn'

private theorem toSpec_proj {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps : List KName} {safety : Safety} {cap : Nat} (hcapU : cap < UInt64.size)
    {Γ tn idx s ls args dom} (h : FProjFieldType allowPI E ps safety cap Γ tn idx s ls args dom) {ρ R} :
    RenCtx Γ ρ R →
      ProjFieldType E.toRaw ps safety R tn idx (s.toRaw ρ) ls (args.map (FExpr.toRaw ρ))
        (dom.toRaw ρ) :=
  match h with
  | .mk (indLps := indLps) (indTy := indTy) (nP := nP) (nI := nI) (nNest := nNest)
      (allInd := allInd) (isRec := isRec) (isRefl := isRefl) (ctorNm := ctorNm)
      (ctorLps := ctorLps) (ctorTy := ctorTy) (cidx := cidx) (cP := cP) (nF := nF)
      (uInd := uInd) (uCtor := uCtor)
      hi hct hal hll hs ht hf hp => fun hrc => by
      have hcc : ctorTy.fvars = [] := hEc ctorNm _ hct
      have hi' : E.toRaw.lookup tn =
          some (.inductInfo tn indLps indTy.toRawClosed nP nI nNest allInd [ctorNm] isRec isRefl uInd) := by
        simp [FEnv.toRaw, hi, FConstInfo.toRaw]
      have hct' : E.toRaw.lookup ctorNm =
          some (.ctorInfo ctorNm ctorLps ctorTy.toRawClosed tn cidx cP nF uCtor) := by
        simp [FEnv.toRaw, hct, FConstInfo.toRaw]
      have hs' := toSpec_hasType hEc hcapU hs hrc
      simp only [FExpr.toRaw_mkAppList, FExpr.toRaw] at hs'
      have ht' := toSpec_tel hEc hcapU ht hrc
      rw [FExpr.toRaw_substLevels, toRaw_closed_eq ρ hcc] at ht'
      simp only [List.map_append, List.map_map, Function.comp_def, FExpr.toRaw] at ht'
      have hmapTake :
          (args.take nP).map (fun x => (x.toRaw ρ, false)) =
          ((args.map (FExpr.toRaw ρ)).take nP).map (·, false) := by
        rw [← List.map_take, List.map_map]; rfl
      rw [hmapTake] at ht'
      exact .mk hi' hct' (by simpa using hal) hll hs' ht'
        (toSpec_defEq hEc hcapU hf hrc) (fun h => toSpec_hasType hEc hcapU (hp h) hrc)

end

/-- Direct, constructor-by-constructor forgetful projection into `TCalcSpec.LeanKernel.Spec`
    (never uses `ConversionControls.all_conversion`!) for any derivation with simultaneous
    live binder depth `cap < UInt64.size`. -/
private theorem toSpec_mut {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps : List KName} {safety : Safety} {cap : Nat} (hcapU : cap < UInt64.size) :
    (∀ {Γ e T}, FHasType allowPI E ps safety cap Γ e T →
      ∀ {ρ R}, RenCtx Γ ρ R →
        HasType E.toRaw ps safety R (e.toRaw ρ) (T.toRaw ρ)) ∧
    (∀ {Γ t s}, FIsDefEq allowPI E ps safety cap Γ t s →
      ∀ {ρ R}, RenCtx Γ ρ R →
        IsDefEq E.toRaw ps safety R (t.toRaw ρ) (s.toRaw ρ)) ∧
    (∀ {Γ mb xs r r'}, FCtorTelescopeStep allowPI E ps safety cap Γ mb xs r r' →
      ∀ {ρ R}, RenCtx Γ ρ R →
        CtorTelescopeStep E.toRaw ps safety R mb (xs.map fun p => (p.1.toRaw ρ, p.2))
          (r.toRaw ρ) (r'.toRaw ρ)) ∧
    (∀ {Γ tn idx s ls args dom}, FProjFieldType allowPI E ps safety cap Γ tn idx s ls args dom →
      ∀ {ρ R}, RenCtx Γ ρ R →
        ProjFieldType E.toRaw ps safety R tn idx (s.toRaw ρ) ls (args.map (FExpr.toRaw ρ))
          (dom.toRaw ρ)) :=
  ⟨toSpec_hasType hEc hcapU, toSpec_defEq hEc hcapU, toSpec_tel hEc hcapU, toSpec_proj hEc hcapU⟩

theorem FHasType.toSpec {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps safety cap e T} (hcapU : cap < UInt64.size)
    (he : e.fvars = []) (hT : T.fvars = [])
    (h : FHasType allowPI E ps safety cap [] e T) :
    HasType E.toRaw ps safety RawLCtx.empty e.toRawClosed T.toRawClosed := by
  have := (toSpec_mut hEc hcapU).1 h renCtx_empty
  rwa [toRaw_closed_eq _ he, toRaw_closed_eq _ hT] at this

theorem FIsDefEq.toSpec {allowPI : Bool} {E : FEnv} (hEc : E.fvarsClosed)
    {ps safety cap t s} (hcapU : cap < UInt64.size)
    (ht : t.fvars = []) (hs : s.fvars = [])
    (h : FIsDefEq allowPI E ps safety cap [] t s) :
    IsDefEq E.toRaw ps safety RawLCtx.empty t.toRawClosed s.toRawClosed := by
  have := (toSpec_mut hEc hcapU).2.1 h renCtx_empty
  rwa [toRaw_closed_eq _ ht, toRaw_closed_eq _ hs] at this

/-- Provisional: the target Spec's conversion is under repair (one typed judgment); until then this theorem says nothing about definitional equality. -/
theorem FValidDeclStep.toSpec {allowPI : Bool} {policy : KAxiomPolicy} {cap : Nat}
    (hcapU : cap < UInt64.size) {E E' : FEnv} (hEc : E.fvarsClosed)
    (h : FValidDeclStep allowPI policy cap E E') :
    ValidDeclStep policy E.toRaw E'.toRaw := by
  cases h with
  | addAxiom nm lps ty isU u hfr hd hct hu ha hty =>
      rw [FEnv.toRaw_extend]
      exact .addAxiom nm lps ty.toRawClosed isU u (by simp [FEnv.toRaw, hfr]) hd hu ha
        (hty.toSpec hEc hcapU hct rfl)
  | addDef nm lps ty val valTy saf u hfr hd hct hcv hu hp hty hval hconv =>
      rw [FEnv.toRaw_extend]
      have hval' := (toSpec_mut hEc hcapU).1 hval renCtx_empty
      have hconv' := (toSpec_mut hEc hcapU).2.1 hconv renCtx_empty
      rw [toRaw_closed_eq _ hcv] at hval'
      rw [toRaw_closed_eq _ hct] at hconv'
      exact .addDef nm lps ty.toRawClosed val.toRawClosed _ saf u
        (by simp [FEnv.toRaw, hfr]) hd hu hp (hty.toSpec hEc hcapU hct rfl) hval' hconv'
  | addThm nm lps ty val valTy u hfr hd hct hcv hty hprop hval hconv =>
      rw [FEnv.toRaw_extend]
      have hval' := (toSpec_mut hEc hcapU).1 hval renCtx_empty
      have hconv' := (toSpec_mut hEc hcapU).2.1 hconv renCtx_empty
      rw [toRaw_closed_eq _ hcv] at hval'
      rw [toRaw_closed_eq _ hct] at hconv'
      exact .addThm nm lps ty.toRawClosed val.toRawClosed _ u
        (by simp [FEnv.toRaw, hfr]) hd (hty.toSpec hEc hcapU hct rfl) hprop hval' hconv'
  | addOpaque nm lps ty val valTy isU u hfr hd hct hcv hu hty hval hconv =>
      rw [FEnv.toRaw_extend]
      have hval' := (toSpec_mut hEc hcapU).1 hval renCtx_empty
      have hconv' := (toSpec_mut hEc hcapU).2.1 hconv renCtx_empty
      rw [toRaw_closed_eq _ hcv] at hval'
      rw [toRaw_closed_eq _ hct] at hconv'
      exact .addOpaque nm lps ty.toRawClosed val.toRawClosed _ isU u
        (by simp [FEnv.toRaw, hfr]) hd hu (hty.toSpec hEc hcapU hct rfl) hval' hconv'
  | addQuot nm lps ty kind hfr _ _ hpre _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq, _, _, _⟩ := hpre
      have hrawEq : ∃ eqInfo, E.toRaw.lookup KName.eqName = some eqInfo :=
        ⟨_, by dsimp only [FEnv.toRaw]; rw [heq]; rfl⟩
      have hrawExt : ({ (E.extend (.quotInfo nm lps ty kind)) with
          quotInit := if kind == .ind then true else E.quotInit } : FEnv).toRaw =
          { (E.toRaw.extend (.quotInfo nm lps ty.toRawClosed kind)) with
            quotInit := if kind == .ind then true else E.toRaw.quotInit } := by
        simp only [FEnv.toRaw, FEnv.extend, RawEnv.extend, FConstInfo.name, RawConstInfo.name]
        congr 1; funext n
        by_cases hcmp : (n == nm) = true
        · simp [hcmp, FConstInfo.toRaw]
        · simp [hcmp]
      rw [hrawExt]
      exact .addQuot nm lps ty.toRawClosed ty.toRawClosed kind
        (by simp [FEnv.toRaw, hfr]) hrawEq (RawAlphaEq.refl _)
  | addInductive lps isU inds ctors recs hu hblk =>
      rw [FEnv.toRaw_foldl_extend]
      refine .addInductive lps isU (inds.map fun ci => ci.type.toRawClosed)
        ((inds ++ ctors ++ recs).map FConstInfo.toRaw)
        ⟨by intro h; exact hblk.nonemptyInds (List.map_eq_nil_iff.mp h),
         by intro h
            have he := List.map_eq_nil_iff.mp h
            exact hblk.nonemptyInds (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1⟩
        hblk.distinctLps hu ?_ ?_ ?_ rfl ?_
      · intro rty hrty
        obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hrty
        obtain ⟨n, t, np, ni, nn, all, cs, ir, ifl, rfl, _, ⟨u, htu⟩, hcl⟩ := hblk.allIndKind ci hci
        exact ⟨u, htu.toSpec hEc hcapU hcl rfl⟩
      · intro rci hrci
        obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hrci
        rw [FConstInfo.toRaw_name]; simp [FEnv.toRaw, hblk.allFresh ci hci]
      · rw [List.map_map]
        have heq : (RawConstInfo.name ∘ FConstInfo.toRaw) = FConstInfo.name :=
          funext FConstInfo.toRaw_name
        rw [heq]; exact hblk.allDistinct
      · have hq : ∀ (xs : List RawConstInfo) (B : RawEnv),
            (xs.foldl RawEnv.extend B).quotInit = B.quotInit := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons _ _ ih => intro B; exact ih _
        exact hq _ _

/-- Provisional: the target Spec's conversion is under repair (one typed judgment); until then this theorem says nothing about definitional equality. -/
theorem FValidEnvExt.toSpec {allowPI : Bool} {policy : KAxiomPolicy} {cap : Nat}
    (hcapU : cap < UInt64.size) {E E' : FEnv} (hEc : E.fvarsClosed)
    (h : FValidEnvExt allowPI policy cap E E') :
    ValidEnvExt policy E.toRaw E'.toRaw := by
  induction h with
  | refl => exact .refl _
  | step hpre hst ih => exact .step ih (hst.toSpec hcapU (hpre.fvarsClosed hEc))

/-! ## 8. Separation & Non-Collapse Controls -/

private theorem loose_bvar_not_typed_aux {allowPI E ps safety cap Γ e T}
    (h : FHasType allowPI E ps safety cap Γ e T) :
    ∀ i, e = .bvar i → False :=
  match h with
  | .conv he _ => fun i hi => loose_bvar_not_typed_aux he i hi
  | .sort .. | .fvar .. | .const .. | .app .. | .lam .. | .forallE ..
  | .letE .. | .natLit .. | .strLit .. | .proj .. => fun _ hi => nomatch hi

/-- Strict `FHasType` never types a loose de Bruijn index. -/
theorem loose_bvar_not_typed {allowPI E ps safety cap Γ i T} :
    ¬ FHasType allowPI E ps safety cap Γ (.bvar i) T :=
  fun h => loose_bvar_not_typed_aux h i rfl

/-- Strict `FValidDeclStep` rejects installing an unchecked axiom through `addInductive`
    (contrasting `TCalcSpec.LeanRules.TheoremTrace.Controls.separates_legacy_target`). -/
theorem legacy_axiom_inductive_blocked (allowPI : Bool) (cap : Nat) (nm : KName) :
    ¬ FValidDeclStep allowPI { allowedAxioms := some [] } cap
        FEnv.empty (FEnv.empty.extend (.axiomInfo nm [] (.bvar 0) false)) := by
  intro h
  generalize hE' : FEnv.empty.extend (.axiomInfo nm [] (.bvar 0) false) = E' at h
  cases h with
  | addAxiom _ _ _ _ _ _ _ _ _ hallow _ => cases hallow
  | addDef nm' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hlu := congrArg (fun E => E.lookup nm) hE'
      simp only [FEnv.extend, FEnv.empty, FConstInfo.name, beq_self_eq_true, ↓reduceIte] at hlu
      cases hcmp : (nm == nm') <;> simp [hcmp] at hlu
  | addThm nm' _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hlu := congrArg (fun E => E.lookup nm) hE'
      simp only [FEnv.extend, FEnv.empty, FConstInfo.name, beq_self_eq_true, ↓reduceIte] at hlu
      cases hcmp : (nm == nm') <;> simp [hcmp] at hlu
  | addOpaque nm' _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hlu := congrArg (fun E => E.lookup nm) hE'
      simp only [FEnv.extend, FEnv.empty, FConstInfo.name, beq_self_eq_true, ↓reduceIte] at hlu
      cases hcmp : (nm == nm') <;> simp [hcmp] at hlu
  | addQuot _ _ _ _ _ _ _ hpre _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := hpre
      cases heq
  | addInductive _ _ inds ctors recs _ hblk =>
      have hlu := congrArg (fun E => E.lookup nm) hE'.symm
      simp only [FEnv.extend, FConstInfo.name, beq_self_eq_true, ↓reduceIte] at hlu
      have hmem : ∀ (xs : List FConstInfo) (B : FEnv),
          (xs.foldl FEnv.extend B).lookup nm = some (.axiomInfo nm [] (.bvar 0) false) →
          B.lookup nm = some (.axiomInfo nm [] (.bvar 0) false) ∨
          .axiomInfo nm [] (.bvar 0) false ∈ xs := by
        intro xs; induction xs with
        | nil => intro B hb; exact Or.inl hb
        | cons x xs ih =>
            intro B hb
            rcases ih (B.extend x) hb with h | h
            · simp only [FEnv.extend] at h
              cases hcmp : (nm == x.name)
              · simp [hcmp] at h; exact Or.inl h
              · simp [hcmp] at h; subst h; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ h)
      rcases hmem (inds ++ ctors ++ recs) FEnv.empty hlu with h | h
      · cases h
      · simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · obtain ⟨_, _, _, _, _, _, _, _, _, he, _⟩ := hblk.allIndKind _ h; cases he
        · obtain ⟨_, _, _, _, _, _, he, _⟩ := hblk.allCtorKind _ h; cases he
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := hblk.allRecKind _ h; cases he

/-- Strict `FValidDeclStep.addQuot` refuses quotient installation when `Eq` is absent. -/
theorem quot_without_eq_blocked (allowPI : Bool) (policy : KAxiomPolicy) (cap : Nat)
    (lps : List KName) (ty : FExpr) (kind : QuotKind) :
    ¬ ∃ E', FValidDeclStep allowPI policy cap FEnv.empty E' ∧
        E'.lookup KName.quotName = some (.quotInfo KName.quotName lps ty kind) := by
  rintro ⟨E', hst, hlu⟩
  cases hst with
  | addAxiom nm' _ _ _ _ _ _ _ _ _ _ | addDef nm' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | addThm nm' _ _ _ _ _ _ _ _ _ _ _ _ _ | addOpaque nm' _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simp only [FEnv.extend, FEnv.empty, FConstInfo.name] at hlu
      cases hcmp : (KName.quotName == nm') <;> simp [hcmp] at hlu
  | addQuot _ _ _ _ _ _ _ hpre _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq, _⟩ := hpre
      cases heq
  | addInductive _ _ inds ctors recs _ hblk =>
      have hmem : ∀ (xs : List FConstInfo) (B : FEnv),
          (xs.foldl FEnv.extend B).lookup KName.quotName =
            some (.quotInfo KName.quotName lps ty kind) →
          B.lookup KName.quotName = some (.quotInfo KName.quotName lps ty kind) ∨
          .quotInfo KName.quotName lps ty kind ∈ xs := by
        intro xs; induction xs with
        | nil => intro B hb; exact Or.inl hb
        | cons x xs ih =>
            intro B hb
            rcases ih (B.extend x) hb with h | h
            · simp only [FEnv.extend] at h
              cases hcmp : (KName.quotName == x.name)
              · simp [hcmp] at h; exact Or.inl h
              · simp [hcmp] at h; subst h; exact Or.inr List.mem_cons_self
            · exact Or.inr (List.mem_cons_of_mem _ h)
      rcases hmem (inds ++ ctors ++ recs) FEnv.empty hlu with h | h
      · cases h
      · simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · obtain ⟨_, _, _, _, _, _, _, _, _, he, _⟩ := hblk.allIndKind _ h; cases he
        · obtain ⟨_, _, _, _, _, _, he, _⟩ := hblk.allCtorKind _ h; cases he
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := hblk.allRecKind _ h; cases he

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelSpec
