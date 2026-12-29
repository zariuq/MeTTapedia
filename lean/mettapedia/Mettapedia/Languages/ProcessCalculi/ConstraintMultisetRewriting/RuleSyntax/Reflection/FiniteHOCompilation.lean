module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.GSLTCompilation
public import Mettapedia.OSLF.Syntax.OrthogonalHOConfluence

/-!
# Finite Instantiable Higher-Order Compilation and Exact Boundary Map

This module develops a self-contained, constructive formalization of finite instantiable
higher-order compilation over arbitrary many-sorted binding signatures, together with an
exact boundary map separating what compiles finitely and cleanly from what requires
delayed guards, scoped absence, or full conversion checking.

## Structure

1. **Section 1 (`MillerSpines`)**: Arbitrary many-sorted injective Miller spines and
   projections (`RenInj`, covering both permutations and variable-omitting projections),
   occurrence restriction (`UsesOnlyVars`), computable body extraction (`extractMillerBody?`),
   unitary projection matching (`millerProj_match_iff`), arbitrary-depth left-linear Miller
   pattern matching (`linearMiller_match_unique`, `matchMillerPattern_iff`), and the hard
   non-Miller boundary (`nonMiller_four_incomparable_unifiers`, `nonMiller_exact_four_solutions`,
   `nonMiller_no_mgu`).
2. **Section 2 (`ChurchFrameFiniteHO`)**:
   - **Part 2A (`HOTermAlgebra`)**: Pure higher-order `λ` + `@apply` term algebra with
     Church-frame environment combinators (`frameClosed`, `framePair`, `frameParent`,
     `frameVar`), β-reduction laws (`frameParent_pair`, `frameVar_pair`, `frameParent_closed`,
     `frameVar_closed`), and arbitrary-depth telescope packaging (`framePack`,
     `frameProj_pack_exact`, `frameProj_pack_oob`).
   - **Part 2B (`FiniteHOCompilation`)**: Strictly finite higher-order compilation
     `compileFiniteHO` whose explicit rule list sits at closed context `Γ = []` with a single
     unary frame binder (`compileFiniteHO_finite`) and is sound and complete at EVERY binder
     depth `d : ℕ` (`compileFiniteHO_adequate`).
   - **Part 2C (`FinitenessSeparation`)**: Exact finiteness separation against finite-site
     depth-indexed second-order `RuleSyntax.Program` (`finite_ctx_indexed_program_misses_depth_succ`,
     `depth_indexed_second_order_infinite_vs_finite_ho`).
3. **Section 3 (`EquationsAndScopes`)**:
   - **Part 3A**: Delayed non-Miller input comparison (`delayed_input_comparison_iff`),
     equational matching via nondeterministic `exchange` and orthogonal `PairJoinable`, and
     the commutativity boundary (`without_exchange_misses_comm`).
   - **Part 3B**: Church-frame hypothetical scopes (`scoped_hyp_adequate`,
     `no_hyp_leakage_after_exit`) and the scoped-absence boundary
     (`context_free_absent_unsound_under_with`).
4. **Section 4 (`IndexedSorts`)**: Indexed / dependent sort families at two tightly connected
   levels:
   - **Abstract index-conversion boundary** (`IndexedTheory`, `RigidIdxDerives`,
     `rigid_indexed_sorts_compile_finitely`, `structural_index_matching_incomplete`,
     `conversion_guarded_index_adequate`, `conversion_guarded_index_pairJoinable_adequate`,
     `indexed_matching_inherits_conversion_complexity`,
     `decidable_indexed_match_implies_decidable_idxConv`);
   - **Direct `FiniteHOTheory` / `compileFiniteHO` indexed-sort compilation**
     (`IndexedHOCompilation`: `taggedSig`, `IndexedHOTheory`, `compileRigidIndexedHO`,
     `compileConvGuardedIndexedHO`, `compileConvGuardedIndexedHO_finite_and_adequate`,
     `compileRigidIndexedHO_finite_and_adequate_when_free`, and end-to-end equational `Vec`
     separation `VecHOBridge.equational_vec_ho_separation_on_compileFiniteHO` executed inside
     `FHOProgramDerives (compileFiniteHO ...)` with balanced `HOEquation` `plus(zero, n) == n`).
5. **Section 5 (`Controls`)**: Kernel-verified positive and negative controls exercising
   multi-binder projection/permutation, depth-4 nested binder execution under a fixed finite
   program, scoped hypotheses with zero leakage, equational indexed `Vec`, and every hard
   negative boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteHOCompilation

open _root_.Relation
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence
open GSLTCompilation.GuardedBridge

/-! ## Section 1: Arbitrary Many-Sorted Injective Miller Spines & Projections -/

namespace MillerSpines

section VarEquality

variable {Srt : Type}

/-- Structural decidable equality on intrinsically sorted variables (requires no
`DecidableEq` instance on `Srt`). -/
def decEqVar : ∀ {Γ : List Srt} {s : Srt} (v w : Var Γ s), Decidable (v = w)
  | _ :: _, _, .zero, .zero => isTrue rfl
  | _ :: _, _, .zero, .succ _ => isFalse (fun h => nomatch h)
  | _ :: _, _, .succ _, .zero => isFalse (fun h => nomatch h)
  | _ :: _, _, .succ v, .succ w =>
      match decEqVar v w with
      | isTrue h => isTrue (congrArg Var.succ h)
      | isFalse h => isFalse (fun heq => h (Var.succ.inj heq))

instance instDecidableEqVar {Γ : List Srt} {s : Srt} : DecidableEq (Var Γ s) :=
  decEqVar

/-- Dependent witness that two variables in the same context occupy the same position,
carrying both their sort equality and transported variable equality. -/
structure VarEq {Srt : Type} {Γ : List Srt} {c s : Srt} (x : Var Γ c) (y : Var Γ s) : Type where
  sortEq : c = s
  varEq : sortEq ▸ x = y

/-- Dependent position comparison of two variables in the same context `Γ`. -/
def sameVarCast : ∀ {Γ : List Srt} {c s : Srt} (x : Var Γ c) (y : Var Γ s),
    Option (VarEq x y)
  | _ :: _, _, _, .zero, .zero => some ⟨rfl, rfl⟩
  | _ :: _, _, _, .zero, .succ _ => none
  | _ :: _, _, _, .succ _, .zero => none
  | _ :: _, _, _, .succ x, .succ y =>
      match sameVarCast x y with
      | some ⟨heq, h⟩ =>
          match heq, h with
          | rfl, h => some ⟨rfl, congrArg Var.succ h⟩
      | none => none

theorem sameVarCast_self : ∀ {Γ : List Srt} {s : Srt} (x : Var Γ s),
    sameVarCast x x = some ⟨rfl, rfl⟩
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ x => by
      simp only [sameVarCast, sameVarCast_self x]

theorem sameVar_true_cast {S : Signature} :
    ∀ {Γ : Ctx S} {c s : S.Srt} {x : Var Γ c} {y : Var Γ s},
      sameVar x y = true → ∃ h : c = s, h ▸ x = y
  | _ :: _, _, _, .zero, .zero, _ => ⟨rfl, rfl⟩
  | _ :: _, _, _, .zero, .succ _, h => by simp [sameVar] at h
  | _ :: _, _, _, .succ _, .zero, h => by simp [sameVar] at h
  | _ :: _, _, _, .succ x, .succ y, h => by
      obtain ⟨rfl, hxy⟩ := sameVar_true_cast (x := x) (y := y) h
      exact ⟨rfl, congrArg Var.succ hxy⟩

end VarEquality

section RenInjCore

variable {S : Signature}

/-- A sort-preserving **injective Miller spine / projection** `deps ↪ Ξ` equipped with a
computable optional inverse `inv?`. Covers both arbitrary permutations (`|deps| = |Ξ|`) and
arbitrary variable-omitting projections (`|deps| < |Ξ|`). -/
structure RenInj (S : Signature) (deps Ξ : Ctx S) where
  toFun : Ren S deps Ξ
  inv? : (s : S.Srt) → Var Ξ s → Option (Var deps s)
  inv?_toFun : ∀ (s : S.Srt) (v : Var deps s), inv? s (toFun s v) = some v
  toFun_of_inv?_some : ∀ {s : S.Srt} {x : Var Ξ s} {v : Var deps s},
    inv? s x = some v → toFun s v = x

namespace RenInj

/-- Membership predicate for the image of an injective renaming. -/
def inImage {deps Ξ : Ctx S} (p : RenInj S deps Ξ) (s : S.Srt) (x : Var Ξ s) : Prop :=
  (p.inv? s x).isSome = true

theorem toFun_injective {deps Ξ : Ctx S} (p : RenInj S deps Ξ) (s : S.Srt) :
    Function.Injective (p.toFun s) := by
  intro v₁ v₂ hEq
  have h1 := congrArg (p.inv? s) hEq
  rw [p.inv?_toFun, p.inv?_toFun] at h1
  exact Option.some.inj h1

theorem inImage_iff_exists {deps Ξ : Ctx S} (p : RenInj S deps Ξ) {s : S.Srt}
    (x : Var Ξ s) :
    p.inImage s x ↔ ∃ v : Var deps s, p.toFun s v = x := by
  unfold inImage
  constructor
  · intro h
    cases hInv : p.inv? s x with
    | none => rw [hInv] at h; cases h
    | some v => exact ⟨v, p.toFun_of_inv?_some hInv⟩
  · rintro ⟨v, rfl⟩
    rw [p.inv?_toFun]
    rfl

theorem inv?_eq_of_toFun_eq {deps Ξ : Ctx S} {p₁ p₂ : RenInj S deps Ξ}
    (hFun : p₁.toFun = p₂.toFun) (s : S.Srt) (x : Var Ξ s) :
    p₁.inv? s x = p₂.inv? s x := by
  cases h1 : p₁.inv? s x with
  | some v =>
      have hEq : p₂.toFun s v = x := by
        rw [← hFun]
        exact p₁.toFun_of_inv?_some h1
      rw [← hEq, p₂.inv?_toFun]
  | none =>
      cases h2 : p₂.inv? s x with
      | none => rfl
      | some v =>
          have hEq : p₁.toFun s v = x := by
            rw [hFun]
            exact p₂.toFun_of_inv?_some h2
          have h3 := p₁.inv?_toFun s v
          rw [hEq, h1] at h3
          cases h3

/-- Identity injective renaming. -/
def id (Γ : Ctx S) : RenInj S Γ Γ where
  toFun := fun _ v => v
  inv? := fun _ v => some v
  inv?_toFun := fun _ _ => rfl
  toFun_of_inv?_some := fun h => (Option.some.inj h).symm

/-- Empty injective renaming `[] ↪ Ξ`. -/
def empty (Ξ : Ctx S) : RenInj S [] Ξ where
  toFun := fun _ v => nomatch v
  inv? := fun _ _ => none
  inv?_toFun := fun _ v => nomatch v
  toFun_of_inv?_some := fun h => nomatch h

/-- Every bijective `RenEquiv` is an injective renaming (permutation case). -/
def ofRenEquiv {deps Ξ : Ctx S} (e : RenEquiv S deps Ξ) : RenInj S deps Ξ where
  toFun := e.toFun
  inv? := fun s x => some (e.invFun s x)
  inv?_toFun := fun s v => congrArg some (e.left_inv s v)
  toFun_of_inv?_some := fun h => by
    have hv := Option.some.inj h
    subst hv
    exact e.right_inv _ _

/-- Composition of injective renamings. -/
def comp {Γ Δ Θ : Ctx S} (p : RenInj S Γ Δ) (q : RenInj S Δ Θ) : RenInj S Γ Θ where
  toFun := fun s v => q.toFun s (p.toFun s v)
  inv? := fun s z => (q.inv? s z).bind (p.inv? s)
  inv?_toFun := fun s v => by
    simp only [q.inv?_toFun, Option.bind_some, p.inv?_toFun]
  toFun_of_inv?_some := by
    intro s z v h
    cases hq : q.inv? s z with
    | none => rw [hq] at h; cases h
    | some y =>
        rw [hq, Option.bind_some] at h
        rw [p.toFun_of_inv?_some h, q.toFun_of_inv?_some hq]

/-- Lift the computable optional inverse of `p` under a binder prefix `bs`. -/
def liftInv? {Γ Δ : Ctx S} (p : RenInj S Γ Δ) :
    (bs : Ctx S) → (s : S.Srt) → Var (bs ++ Δ) s → Option (Var (bs ++ Γ) s)
  | [], s, v => p.inv? s v
  | _ :: _, _, .zero => some .zero
  | _ :: bs, s, .succ w => (liftInv? p bs s w).map Var.succ

theorem liftInv?_liftRen {Γ Δ : Ctx S} (p : RenInj S Γ Δ) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Γ) s),
      liftInv? p bs s (liftRen p.toFun bs s v) = some v
  | [], s, v => p.inv?_toFun s v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ w => by
      simp only [liftRen, liftInv?, liftInv?_liftRen p bs s w, Option.map_some]

theorem liftRen_of_liftInv?_some {Γ Δ : Ctx S} (p : RenInj S Γ Δ) :
    ∀ (bs : Ctx S) {s : S.Srt} {x : Var (bs ++ Δ) s} {v : Var (bs ++ Γ) s},
      liftInv? p bs s x = some v → liftRen p.toFun bs s v = x
  | [], _, _, _, h => p.toFun_of_inv?_some h
  | _ :: _, _, .zero, _, h => by
      have hv := Option.some.inj h
      subst hv
      rfl
  | _ :: bs, s, .succ x, v, h => by
      simp only [liftInv?] at h
      cases hRec : liftInv? p bs s x with
      | none => rw [hRec] at h; cases h
      | some w =>
          rw [hRec, Option.map_some] at h
          have hv := Option.some.inj h
          subst hv
          exact congrArg Var.succ (liftRen_of_liftInv?_some p bs hRec)

/-- Lift an injective renaming under an additional binder prefix `bs`. -/
def lift {Γ Δ : Ctx S} (p : RenInj S Γ Δ) (bs : Ctx S) : RenInj S (bs ++ Γ) (bs ++ Δ) where
  toFun := liftRen p.toFun bs
  inv? := liftInv? p bs
  inv?_toFun := liftInv?_liftRen p bs
  toFun_of_inv?_some := fun h => liftRen_of_liftInv?_some p bs h

/-- Extend an injective Miller spine `p : RenInj S deps Ξ` across a context partition
`P : CtxPartition S Ξ Γ Δ`, mapping `deps` via `p` into the local part and fixing every
ambient variable in `Γ`. -/
def millerProjRen {deps Ξ Γ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
    (p : RenInj S deps Ξ) : RenInj S (deps ++ Γ) Δ where
  toFun := joinRen (fun s v => P.inLocal s (p.toFun s v)) P.inAmbient
  inv? := fun s z => match P.split s z with
    | .inl x => (p.inv? s x).map (injPrefix deps)
    | .inr y => some (weakenVar deps y)
  inv?_toFun := by
    intro s z
    have hJoin := join_splitVar deps z
    unfold joinRen
    cases hSp : splitVar deps z with
    | inl v =>
        rw [hSp] at hJoin
        simp only [P.split_inLocal, p.inv?_toFun, Option.map_some, hJoin]
    | inr y =>
        rw [hSp] at hJoin
        simp only [P.split_inAmbient, hJoin]
  toFun_of_inv?_some := by
    intro s z w h
    have hP := P.join_split s z
    cases hSp : P.split s z with
    | inl x =>
        simp only [hSp] at h hP
        cases hInv : p.inv? s x with
        | none => rw [hInv] at h; cases h
        | some v =>
            rw [hInv, Option.map_some] at h
            have hw := Option.some.inj h
            subst hw
            simp only [joinRen, splitVar_injPrefix, p.toFun_of_inv?_some hInv, hP]
    | inr y =>
        simp only [hSp] at h hP
        have hw := Option.some.inj h
        subst hw
        simp only [joinRen, splitVar_weakenVar, hP]

/-- Lift an injective Miller spine `p : RenInj S deps Ξ` over an ambient context `Γ`,
mapping `deps ++ Γ ↪ Ξ ++ Γ`. -/
def liftInj {deps Ξ : Ctx S} (p : RenInj S deps Ξ) (Γ : Ctx S) :
    RenInj S (deps ++ Γ) (Ξ ++ Γ) :=
  millerProjRen (CtxPartition.std Ξ Γ) p

/-- Helper renaming for `RenInj.cons`. -/
def consToFun {b : S.Srt} {deps Ξ : Ctx S} (x₀ : Var Ξ b) (p : RenInj S deps Ξ) :
    Ren S (b :: deps) Ξ
  | _, .zero => x₀
  | s, .succ w => p.toFun s w

theorem consToFun_zero {b : S.Srt} {deps Ξ : Ctx S} (x₀ : Var Ξ b) (p : RenInj S deps Ξ) :
    consToFun x₀ p b .zero = x₀ := rfl

theorem consToFun_succ {b : S.Srt} {deps Ξ : Ctx S} (x₀ : Var Ξ b) (p : RenInj S deps Ξ)
    (s : S.Srt) (w : Var deps s) :
    consToFun x₀ p s (.succ w) = p.toFun s w := rfl

/-- Cons a fresh variable `x₀ ∉ Im(p)` onto the front of an injective spine. -/
def cons {b : S.Srt} {deps Ξ : Ctx S} (x₀ : Var Ξ b) (p : RenInj S deps Ξ)
    (hFresh : p.inv? b x₀ = none) : RenInj S (b :: deps) Ξ where
  toFun := consToFun x₀ p
  inv? := fun s y =>
    match sameVarCast x₀ y with
    | some ⟨heq, _⟩ => some (heq ▸ Var.zero)
    | none => (p.inv? s y).map Var.succ
  inv?_toFun := by
    intro s v
    cases v with
    | zero =>
        rw [consToFun_zero, sameVarCast_self]
    | succ w =>
        rw [consToFun_succ]
        cases hCast : sameVarCast x₀ (p.toFun s w) with
        | none =>
            simp only [p.inv?_toFun, Option.map_some]
        | some pair =>
            rcases pair with ⟨rfl, hEq⟩
            have h1 := congrArg (p.inv? b) hEq
            rw [hFresh, p.inv?_toFun] at h1
            cases h1
  toFun_of_inv?_some := by
    intro s y v h
    cases hCast : sameVarCast x₀ y with
    | some pair =>
        rcases pair with ⟨rfl, hEq⟩
        simp only [hCast] at h
        have hv := Option.some.inj h
        subst hv
        exact hEq
    | none =>
        simp only [hCast] at h
        cases hInv : p.inv? s y with
        | none => rw [hInv] at h; cases h
        | some w =>
            rw [hInv, Option.map_some] at h
            have hv := Option.some.inj h
            subst hv
            exact p.toFun_of_inv?_some hInv

/-- Drop the head of an injective spine `b :: deps ↪ Ξ`. -/
def tail {b : S.Srt} {deps Ξ : Ctx S} (p : RenInj S (b :: deps) Ξ) : RenInj S deps Ξ where
  toFun := fun s w => p.toFun s (.succ w)
  inv? := fun s y => match p.inv? s y with
    | some (.succ w) => some w
    | _ => none
  inv?_toFun := fun s w => by
    simp only [p.inv?_toFun]
  toFun_of_inv?_some := by
    intro s y w h
    cases hInv : p.inv? s y with
    | none => rw [hInv] at h; cases h
    | some v =>
        rw [hInv] at h
        cases v with
        | zero => cases h
        | succ w' =>
            have hw := Option.some.inj h
            subst hw
            exact p.toFun_of_inv?_some hInv

end RenInj

/-! ### Variable Occurrence Restriction (`UsesOnlyVars`) & Automatic Freshness -/

/-- Lift a variable predicate `P` under a binder prefix `bs`: newly bound variables
are always permitted, while variables from `Δ` must satisfy `P`. -/
def liftVarPred {Δ : Ctx S} (P : ∀ s, Var Δ s → Prop) :
    (bs : Ctx S) → ∀ s, Var (bs ++ Δ) s → Prop
  | [], s, v => P s v
  | _ :: _, _, .zero => True
  | _ :: bs, s, .succ w => liftVarPred P bs s w

theorem liftVarPred_iff_of_equiv {Δ : Ctx S} {P Q : ∀ s, Var Δ s → Prop}
    (hEquiv : ∀ s v, P s v ↔ Q s v) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Δ) s),
      liftVarPred P bs s v ↔ liftVarPred Q bs s v
  | [], s, v => hEquiv s v
  | _ :: _, _, .zero => Iff.rfl
  | _ :: bs, s, .succ w => liftVarPred_iff_of_equiv hEquiv bs s w

theorem liftVarPred_inImage_iff {Γ Δ : Ctx S} (p : RenInj S Γ Δ) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Δ) s),
      liftVarPred p.inImage bs s v ↔ (p.lift bs).inImage s v
  | [], _, _ => Iff.rfl
  | _ :: _, _, .zero => by simp [liftVarPred, RenInj.inImage, RenInj.lift, RenInj.liftInv?]
  | _ :: bs, s, .succ w => by
      simp only [liftVarPred, RenInj.inImage, RenInj.lift, RenInj.liftInv?, Option.isSome_map]
      exact liftVarPred_inImage_iff p bs s w

theorem liftVarPred_weakenVar_iff {Δ : Ctx S} (P : ∀ s, Var Δ s → Prop) {c : S.Srt}
    (x : Var Δ c) :
    ∀ (bs : Ctx S), liftVarPred P bs c (weakenVar bs x) ↔ P c x
  | [] => Iff.rfl
  | _ :: bs => liftVarPred_weakenVar_iff P x bs

mutual
/-- Every free variable occurring in `t` satisfies predicate `P` (newly bound variables
introduced beneath constructors inside `t` are automatically permitted). -/
def UsesOnlyVars {Δ : Ctx S} (P : ∀ s, Var Δ s → Prop) :
    {s : S.Srt} → Term S Δ s → Prop
  | s, .var v => P s v
  | _, .op _ args => UsesOnlyVarsArgs P args

def UsesOnlyVarsArgs {Δ : Ctx S} (P : ∀ s, Var Δ s → Prop) :
    {as : List (List S.Srt × S.Srt)} → Args S as Δ → Prop
  | _, .nil => True
  | _, .cons (bs := bs) hd tl =>
      UsesOnlyVars (liftVarPred P bs) hd ∧ UsesOnlyVarsArgs P tl
end

mutual
theorem usesOnlyVars_iff_of_equiv :
    ∀ {Δ : Ctx S} {P Q : ∀ s, Var Δ s → Prop}
      (_ : ∀ s v, P s v ↔ Q s v) {s : S.Srt} (t : Term S Δ s),
      UsesOnlyVars P t ↔ UsesOnlyVars Q t
  | _, _, _, hEquiv, s, .var v => hEquiv s v
  | _, _, _, hEquiv, _, .op _ args => usesOnlyVarsArgs_iff_of_equiv hEquiv args

theorem usesOnlyVarsArgs_iff_of_equiv :
    ∀ {Δ : Ctx S} {P Q : ∀ s, Var Δ s → Prop}
      (_ : ∀ s v, P s v ↔ Q s v) {as : List (List S.Srt × S.Srt)} (args : Args S as Δ),
      UsesOnlyVarsArgs P args ↔ UsesOnlyVarsArgs Q args
  | _, _, _, _, _, .nil => Iff.rfl
  | _, _, _, hEquiv, _, .cons (bs := bs) hd tl =>
      and_congr
        (usesOnlyVars_iff_of_equiv (liftVarPred_iff_of_equiv hEquiv bs) hd)
        (usesOnlyVarsArgs_iff_of_equiv hEquiv tl)
end

mutual
/-- Automatic non-dependence / freshness: if `UsesOnlyVars P t` holds and `x` is excluded
from `P`, then `x` has zero occurrences in `t`. -/
theorem usesOnlyVars_countVar_zero :
    ∀ {Δ : Ctx S} {P : ∀ s, Var Δ s → Prop} {c : S.Srt} (x : Var Δ c)
      (_ : ¬ P c x) {s : S.Srt} (t : Term S Δ s),
      UsesOnlyVars P t → countVar x t = 0
  | _, _, _, x, hNot, _, .var v, hUse => by
      simp only [countVar]
      cases hSame : sameVar x v with
      | false => rfl
      | true =>
          obtain ⟨rfl, rfl⟩ := sameVar_true_cast hSame
          exact absurd hUse hNot
  | _, _, _, x, hNot, _, .op _ args, hUse =>
      usesOnlyVarsArgs_countVarArgs_zero x hNot args hUse

theorem usesOnlyVarsArgs_countVarArgs_zero :
    ∀ {Δ : Ctx S} {P : ∀ s, Var Δ s → Prop} {c : S.Srt} (x : Var Δ c)
      (_ : ¬ P c x) {as : List (List S.Srt × S.Srt)} (args : Args S as Δ),
      UsesOnlyVarsArgs P args → countVarArgs x args = 0
  | _, _, _, _, _, _, .nil, _ => rfl
  | _, P, _, x, hNot, _, .cons (bs := bs) hd tl, hUse => by
      simp only [UsesOnlyVarsArgs] at hUse
      rcases hUse with ⟨hHd, hTl⟩
      have hNotLift : ¬ liftVarPred P bs _ (weakenVar bs x) := by
        rwa [liftVarPred_weakenVar_iff]
      simp only [countVarArgs,
        usesOnlyVars_countVar_zero (weakenVar bs x) hNotLift hd hHd,
        usesOnlyVarsArgs_countVarArgs_zero x hNot tl hTl]
end

/-- Automatic freshness wrt every omitted bound variable `x ∈ Ξ \ Im(p.toFun)`. -/
theorem omitted_var_fresh_of_usesOnlyVars {deps Ξ Γ : Ctx S} (p : RenInj S deps Ξ)
    {c s : S.Srt} (x : Var Ξ c) (hOmit : p.inv? c x = none) (t : Term S (Ξ ++ Γ) s)
    (hUse : UsesOnlyVars (p.liftInj Γ).inImage t) :
    countVar (injPrefix Ξ x) t = 0 := by
  refine usesOnlyVars_countVar_zero (injPrefix Ξ x) ?_ t hUse
  simp [RenInj.inImage, RenInj.liftInj, RenInj.millerProjRen, CtxPartition.std,
    splitVar_injPrefix, hOmit]

/-! ### Computable Body Extraction & Exact Unitary Projection Matching -/

mutual
/-- Computable optional un-renaming along an injective Miller spine `p : RenInj S Γ₁ Γ₂`.
Succeeds if and only if `t` uses only variables in `Im(p.toFun)`. -/
def extractMillerBody? {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) :
    {s : S.Srt} → Term S Γ₂ s → Option (Term S Γ₁ s)
  | s, .var v => (p.inv? s v).map Term.var
  | _, .op o args => (extractMillerArgs? p args).map (Term.op o)

def extractMillerArgs? {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) :
    {as : List (List S.Srt × S.Srt)} → Args S as Γ₂ → Option (Args S as Γ₁)
  | _, .nil => some .nil
  | _, .cons (bs := bs) hd tl =>
      match extractMillerBody? (p.lift bs) hd, extractMillerArgs? p tl with
      | some hd', some tl' => some (.cons hd' tl')
      | _, _ => none
end

mutual
theorem extractMillerBody?_rename :
    ∀ {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) {s : S.Srt} (b : Term S Γ₁ s),
      extractMillerBody? p (rename p.toFun b) = some b
  | _, _, p, s, .var v => by
      simp only [rename, extractMillerBody?, p.inv?_toFun, Option.map_some]
  | _, _, p, _, .op o args => by
      simp only [rename, extractMillerBody?, extractMillerArgs?_renameArgs p args, Option.map_some]

theorem extractMillerArgs?_renameArgs :
    ∀ {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) {as : List (List S.Srt × S.Srt)}
      (args : Args S as Γ₁),
      extractMillerArgs? p (renameArgs p.toFun args) = some args
  | _, _, _, _, .nil => rfl
  | _, _, p, _, .cons (bs := bs) hd tl => by
      have hHd := extractMillerBody?_rename (p.lift bs) hd
      have hTl := extractMillerArgs?_renameArgs p tl
      change (match extractMillerBody? (p.lift bs) (rename (p.lift bs).toFun hd),
          extractMillerArgs? p (renameArgs p.toFun tl) with
        | some hd', some tl' => some (Args.cons hd' tl')
        | _, _ => none) = some (Args.cons hd tl)
      rw [hHd, hTl]
end

mutual
theorem rename_of_extractMillerBody?_some :
    ∀ {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) {s : S.Srt}
      {t : Term S Γ₂ s} {b : Term S Γ₁ s},
      extractMillerBody? p t = some b → rename p.toFun b = t
  | _, _, p, s, .var v, b, h => by
      simp only [extractMillerBody?] at h
      cases hInv : p.inv? s v with
      | none => rw [hInv] at h; cases h
      | some w =>
          rw [hInv, Option.map_some] at h
          have hb := Option.some.inj h
          subst hb
          exact congrArg Term.var (p.toFun_of_inv?_some hInv)
  | _, _, p, _, .op o args, b, h => by
      simp only [extractMillerBody?] at h
      cases hArgs : extractMillerArgs? p args with
      | none => rw [hArgs] at h; cases h
      | some args' =>
          rw [hArgs, Option.map_some] at h
          have hb := Option.some.inj h
          subst hb
          exact congrArg (Term.op o) (renameArgs_of_extractMillerArgs?_some p hArgs)

theorem renameArgs_of_extractMillerArgs?_some :
    ∀ {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) {as : List (List S.Srt × S.Srt)}
      {args : Args S as Γ₂} {args' : Args S as Γ₁},
      extractMillerArgs? p args = some args' → renameArgs p.toFun args' = args
  | _, _, _, _, .nil, args', h => by
      have h' := Option.some.inj h
      subst h'
      rfl
  | _, _, p, _, .cons (bs := bs) hd tl, args', h => by
      simp only [extractMillerArgs?] at h
      cases hHd : extractMillerBody? (p.lift bs) hd with
      | none => rw [hHd] at h; cases h
      | some hd' =>
          cases hTl : extractMillerArgs? p tl with
          | none => rw [hHd, hTl] at h; cases h
          | some tl' =>
              rw [hHd, hTl] at h
              have h' := Option.some.inj h
              subst h'
              exact congrArg₂ Args.cons
                (rename_of_extractMillerBody?_some (p.lift bs) hHd)
                (renameArgs_of_extractMillerArgs?_some p hTl)
end

mutual
theorem extractMillerBody?_isSome_iff :
    ∀ {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) {s : S.Srt} (t : Term S Γ₂ s),
      (extractMillerBody? p t).isSome = true ↔ UsesOnlyVars p.inImage t
  | _, _, p, s, .var v => by
      simp only [extractMillerBody?, Option.isSome_map, UsesOnlyVars, RenInj.inImage]
  | _, _, p, _, .op _ args => by
      simp only [extractMillerBody?, Option.isSome_map, UsesOnlyVars]
      exact extractMillerArgs?_isSome_iff p args

theorem extractMillerArgs?_isSome_iff :
    ∀ {Γ₁ Γ₂ : Ctx S} (p : RenInj S Γ₁ Γ₂) {as : List (List S.Srt × S.Srt)}
      (args : Args S as Γ₂),
      (extractMillerArgs? p args).isSome = true ↔ UsesOnlyVarsArgs p.inImage args
  | _, _, _, _, .nil => by simp [extractMillerArgs?, UsesOnlyVarsArgs]
  | _, _, p, _, .cons (bs := bs) hd tl => by
      simp only [extractMillerArgs?, UsesOnlyVarsArgs]
      rw [usesOnlyVars_iff_of_equiv (liftVarPred_inImage_iff p bs) hd,
        ← extractMillerBody?_isSome_iff (p.lift bs) hd,
        ← extractMillerArgs?_isSome_iff p tl]
      cases extractMillerBody? (p.lift bs) hd <;> cases extractMillerArgs? p tl <;> simp
end

/-- **Exact Unitary Projection Matching (`millerProj_match_iff`)**:
For any injective Miller spine `p : RenInj S deps Ξ` (permutation OR variable-omitting
projection), any ambient context `Γ`, and any target term `t : Term S (Ξ ++ Γ) s`:
1. `t` matches `rename (p.liftInj Γ).toFun b` for some `b` if and only if
   `UsesOnlyVars (p.liftInj Γ).inImage t` (exact non-dependence on omitted binders);
2. `extractMillerBody? (p.liftInj Γ) t = some b ↔ rename (p.liftInj Γ).toFun b = t`;
3. The matching body `b` is unique (**unitary MGU**). -/
theorem millerProj_match_iff {deps Ξ Γ : Ctx S} (p : RenInj S deps Ξ) {s : S.Srt}
    (t : Term S (Ξ ++ Γ) s) :
    (∃ b : Term S (deps ++ Γ) s, rename (p.liftInj Γ).toFun b = t) ↔
      UsesOnlyVars (p.liftInj Γ).inImage t := by
  rw [← extractMillerBody?_isSome_iff (p.liftInj Γ) t]
  constructor
  · rintro ⟨b, rfl⟩
    rw [extractMillerBody?_rename]
    rfl
  · intro hSome
    cases hExt : extractMillerBody? (p.liftInj Γ) t with
    | none => rw [hExt] at hSome; cases hSome
    | some b => exact ⟨b, rename_of_extractMillerBody?_some (p.liftInj Γ) hExt⟩

theorem millerProj_extract_iff {deps Ξ Γ : Ctx S} (p : RenInj S deps Ξ) {s : S.Srt}
    (t : Term S (Ξ ++ Γ) s) (b : Term S (deps ++ Γ) s) :
    extractMillerBody? (p.liftInj Γ) t = some b ↔ rename (p.liftInj Γ).toFun b = t := by
  constructor
  · exact rename_of_extractMillerBody?_some (p.liftInj Γ)
  · intro h
    rw [← h, extractMillerBody?_rename]

theorem millerProj_match_unique {deps Ξ Γ : Ctx S} (p : RenInj S deps Ξ) {s : S.Srt}
    {t : Term S (Ξ ++ Γ) s} {b₁ b₂ : Term S (deps ++ Γ) s}
    (h₁ : rename (p.liftInj Γ).toFun b₁ = t) (h₂ : rename (p.liftInj Γ).toFun b₂ = t) :
    b₁ = b₂ :=
  rename_injective (p.liftInj Γ).toFun_injective (h₁.trans h₂.symm)

/-! ### General Arbitrary-Depth Injective Miller Patterns & Computable Matching -/

/-- Computable decision and extraction of an injective Miller spine from a metavariable
argument list (works over ANY many-sorted binding signature with zero extra typeclasses). -/
def extractSpine? {M : List (MetaArity S)} :
    ∀ {deps Ξ : Ctx S}, Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ →
      Option (RenInj S deps Ξ)
  | [], Ξ, .nil => some (RenInj.empty Ξ)
  | _ :: _, _, .cons (.var x₀) tl =>
      match extractSpine? tl with
      | none => none
      | some pRest =>
          match h : pRest.inv? _ x₀ with
          | none => some (RenInj.cons x₀ pRest h)
          | some _ => none
  | _ :: _, _, .cons (.op _ _) _ => none

/-- A metavariable argument spine is an **injective Miller spine** in local context `Ξ`
when its arguments are pairwise distinct bound variables of `Ξ` (supporting arbitrary
permutations AND variable-omitting projections). -/
def IsInjMillerSpine {M : List (MetaArity S)} {deps Ξ : Ctx S}
    (args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ) : Prop :=
  ∃ p : RenInj S deps Ξ,
    ∀ s (v : Var deps s), argsToSub args s v = Term.var (S := withMetas S M) (p.toFun s v)

theorem extractSpine?_sound {M : List (MetaArity S)} :
    ∀ {deps Ξ : Ctx S} {args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ}
      {p : RenInj S deps Ξ},
      extractSpine? args = some p →
      ∀ s (v : Var deps s), argsToSub args s v = Term.var (S := withMetas S M) (p.toFun s v)
  | [], _, .nil, _, _, _, v => nomatch v
  | _ :: _, _, .cons (.op _ _) _, _, h, _, _ => by cases h
  | _ :: _, _, .cons (.var x₀) tl, p, h, s, v => by
      simp only [extractSpine?] at h
      cases hRest : extractSpine? tl with
      | none => simp [hRest] at h
      | some pRest =>
          simp only [hRest] at h
          split at h
          · have hp := Option.some.inj h
            subst hp
            cases v with
            | zero => rfl
            | succ w => exact extractSpine?_sound hRest s w
          · cases h

theorem extractSpine?_complete {M : List (MetaArity S)} :
    ∀ {deps Ξ : Ctx S} {args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ}
      (p : RenInj S deps Ξ),
      (∀ s (v : Var deps s), argsToSub args s v = Term.var (S := withMetas S M) (p.toFun s v)) →
      ∃ p' : RenInj S deps Ξ, extractSpine? args = some p' ∧ p'.toFun = p.toFun
  | [], Ξ, .nil, p, _ =>
      ⟨RenInj.empty Ξ, rfl, by funext _ v; exact nomatch v⟩
  | b :: rest, Ξ, .cons hd tl, p, hp => by
      have hHd : hd = Term.var (S := withMetas S M) (p.toFun b .zero) := hp b .zero
      subst hHd
      have hTlSpec : ∀ s (w : Var rest s),
          argsToSub tl s w = Term.var (S := withMetas S M) (p.tail.toFun s w) :=
        fun s w => hp s (.succ w)
      obtain ⟨pRest, hRest, hFunRest⟩ := extractSpine?_complete p.tail hTlSpec
      have hFresh : pRest.inv? b (p.toFun b .zero) = none := by
        cases hInv : pRest.inv? b (p.toFun b .zero) with
        | none => rfl
        | some w =>
            have hEq : p.toFun b (.succ w) = p.toFun b .zero := by
              change p.tail.toFun b w = p.toFun b .zero
              rw [← hFunRest]
              exact pRest.toFun_of_inv?_some hInv
            exact absurd (p.toFun_injective b hEq) (fun h => nomatch h)
      refine ⟨RenInj.cons (p.toFun b .zero) pRest hFresh, ?_, ?_⟩
      · simp only [extractSpine?, hRest]
        split
        · rfl
        · rename_i hEq
          rw [hFresh] at hEq
          cases hEq
      · funext s v
        cases v with
        | zero => rfl
        | succ w =>
            change pRest.toFun s w = p.toFun s (.succ w)
            rw [hFunRest]
            rfl

theorem isInjMillerSpine_iff_extractSpine?_isSome {M : List (MetaArity S)} {deps Ξ : Ctx S}
    (args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ) :
    IsInjMillerSpine args ↔ (extractSpine? args).isSome = true := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨p', hExt, _⟩ := extractSpine?_complete p hp
    rw [hExt]; rfl
  · intro hSome
    cases hExt : extractSpine? args with
    | none => rw [hExt] at hSome; cases hSome
    | some p => exact ⟨p, extractSpine?_sound hExt⟩

theorem isInjMillerSpine_of_isMillerSpine {M : List (MetaArity S)} {deps Ξ : Ctx S}
    {args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ}
    (h : IsMillerSpine args) : IsInjMillerSpine args := by
  obtain ⟨e, he⟩ := h
  exact ⟨RenInj.ofRenEquiv e, he⟩

mutual
/-- Arbitrary-depth **injective Miller pattern**: allows arbitrary nested constructors,
arbitrary nested binders, and arbitrary injective Miller spines (`RenInj` — both
permutations and variable-omitting projections). -/
def IsMillerPattern {M : List (MetaArity S)} :
    {Ξ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Ξ s → Prop
  | _, _, .var _ => True
  | _, _, .op (.inl _) args => IsMillerPatternArgs args
  | _, _, .op (.inr (.mk _)) args => IsInjMillerSpine args

def IsMillerPatternArgs {M : List (MetaArity S)} :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} → Args (withMetas S M) as Ξ → Prop
  | _, _, .nil => True
  | _, _, .cons hd tl => IsMillerPattern hd ∧ IsMillerPatternArgs tl
end

theorem metaCountArgs_zero_of_injMillerSpine {M : List (MetaArity S)} (i : Fin M.length)
    {deps Ξ : Ctx S} (args : Args (withMetas S M) (deps.map (fun b => ([], b))) Ξ)
    (h : IsInjMillerSpine args) : metaCountArgs i args = 0 := by
  obtain ⟨p, hp⟩ := h
  exact metaCountArgs_zero_of_varSpine i args p.toFun hp

theorem millerProj_instantiate_eq_rename {M : List (MetaArity S)} {Ξ Γ Δ : Ctx S}
    (P : CtxPartition S Ξ Γ Δ) (body : ContextualAssignment S M Γ)
    (i : Fin M.length)
    (args : Args (withMetas S M) ((M.get i).1.map (fun b => ([], b))) Ξ)
    (p : RenInj S (M.get i).1 Ξ)
    (hp : ∀ s (v : Var (M.get i).1 s),
      argsToSub args s v = Term.var (S := withMetas S M) (p.toFun s v)) :
    ContextualAssignment.instantiate body P.ambientSub P.localSub
      (.op (.inr (.mk i)) args) =
      rename (RenInj.millerProjRen P p).toFun (body i) := by
  simp only [ContextualAssignment.instantiate, ContextualAssignment.apply]
  have hArgs :
      argsToSub (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args) =
        fun s v => Term.var (P.inLocal s (p.toFun s v)) := by
    funext s v
    rw [ContextualAssignment.argsToSub_instantiateArgs, hp s v]
    rfl
  rw [hArgs]
  have hJoin :
      ContextualAssignment.joinSub
        (fun s v => Term.var (P.inLocal s (p.toFun s v))) P.ambientSub =
        fun s z => Term.var (RenInj.millerProjRen P p |>.toFun s z) := by
    funext s z
    exact joinSub_var (fun r v => P.inLocal r (p.toFun r v)) P.inAmbient s z
  rw [hJoin, bind_var_eq_rename]

mutual
/-- Uniqueness of every occurring metavariable's body under ANY `IsMillerPattern`
(arbitrary nesting depth, arbitrary projections/permutations). -/
theorem millerPattern_match_unique_aux {M : List (MetaArity S)} {Γ : Ctx S}
    {body₁ body₂ : ContextualAssignment S M Γ} :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (P : CtxPartition S Ξ Γ Δ)
      (pat : Term (withMetas S M) Ξ s),
      IsMillerPattern pat →
      ContextualAssignment.instantiate body₁ P.ambientSub P.localSub pat =
        ContextualAssignment.instantiate body₂ P.ambientSub P.localSub pat →
      ∀ i : Fin M.length, 0 < metaCount i pat → body₁ i = body₂ i
  | _, _, _, _, .var _, _, _, _, hCnt => by simp [metaCount] at hCnt
  | _, _, _, P, .op (.inl f) args, hPat, hEq, i, hCnt => by
      simp only [ContextualAssignment.instantiate, Term.op.injEq, heq_eq_eq, true_and] at hEq
      exact millerPatternArgs_match_unique_aux P args hPat hEq i hCnt
  | _, _, _, P, .op (.inr (.mk j)) args, hPat, hEq, i, hCnt => by
      have hZero := metaCountArgs_zero_of_injMillerSpine i args hPat
      simp only [metaCount, hZero, Nat.add_zero] at hCnt
      have hji : j = i := by
        by_contra hne
        simp [hne] at hCnt
      subst hji
      obtain ⟨p, hp⟩ := hPat
      rw [millerProj_instantiate_eq_rename P body₁ j args p hp,
        millerProj_instantiate_eq_rename P body₂ j args p hp] at hEq
      exact rename_injective (RenInj.millerProjRen P p).toFun_injective hEq

theorem millerPatternArgs_match_unique_aux {M : List (MetaArity S)} {Γ : Ctx S}
    {body₁ body₂ : ContextualAssignment S M Γ} :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
      (args : Args (withMetas S M) as Ξ),
      IsMillerPatternArgs args →
      ContextualAssignment.instantiateArgs body₁ P.ambientSub P.localSub args =
        ContextualAssignment.instantiateArgs body₂ P.ambientSub P.localSub args →
      ∀ i : Fin M.length, 0 < metaCountArgs i args → body₁ i = body₂ i
  | _, _, _, _, .nil, _, _, _, hCnt => by simp [metaCountArgs] at hCnt
  | _, _, _, P, .cons (bs := bs) hd tl, hArgs, hEq, i, hCnt => by
      simp only [IsMillerPatternArgs] at hArgs
      rcases hArgs with ⟨hHd, hTl⟩
      have hPair := Args.cons.inj hEq
      simp only [metaCountArgs] at hCnt
      by_cases h1 : 0 < metaCount i hd
      · have hHdEq :
            ContextualAssignment.instantiate body₁ (P.lift bs).ambientSub (P.lift bs).localSub hd =
            ContextualAssignment.instantiate body₂ (P.lift bs).ambientSub (P.lift bs).localSub hd := by
          rw [← P.weakenSub_ambientSub bs, ← P.liftSub_localSub bs]
          exact hPair.1
        exact millerPattern_match_unique_aux (P.lift bs) hd hHd hHdEq i h1
      · have h2 : 0 < metaCountArgs i tl := by omega
        exact millerPatternArgs_match_unique_aux P tl hTl hPair.2 i h2
end

/-- **Uniqueness of Arbitrary-Depth Linear Miller Matching (`linearMiller_match_unique`)**:
For any `IsMillerPattern` `lhs` (arbitrary depth, arbitrary projections and permutations)
and any two contextual assignments matching `lhs` to the same term `t`, they agree on
every metavariable occurring in `lhs`. -/
theorem linearMiller_match_unique {M : List (MetaArity S)} {Ξ Γ : Ctx S} {s : S.Srt}
    (lhs : Term (withMetas S M) Ξ s) (hPat : IsMillerPattern lhs)
    {body₁ body₂ : ContextualAssignment S M Γ} {t : Term S (Ξ ++ Γ) s}
    (h₁ : instAt body₁ lhs = t) (h₂ : instAt body₂ lhs = t) :
    ∀ i : Fin M.length, 0 < metaCount i lhs → body₁ i = body₂ i :=
  millerPattern_match_unique_aux (CtxPartition.std Ξ Γ) lhs hPat (h₁.trans h₂.symm)

/-! ### Computable Linear Miller Matcher (`matchMillerPattern?`) -/

/-- Partial metavariable assignment produced incrementally during pattern matching. -/
abbrev PartialAssign (S : Signature) (M : List (MetaArity S)) (Γ : Ctx S) : Type :=
  (i : Fin M.length) → Option (Term S ((M.get i).1 ++ Γ) (M.get i).2)

def emptyPartial {M : List (MetaArity S)} {Γ : Ctx S} : PartialAssign S M Γ :=
  fun _ => none

def updatePartial {M : List (MetaArity S)} {Γ : Ctx S} (acc : PartialAssign S M Γ)
    (i : Fin M.length) (val : Term S ((M.get i).1 ++ Γ) (M.get i).2) :
    PartialAssign S M Γ :=
  fun j => if h : j = i then some (h ▸ val) else acc j

/-- A total contextual assignment `body` extends an incomplete assignment `pa`. -/
def PartialExtends {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) (pa : PartialAssign S M Γ) : Prop :=
  ∀ (i : Fin M.length) (b : Term S ((M.get i).1 ++ Γ) (M.get i).2),
    pa i = some b → body i = b

theorem isLinear_cons_hd {M : List (MetaArity S)} {bs : Ctx S} {s : S.Srt}
    {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S}
    {hd : Term (withMetas S M) (bs ++ Ξ) s} {tl : Args (withMetas S M) as Ξ}
    (hLin : IsLinearArgs (.cons hd tl)) : IsLinearTerm hd := by
  intro i
  have := hLin i
  simp only [metaCountArgs] at this
  omega

theorem isLinear_cons_tl {M : List (MetaArity S)} {bs : Ctx S} {s : S.Srt}
    {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S}
    {hd : Term (withMetas S M) (bs ++ Ξ) s} {tl : Args (withMetas S M) as Ξ}
    (hLin : IsLinearArgs (.cons hd tl)) : IsLinearArgs tl := by
  intro i
  have := hLin i
  simp only [metaCountArgs] at this
  omega

section ComputableMatcher

variable [∀ s : S.Srt, DecidableEq (S.Op s)]

mutual
/-- Computable linear Miller pattern matcher over arbitrary many-sorted binding signatures,
arbitrary binder nesting depths, and arbitrary projections/permutations (`RenInj`). -/
def matchMillerPattern? {M : List (MetaArity S)} {Γ : Ctx S} :
    {Ξ Δ : Ctx S} → {s : S.Srt} → CtxPartition S Ξ Γ Δ →
    Term (withMetas S M) Ξ s → Term S Δ s → PartialAssign S M Γ →
    Option (PartialAssign S M Γ)
  | _, _, s, P, .var x, .var z, acc =>
      if P.inLocal s x = z then some acc else none
  | _, _, _, _, .var _, .op _ _, _ => none
  | _, _, _, _, .op (.inl _) _, .var _, _ => none
  | _, _, _, P, .op (.inl f) patArgs, .op g tArgs, acc =>
      if h : f = g then
        matchMillerArgs? P (h ▸ patArgs) tArgs acc
      else none
  | _, _, _, P, .op (.inr (.mk i)) spineArgs, t, acc =>
      match extractSpine? spineArgs with
      | none => none
      | some p =>
          match extractMillerBody? (RenInj.millerProjRen P p) t with
          | none => none
          | some b =>
              match acc i with
              | none => some (updatePartial acc i b)
              | some _ => none

def matchMillerArgs? {M : List (MetaArity S)} {Γ : Ctx S} :
    {as : List (List S.Srt × S.Srt)} → {Ξ Δ : Ctx S} → CtxPartition S Ξ Γ Δ →
    Args (withMetas S M) as Ξ → Args S as Δ → PartialAssign S M Γ →
    Option (PartialAssign S M Γ)
  | _, _, _, _, .nil, .nil, acc => some acc
  | _, _, _, P, .cons (bs := bs) patHd patTl, .cons tHd tTl, acc =>
      match matchMillerPattern? (P.lift bs) patHd tHd acc with
      | none => none
      | some acc' => matchMillerArgs? P patTl tTl acc'
end

mutual
theorem matchMillerPattern?_sound {M : List (MetaArity S)} {Γ : Ctx S} :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (P : CtxPartition S Ξ Γ Δ)
      (pat : Term (withMetas S M) Ξ s) (t : Term S Δ s)
      (acc pa : PartialAssign S M Γ),
      matchMillerPattern? P pat t acc = some pa →
      (∀ i b, acc i = some b → pa i = some b) ∧
      (∀ i, (pa i).isSome = true ↔ (acc i).isSome = true ∨ 0 < metaCount i pat) ∧
      (∀ body : ContextualAssignment S M Γ, PartialExtends body pa →
        ContextualAssignment.instantiate body P.ambientSub P.localSub pat = t)
  | _, _, s, P, .var x, .var z, acc, pa, h => by
      simp only [matchMillerPattern?] at h
      split_ifs at h with hEq
      have hpa := Option.some.inj h
      subst hpa
      refine ⟨fun _ _ ha => ha, fun i => by simp [metaCount], ?_⟩
      intro body _
      simp [ContextualAssignment.instantiate, CtxPartition.localSub, hEq]
  | _, _, _, _, .var _, .op _ _, _, _, h => by cases h
  | _, _, _, _, .op (.inl _) _, .var _, _, _, h => by cases h
  | _, _, _, P, .op (.inl f) patArgs, .op g tArgs, acc, pa, h => by
      simp only [matchMillerPattern?] at h
      split_ifs at h with hfg
      subst hfg
      obtain ⟨hMono, hDom, hInst⟩ := matchMillerArgs?_sound P patArgs tArgs acc pa h
      refine ⟨hMono, hDom, ?_⟩
      intro body hExt
      simp only [ContextualAssignment.instantiate]
      exact congrArg (Term.op f) (hInst body hExt)
  | _, _, _, P, .op (.inr (.mk j)) spineArgs, t, acc, pa, h => by
      simp only [matchMillerPattern?] at h
      cases hSp : extractSpine? spineArgs with
      | none => simp [hSp] at h
      | some p =>
          simp only [hSp] at h
          cases hExt : extractMillerBody? (RenInj.millerProjRen P p) t with
          | none => simp [hExt] at h
          | some b =>
              simp only [hExt] at h
              cases hAcc : acc j with
              | some _ => simp [hAcc] at h
              | none =>
                  simp only [hAcc] at h
                  have hpa := Option.some.inj h
                  subst hpa
                  have hSpec := extractSpine?_sound hSp
                  have hZero : ∀ i, metaCountArgs i spineArgs = 0 :=
                    fun i => metaCountArgs_zero_of_varSpine i spineArgs p.toFun hSpec
                  refine ⟨?_, ?_, ?_⟩
                  · intro i bi hai
                    unfold updatePartial
                    split_ifs with hij
                    · subst hij; rw [hAcc] at hai; cases hai
                    · exact hai
                  · intro i
                    simp only [updatePartial, metaCount, hZero, Nat.add_zero]
                    by_cases hij : i = j
                    · subst hij; simp
                    · have hji : j ≠ i := fun h => hij h.symm
                      simp [hij, hji]
                  · intro body hExtBody
                    rw [millerProj_instantiate_eq_rename P body j spineArgs p hSpec]
                    have hBj : body j = b := hExtBody j b (by simp [updatePartial])
                    rw [hBj]
                    exact rename_of_extractMillerBody?_some (RenInj.millerProjRen P p) hExt

theorem matchMillerArgs?_sound {M : List (MetaArity S)} {Γ : Ctx S} :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
      (pats : Args (withMetas S M) as Ξ) (ts : Args S as Δ)
      (acc pa : PartialAssign S M Γ),
      matchMillerArgs? P pats ts acc = some pa →
      (∀ i b, acc i = some b → pa i = some b) ∧
      (∀ i, (pa i).isSome = true ↔ (acc i).isSome = true ∨ 0 < metaCountArgs i pats) ∧
      (∀ body : ContextualAssignment S M Γ, PartialExtends body pa →
        ContextualAssignment.instantiateArgs body P.ambientSub P.localSub pats = ts)
  | _, _, _, _, .nil, .nil, acc, pa, h => by
      have hpa := Option.some.inj h
      subst hpa
      exact ⟨fun _ _ ha => ha, fun i => by simp [metaCountArgs], fun _ _ => rfl⟩
  | _, _, _, P, .cons (bs := bs) patHd patTl, .cons tHd tTl, acc, pa, h => by
      simp only [matchMillerArgs?] at h
      cases hHd : matchMillerPattern? (P.lift bs) patHd tHd acc with
      | none => rw [hHd] at h; cases h
      | some acc' =>
          rw [hHd] at h
          obtain ⟨hMono1, hDom1, hInst1⟩ := matchMillerPattern?_sound (P.lift bs) patHd tHd acc acc' hHd
          obtain ⟨hMono2, hDom2, hInst2⟩ := matchMillerArgs?_sound P patTl tTl acc' pa h
          refine ⟨fun i b ha => hMono2 i b (hMono1 i b ha), ?_, ?_⟩
          · intro i
            rw [hDom2 i, hDom1 i]
            simp only [metaCountArgs]
            constructor
            · rintro ((ha | h1) | h2)
              · exact .inl ha
              · exact .inr (by omega)
              · exact .inr (by omega)
            · rintro (ha | hSum)
              · exact .inl (.inl ha)
              · by_cases h1 : 0 < metaCount i patHd
                · exact .inl (.inr h1)
                · exact .inr (by omega)
          · intro body hExtPa
            have hExtAcc' : PartialExtends body acc' :=
              fun i b ha' => hExtPa i b (hMono2 i b ha')
            simp only [ContextualAssignment.instantiateArgs]
            apply congrArg₂ Args.cons
            · rw [P.weakenSub_ambientSub bs, P.liftSub_localSub bs]
              exact hInst1 body hExtAcc'
            · exact hInst2 body hExtPa
end

mutual
theorem matchMillerPattern?_complete {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (P : CtxPartition S Ξ Γ Δ)
      (pat : Term (withMetas S M) Ξ s) (acc : PartialAssign S M Γ),
      IsMillerPattern pat →
      IsLinearTerm pat →
      (∀ i, 0 < metaCount i pat → acc i = none) →
      PartialExtends body acc →
      ∃ pa : PartialAssign S M Γ,
        matchMillerPattern? P pat
          (ContextualAssignment.instantiate body P.ambientSub P.localSub pat) acc = some pa ∧
        PartialExtends body pa
  | _, _, _, P, .var x, acc, _, _, _, hExt => by
      refine ⟨acc, ?_, hExt⟩
      simp [matchMillerPattern?, ContextualAssignment.instantiate, CtxPartition.localSub]
  | _, _, _, P, .op (.inl f) patArgs, acc, hPat, hLin, hDisj, hExt => by
      obtain ⟨pa, hMatch, hExtPa⟩ :=
        matchMillerArgs?_complete body P patArgs acc hPat hLin hDisj hExt
      refine ⟨pa, ?_, hExtPa⟩
      simp [matchMillerPattern?, ContextualAssignment.instantiate, hMatch]
  | _, _, _, P, .op (.inr (.mk j)) spineArgs, acc, hPat, _, hDisj, hExt => by
      obtain ⟨p, hp⟩ := hPat
      obtain ⟨p', hSp, hFunEq⟩ := extractSpine?_complete p hp
      have hSpec' : ∀ s v, argsToSub spineArgs s v = Term.var (S := withMetas S M) (p'.toFun s v) :=
        extractSpine?_sound hSp
      have hInstEq := millerProj_instantiate_eq_rename P body j spineArgs p' hSpec'
      have hAccNone : acc j = none := by
        apply hDisj j
        simp [metaCount]
      refine ⟨updatePartial acc j (body j), ?_, ?_⟩
      · rw [hInstEq]
        simp only [matchMillerPattern?, hSp, extractMillerBody?_rename, hAccNone]
      · intro i b hUp
        unfold updatePartial at hUp
        split_ifs at hUp with hij
        · subst hij
          exact Option.some.inj hUp
        · exact hExt i b hUp

theorem matchMillerArgs?_complete {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Δ : Ctx S} (P : CtxPartition S Ξ Γ Δ)
      (pats : Args (withMetas S M) as Ξ) (acc : PartialAssign S M Γ),
      IsMillerPatternArgs pats →
      IsLinearArgs pats →
      (∀ i, 0 < metaCountArgs i pats → acc i = none) →
      PartialExtends body acc →
      ∃ pa : PartialAssign S M Γ,
        matchMillerArgs? P pats
          (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub pats) acc = some pa ∧
        PartialExtends body pa
  | _, _, _, _, .nil, acc, _, _, _, hExt => ⟨acc, rfl, hExt⟩
  | _, _, _, P, .cons (bs := bs) patHd patTl, acc, hPatArgs, hLin, hDisj, hExt => by
      simp only [IsMillerPatternArgs] at hPatArgs
      rcases hPatArgs with ⟨hPatHd, hPatTl⟩
      have hDisjHd : ∀ i, 0 < metaCount i patHd → acc i = none := fun i h =>
        hDisj i (by simp only [metaCountArgs]; omega)
      obtain ⟨acc', hMatchHd, hExtAcc'⟩ :=
        matchMillerPattern?_complete body (P.lift bs) patHd acc hPatHd
          (isLinear_cons_hd hLin) hDisjHd hExt
      have hDomAcc' := (matchMillerPattern?_sound (P.lift bs) patHd _ acc acc' hMatchHd).2.1
      have hDisjTl : ∀ i, 0 < metaCountArgs i patTl → acc' i = none := by
        intro i hTlPos
        cases hVal : acc' i with
        | none => rfl
        | some b =>
            have hSome : (acc' i).isSome = true := by simp [hVal]
            rcases (hDomAcc' i).mp hSome with hAccSome | hHdPos
            · have hAccNone : acc i = none := hDisj i (by simp only [metaCountArgs]; omega)
              rw [hAccNone] at hAccSome; cases hAccSome
            · have hLinI := hLin i
              simp only [metaCountArgs] at hLinI
              omega
      obtain ⟨pa, hMatchTl, hExtPa⟩ :=
        matchMillerArgs?_complete body P patTl acc' hPatTl (isLinear_cons_tl hLin) hDisjTl hExtAcc'
      refine ⟨pa, ?_, hExtPa⟩
      simp only [ContextualAssignment.instantiateArgs, matchMillerArgs?]
      rw [P.weakenSub_ambientSub bs, P.liftSub_localSub bs, hMatchHd]
      exact hMatchTl
end

/-- **Soundness, Completeness, Uniqueness & Decidability of Arbitrary-Depth Left-Linear
Miller Pattern Matching (`matchMillerPattern_iff`)**:
For any left-linear `IsMillerPattern` `lhs` (arbitrary nesting depth, arbitrary projections
and permutations), computable matching `matchMillerPattern?` is exact:
1. If it returns `some pa`, then `pa` records a unique body for every occurring metavariable
   and every extension `body` of `pa` satisfies `instAt body lhs = t`;
2. Conversely, if `instAt body lhs = t` for any `body`, then `matchMillerPattern?` returns
   `some pa` with `pa i = some (body i)` for every occurring metavariable `i`;
3. When every unused metavariable sort is inhabited (in particular whenever all metavariables
   occur in `lhs`), `(matchMillerPattern? ...).isSome ↔ ∃ body, instAt body lhs = t`. -/
theorem matchMillerPattern_iff {M : List (MetaArity S)} {Ξ Γ : Ctx S} {s : S.Srt}
    (lhs : Term (withMetas S M) Ξ s) (hPat : IsMillerPattern lhs) (hLin : IsLinearTerm lhs)
    (t : Term S (Ξ ++ Γ) s)
    (hInhab : ∀ i : Fin M.length, metaCount i lhs = 0 →
      Nonempty (Term S ((M.get i).1 ++ Γ) (M.get i).2)) :
    (matchMillerPattern? (CtxPartition.std Ξ Γ) lhs t emptyPartial).isSome = true ↔
      ∃ body : ContextualAssignment S M Γ, instAt body lhs = t := by
  constructor
  · intro hSome
    cases hMatch : matchMillerPattern? (CtxPartition.std Ξ Γ) lhs t emptyPartial with
    | none => rw [hMatch] at hSome; cases hSome
    | some pa =>
        obtain ⟨_, hDom, hInst⟩ :=
          matchMillerPattern?_sound (CtxPartition.std Ξ Γ) lhs t emptyPartial pa hMatch
        have hChoice : ∀ i : Fin M.length,
            ∃ b : Term S ((M.get i).1 ++ Γ) (M.get i).2,
              ∀ b', pa i = some b' → b = b' := by
          intro i
          cases hpi : pa i with
          | some b => exact ⟨b, fun _ hb => Option.some.inj hb⟩
          | none =>
              have hZero : metaCount i lhs = 0 := by
                by_contra hne
                have hPos : 0 < metaCount i lhs := Nat.pos_of_ne_zero hne
                have hS := (hDom i).mpr (.inr hPos)
                rw [hpi] at hS
                cases hS
              obtain ⟨b⟩ := hInhab i hZero
              exact ⟨b, fun _ hb => nomatch hb⟩
        obtain ⟨body, hBody⟩ := fin_choice_prop hChoice
        exact ⟨body, hInst body (fun i b hb => hBody i b hb)⟩
  · rintro ⟨body, rfl⟩
    obtain ⟨pa, hMatch, _⟩ :=
      matchMillerPattern?_complete body (CtxPartition.std Ξ Γ) lhs emptyPartial
        hPat hLin (fun _ _ => rfl) (fun _ _ h => nomatch h)
    change (matchMillerPattern? (CtxPartition.std Ξ Γ) lhs
      (ContextualAssignment.instantiate body (CtxPartition.std Ξ Γ).ambientSub
        (CtxPartition.std Ξ Γ).localSub lhs) emptyPartial).isSome = true
    rw [hMatch]
    rfl

theorem matchMillerPattern_extracts_exact {M : List (MetaArity S)} {Ξ Γ : Ctx S} {s : S.Srt}
    (lhs : Term (withMetas S M) Ξ s) (hPat : IsMillerPattern lhs) (hLin : IsLinearTerm lhs)
    (body : ContextualAssignment S M Γ) :
    ∃ pa : PartialAssign S M Γ,
      matchMillerPattern? (CtxPartition.std Ξ Γ) lhs (instAt body lhs) emptyPartial = some pa ∧
      (∀ i : Fin M.length, 0 < metaCount i lhs → pa i = some (body i)) := by
  obtain ⟨pa, hMatch, hExt⟩ :=
    matchMillerPattern?_complete body (CtxPartition.std Ξ Γ) lhs emptyPartial
      hPat hLin (fun _ _ => rfl) (fun _ _ h => nomatch h)
  have hDom := (matchMillerPattern?_sound (CtxPartition.std Ξ Γ) lhs _ emptyPartial pa hMatch).2.1
  refine ⟨pa, hMatch, fun i hi => ?_⟩
  have hSome : (pa i).isSome = true := (hDom i).mpr (.inr hi)
  cases hpi : pa i with
  | none => rw [hpi] at hSome; cases hSome
  | some b => exact congrArg some (hExt i b hpi).symm

end ComputableMatcher

end RenInjCore

/-! ### Hard Boundary Negative Control: Non-Miller Application Lacks Unique MGU -/

namespace NonMillerBoundary

inductive NonMillerOp : Type where
  | a : NonMillerOp
  | f : NonMillerOp
  deriving DecidableEq

/-- Minimal single-sorted signature with constant `a : Tm` and binary `f : Tm → Tm → Tm`. -/
abbrev NonMillerSig : Signature where
  Srt := Unit
  Op := fun _ => NonMillerOp
  arity := fun
    | .a => []
    | .f => [([], ()), ([], ())]

/-- Single unary metavariable `M[x]`. -/
abbrev NonMillerMetas : List (MetaArity NonMillerSig) := [([()], ())]

/-- The unique metavariable index `0 : Fin 1`. -/
abbrev nmIdx : Fin NonMillerMetas.length := ⟨0, Nat.zero_lt_one⟩

/-- Non-Miller argument spine `[a]`. -/
def nonMillerSpine :
    Args (withMetas NonMillerSig NonMillerMetas)
      ((NonMillerMetas.get nmIdx).1.map fun b => ([], b)) [] :=
  Args.cons (S := withMetas NonMillerSig NonMillerMetas) (bs := []) (s := ())
    (Term.op (S := withMetas NonMillerSig NonMillerMetas) (s := ()) (Sum.inl NonMillerOp.a) .nil)
    .nil

/-- Non-Miller pattern `M[a]` (applies `M` to the constant `a`, not a bound variable). -/
def nonMillerPat : Term (withMetas NonMillerSig NonMillerMetas) [] () :=
  Term.op (S := withMetas NonMillerSig NonMillerMetas)
    (Sum.inr (MetaOp.mk nmIdx)) nonMillerSpine

/-- Target ground term `f(a, a)`. -/
def targetFAA : Term NonMillerSig [] () :=
  .op .f (.cons (.op .a .nil) (.cons (.op .a .nil) .nil))

/-- The four distinct solutions for `M` in `M[a] = f(a, a)`:
`b₁ = λx. f(a, a)`, `b₂ = λx. f(x, a)`, `b₃ = λx. f(a, x)`, `b₄ = λx. f(x, x)`. -/
def b₁ : Term NonMillerSig [()] () :=
  .op .f (.cons (.op .a .nil) (.cons (.op .a .nil) .nil))

def b₂ : Term NonMillerSig [()] () :=
  .op .f (.cons (.var .zero) (.cons (.op .a .nil) .nil))

def b₃ : Term NonMillerSig [()] () :=
  .op .f (.cons (.op .a .nil) (.cons (.var .zero) .nil))

def b₄ : Term NonMillerSig [()] () :=
  .op .f (.cons (.var .zero) (.cons (.var .zero) .nil))

def assignOf (b : Term NonMillerSig [()] ()) : ContextualAssignment NonMillerSig NonMillerMetas []
  | ⟨0, _⟩ => b

/-- The argument spine `[a]` of `M[a]` is NOT an injective Miller spine. -/
theorem nonMiller_spine_not_miller :
    ¬ IsInjMillerSpine (S := NonMillerSig) (M := NonMillerMetas) (deps := [()]) (Ξ := [])
        (Args.cons (bs := [])
          (Term.op (S := withMetas NonMillerSig NonMillerMetas) (Sum.inl NonMillerOp.a) .nil) .nil) := by
  rintro ⟨p, _⟩
  exact nomatch (p.toFun () .zero)

private def subA : Sub NonMillerSig [()] []
  | _, .zero => Term.op (S := NonMillerSig) NonMillerOp.a .nil

private theorem sub_a_eq_a_iff (u : Term NonMillerSig [()] ()) :
    Mettapedia.OSLF.Binding.bind subA u = Term.op (S := NonMillerSig) NonMillerOp.a .nil ↔
      u = Term.op (S := NonMillerSig) NonMillerOp.a .nil ∨ u = .var .zero := by
  cases u with
  | var v =>
      cases v with
      | zero => simp [Mettapedia.OSLF.Binding.bind, subA]
      | succ w => exact nomatch w
  | op o args =>
      cases o with
      | a =>
          cases args with
          | nil => simp [Mettapedia.OSLF.Binding.bind, bindArgs]
      | f =>
          simp only [Mettapedia.OSLF.Binding.bind]
          constructor
          · intro h; cases h
          · rintro (h | h) <;> cases h

/-- Exact characterization: `b₁, b₂, b₃, b₄` are the EXACT four solutions to `M[a] = f(a, a)`. -/
theorem nonMiller_exact_four_solutions (body : ContextualAssignment NonMillerSig NonMillerMetas []) :
    instClosed body nonMillerPat = targetFAA ↔
      body nmIdx = b₁ ∨ body nmIdx = b₂ ∨
      body nmIdx = b₃ ∨ body nmIdx = b₄ := by
  have hSubEq :
      ContextualAssignment.joinSub (S := NonMillerSig)
        (dependencies := (NonMillerMetas.get nmIdx).1) (Γ := []) (Δ := [])
        (argsToSub (S := NonMillerSig) (bs := (NonMillerMetas.get nmIdx).1)
          (ContextualAssignment.instantiateArgs body idSub emptySub nonMillerSpine))
        idSub = subA := by
    funext s v
    cases v with
    | zero => rfl
    | succ w => exact nomatch w
  have hInstEq : instClosed body nonMillerPat =
      Mettapedia.OSLF.Binding.bind subA (body nmIdx) := by
    change Mettapedia.OSLF.Binding.bind
      (ContextualAssignment.joinSub (S := NonMillerSig)
        (dependencies := (NonMillerMetas.get nmIdx).1) (Γ := []) (Δ := [])
        (argsToSub (S := NonMillerSig) (bs := (NonMillerMetas.get nmIdx).1)
          (ContextualAssignment.instantiateArgs body idSub emptySub nonMillerSpine))
        idSub) (body nmIdx) = _
    rw [hSubEq]
  rw [hInstEq]
  constructor
  · intro hBind
    cases hb : body nmIdx with
    | var v =>
        cases v with
        | zero => rw [hb] at hBind; cases hBind
        | succ w => exact nomatch w
    | op o args =>
        cases o with
        | a =>
            cases args with
            | nil => rw [hb] at hBind; cases hBind
        | f =>
            match args with
            | .cons u₁ (.cons u₂ .nil) =>
                rw [hb] at hBind
                simp only [Mettapedia.OSLF.Binding.bind, bindArgs, targetFAA] at hBind
                have hp := Args.cons.inj (eq_of_heq (Term.op.inj hBind).2)
                have hp2 := Args.cons.inj hp.2
                have h1 := (sub_a_eq_a_iff u₁).mp hp.1
                have h2 := (sub_a_eq_a_iff u₂).mp hp2.1
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · exact .inl rfl
                · exact .inr (.inr (.inl rfl))
                · exact .inr (.inl rfl)
                · exact .inr (.inr (.inr rfl))
  · rintro (h | h | h | h)
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; rfl

/-- **Hard Boundary Negative Control (`nonMiller_four_incomparable_unifiers`)**:
Matching the non-Miller pattern `M[a]` against `f(a, a)` has **4 pairwise-unequal
solutions** (`b₁, b₂, b₃, b₄`), proving non-Miller slots lack unique matching. -/
theorem nonMiller_four_incomparable_unifiers :
    instClosed (assignOf b₁) nonMillerPat = targetFAA ∧
    instClosed (assignOf b₂) nonMillerPat = targetFAA ∧
    instClosed (assignOf b₃) nonMillerPat = targetFAA ∧
    instClosed (assignOf b₄) nonMillerPat = targetFAA ∧
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;> cases h

/-- Even stronger: there exists NO schema pattern `u : Term (withMetas NonMillerSig M') [()] ()`
whose set of closed instances is precisely `{b₁, b₂, b₃, b₄}` (no single MGU exists!). -/
theorem nonMiller_no_mgu :
    ¬ ∃ (M' : List (MetaArity NonMillerSig)) (u : Term (withMetas NonMillerSig M') [()] ()),
      (∀ σ : (i : Fin M'.length) → Term NonMillerSig (M'.get i).1 (M'.get i).2,
        instClosed (assignOf (Mettapedia.OSLF.Binding.instantiate σ u)) nonMillerPat = targetFAA) ∧
      (∃ σ₁, Mettapedia.OSLF.Binding.instantiate σ₁ u = b₁) ∧
      (∃ σ₂, Mettapedia.OSLF.Binding.instantiate σ₂ u = b₂) := by
  rintro ⟨M', u, hSound, ⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩⟩
  match u with
  | .var _ => cases hσ₁
  | .op (.inr (.mk j)) args =>
      let σA : (i : Fin M'.length) → Term NonMillerSig (M'.get i).1 (M'.get i).2 :=
        fun _ => .op .a .nil
      have hSol := (nonMiller_exact_four_solutions
        (assignOf (Mettapedia.OSLF.Binding.instantiate σA (.op (.inr (.mk j)) args)))).mp (hSound σA)
      simp only [assignOf, Mettapedia.OSLF.Binding.instantiate, σA,
        Mettapedia.OSLF.Binding.bind, bindArgs, b₁, b₂, b₃, b₄] at hSol
      rcases hSol with h | h | h | h <;> cases h
  | .op (.inl .a) .nil => cases hσ₁
  | .op (.inl .f) (.cons u₁ (.cons u₂ .nil)) =>
      simp only [Mettapedia.OSLF.Binding.instantiate, Mettapedia.OSLF.Binding.instantiateArgs,
        b₁, b₂] at hσ₁ hσ₂
      have h1a := (Args.cons.inj (eq_of_heq (Term.op.inj hσ₁).2)).1
      have h2x := (Args.cons.inj (eq_of_heq (Term.op.inj hσ₂).2)).1
      match u₁ with
      | .var _ => cases h1a
      | .op (.inl .a) .nil => cases h2x
      | .op (.inl .f) _ => cases h1a
      | .op (.inr (.mk j₁)) args₁ =>
          let σF : (i : Fin M'.length) → Term NonMillerSig (M'.get i).1 (M'.get i).2 :=
            fun _ => .op .f (.cons (.op .a .nil) (.cons (.op .a .nil) .nil))
          have hSol := (nonMiller_exact_four_solutions
            (assignOf (Mettapedia.OSLF.Binding.instantiate σF
              (.op (.inl .f) (.cons (.op (.inr (.mk j₁)) args₁) (.cons u₂ .nil)))))).mp
            (hSound σF)
          simp only [assignOf, Mettapedia.OSLF.Binding.instantiate,
            Mettapedia.OSLF.Binding.instantiateArgs, σF, Mettapedia.OSLF.Binding.bind, bindArgs,
            b₁, b₂, b₃, b₄] at hSol
          rcases hSol with h | h | h | h <;> cases h

end NonMillerBoundary

end MillerSpines

/-! ## Section 2: The Finiteness Dichotomy — Church-Frame Algebra & Strictly Finite HO Compilation -/

namespace ChurchFrameFiniteHO

open MillerSpines

/-! ### Part 2A: Pure Higher-Order `λ` + `@apply` Church-Frame Environment Algebra -/

namespace HOTermAlgebra

/-- Minimal intrinsically-scoped higher-order term algebra with native `λ`-binders
and `@apply` (`app`), parameterized by an arbitrary constant type `Const`. -/
inductive HOTerm (Const : Type) : ℕ → Type where
  | var {n : ℕ} : Fin n → HOTerm Const n
  | sentinel {n : ℕ} : HOTerm Const n
  | const {n : ℕ} : Const → HOTerm Const n
  | lam {n : ℕ} : HOTerm Const (n + 1) → HOTerm Const n
  | app {n : ℕ} : HOTerm Const n → HOTerm Const n → HOTerm Const n

section SubstAlgebra

variable {Const : Type}

/-- Lift a de Bruijn renaming under one `λ`-binder. -/
def hoLiftRen {n m : ℕ} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

/-- Action of a renaming on `HOTerm`. -/
def hoRename {n m : ℕ} (ρ : Fin n → Fin m) : HOTerm Const n → HOTerm Const m
  | .var i => .var (ρ i)
  | .sentinel => .sentinel
  | .const c => .const c
  | .lam b => .lam (hoRename (hoLiftRen ρ) b)
  | .app f a => .app (hoRename ρ f) (hoRename ρ a)

/-- Weakening by one binder. -/
def hoWeaken {n : ℕ} (t : HOTerm Const n) : HOTerm Const (n + 1) :=
  hoRename Fin.succ t

/-- Lift a substitution under one `λ`-binder. -/
def hoLiftSub {n m : ℕ} (σ : Fin n → HOTerm Const m) : Fin (n + 1) → HOTerm Const (m + 1) :=
  Fin.cases (.var 0) (fun i => hoWeaken (σ i))

/-- Parallel capture-avoiding substitution on `HOTerm`. -/
def hoSub {n m : ℕ} (σ : Fin n → HOTerm Const m) : HOTerm Const n → HOTerm Const m
  | .var i => σ i
  | .sentinel => .sentinel
  | .const c => .const c
  | .lam b => .lam (hoSub (hoLiftSub σ) b)
  | .app f a => .app (hoSub σ f) (hoSub σ a)

/-- Single-variable β-substitution sending index `0` to `arg` and shifting others down. -/
def hoExtend {n : ℕ} (arg : HOTerm Const n) : Fin (n + 1) → HOTerm Const n :=
  Fin.cases arg HOTerm.var

/-- Instantiate the top bound variable of `body` with `arg` (`@apply` β-reduct). -/
def hoInst {n : ℕ} (body : HOTerm Const (n + 1)) (arg : HOTerm Const n) : HOTerm Const n :=
  hoSub (hoExtend arg) body

theorem hoLiftRen_id {n : ℕ} : hoLiftRen (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem hoRename_id {n : ℕ} : ∀ (t : HOTerm Const n), hoRename id t = t
  | .var _ => rfl
  | .sentinel => rfl
  | .const _ => rfl
  | .lam b => by simp only [hoRename, hoLiftRen_id, hoRename_id b]
  | .app f a => by simp only [hoRename, hoRename_id f, hoRename_id a]

theorem hoLiftRen_comp {n m k : ℕ} (ρ : Fin n → Fin m) (ρ' : Fin m → Fin k) :
    hoLiftRen (ρ' ∘ ρ) = hoLiftRen ρ' ∘ hoLiftRen ρ := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem hoRename_comp {n m k : ℕ} (ρ : Fin n → Fin m) (ρ' : Fin m → Fin k) :
    ∀ (t : HOTerm Const n), hoRename ρ' (hoRename ρ t) = hoRename (ρ' ∘ ρ) t
  | .var _ => rfl
  | .sentinel => rfl
  | .const _ => rfl
  | .lam b => by simp only [hoRename, hoRename_comp, hoLiftRen_comp]
  | .app f a => by simp only [hoRename, hoRename_comp ρ ρ' f, hoRename_comp ρ ρ' a]

theorem hoLiftSub_var {n : ℕ} :
    hoLiftSub (HOTerm.var : Fin n → HOTerm Const n) = HOTerm.var := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem hoSub_id {n : ℕ} : ∀ (t : HOTerm Const n), hoSub HOTerm.var t = t
  | .var _ => rfl
  | .sentinel => rfl
  | .const _ => rfl
  | .lam b => by simp only [hoSub, hoLiftSub_var, hoSub_id b]
  | .app f a => by simp only [hoSub, hoSub_id f, hoSub_id a]

theorem hoLiftSub_liftRen {n m k : ℕ} (ρ : Fin n → Fin m) (σ : Fin m → HOTerm Const k) :
    (fun i => hoLiftSub σ (hoLiftRen ρ i)) = hoLiftSub (fun i => σ (ρ i)) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem hoSub_rename {n m k : ℕ} (ρ : Fin n → Fin m) (σ : Fin m → HOTerm Const k) :
    ∀ (t : HOTerm Const n), hoSub σ (hoRename ρ t) = hoSub (fun i => σ (ρ i)) t
  | .var _ => rfl
  | .sentinel => rfl
  | .const _ => rfl
  | .lam b => by simp only [hoRename, hoSub, hoSub_rename, hoLiftSub_liftRen]
  | .app f a => by simp only [hoRename, hoSub, hoSub_rename ρ σ f, hoSub_rename ρ σ a]

theorem hoInst_weaken {n : ℕ} (u arg : HOTerm Const n) :
    hoInst (hoWeaken u) arg = u := by
  simp only [hoInst, hoWeaken, hoSub_rename]
  have hId : (fun i : Fin n => hoExtend arg i.succ) = HOTerm.var := by
    funext i; rfl
  rw [hId, hoSub_id]

theorem hoSub_hoExtend_weaken2 {n : ℕ} (u arg : HOTerm Const n) :
    hoSub (hoLiftSub (hoExtend arg)) (hoWeaken (hoWeaken u)) = hoWeaken u := by
  simp only [hoWeaken, hoSub_rename]
  have hFun : (fun i : Fin n => hoLiftSub (hoExtend arg) i.succ.succ) =
      fun i => hoRename Fin.succ (HOTerm.var i) := by
    funext i; rfl
  rw [hFun]
  have hRen : ∀ {a b : ℕ} (ρ : Fin a → Fin b) (t : HOTerm Const a),
      hoSub (fun i => HOTerm.var (ρ i)) t = hoRename ρ t := by
    intro a b ρ t
    induction t generalizing b with
    | var _ => rfl
    | sentinel => rfl
    | const _ => rfl
    | lam body ih =>
        simp only [hoSub, hoRename]
        congr 1
        have hLift : hoLiftSub (fun i => HOTerm.var (Const := Const) (ρ i)) =
            fun i => HOTerm.var (hoLiftRen ρ i) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [hLift]
        exact ih (hoLiftRen ρ)
    | app f x ihf ihx =>
        simp only [hoSub, hoRename, ihf ρ, ihx ρ]
  exact hRen Fin.succ u

/-! #### Full β-Reduction and β-Conversion on `HOTerm` -/

/-- One-step β-reduction on `HOTerm`. -/
inductive BetaStep : {n : ℕ} → HOTerm Const n → HOTerm Const n → Prop where
  | beta {n : ℕ} (body : HOTerm Const (n + 1)) (arg : HOTerm Const n) :
      BetaStep (.app (.lam body) arg) (hoInst body arg)
  | appL {n : ℕ} {f f' a : HOTerm Const n} :
      BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appR {n : ℕ} {f a a' : HOTerm Const n} :
      BetaStep a a' → BetaStep (.app f a) (.app f a')
  | lam {n : ℕ} {b b' : HOTerm Const (n + 1)} :
      BetaStep b b' → BetaStep (.lam b) (.lam b')

/-- Multi-step β-reduction. -/
abbrev BetaSteps {n : ℕ} : HOTerm Const n → HOTerm Const n → Prop :=
  ReflTransGen (BetaStep (Const := Const) (n := n))

/-- Symmetric β-conversion. -/
abbrev BetaConv {n : ℕ} : HOTerm Const n → HOTerm Const n → Prop :=
  EqvGen (BetaStep (Const := Const) (n := n))

theorem betaSteps_appL {n : ℕ} {f f' a : HOTerm Const n} (h : BetaSteps f f') :
    BetaSteps (.app f a) (.app f' a) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.appL step)

theorem betaSteps_appR {n : ℕ} {f a a' : HOTerm Const n} (h : BetaSteps a a') :
    BetaSteps (.app f a) (.app f a') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.appR step)

theorem betaSteps_app {n : ℕ} {f f' a a' : HOTerm Const n}
    (hf : BetaSteps f f') (ha : BetaSteps a a') :
    BetaSteps (.app f a) (.app f' a') :=
  (betaSteps_appL hf).trans (betaSteps_appR ha)

theorem betaSteps_lam {n : ℕ} {b b' : HOTerm Const (n + 1)} (h : BetaSteps b b') :
    BetaSteps (.lam b) (.lam b') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (.lam step)

/-! #### Church-Frame Environment Combinators and Exact Algebraic Laws -/

/-- Sentinel returned when projecting past the empty closed frame. -/
def boundSentinel {n : ℕ} : HOTerm Const n := .sentinel

/-- Empty closed Church frame: `λpick. λotherwise. otherwise`. -/
def frameClosed {n : ℕ} : HOTerm Const n :=
  .lam (.lam (.var 0))

/-- Extend a Church frame `e` by binding `x`: `λpick. λotherwise. pick e x`. -/
def framePair {n : ℕ} (e x : HOTerm Const n) : HOTerm Const n :=
  .lam (.lam (.app (.app (.var 1) (hoWeaken (hoWeaken e))) (hoWeaken (hoWeaken x))))

/-- Pop one frame layer: `env (λe. λx. e) frameClosed`. -/
def frameParent {n : ℕ} (env : HOTerm Const n) : HOTerm Const n :=
  .app (.app env (.lam (.lam (.var 1)))) frameClosed

/-- Read the innermost bound variable: `env (λe. λx. x) boundSentinel`. -/
def frameVar {n : ℕ} (env : HOTerm Const n) : HOTerm Const n :=
  .app (.app env (.lam (.lam (.var 0)))) boundSentinel

/-- Apply `frameParent` `k` times from the inside out: `frameParent^[k] env`. -/
def frameParentN {n : ℕ} : ℕ → HOTerm Const n → HOTerm Const n
  | 0, env => env
  | k + 1, env => frameParentN k (frameParent env)

/-- Project the `i`-th variable from a packaged Church-frame environment. -/
def frameProj {n : ℕ} (i : ℕ) (env : HOTerm Const n) : HOTerm Const n :=
  frameVar (frameParentN i env)

/-- Package an arbitrary depth-`d` binder telescope `[x₀, ..., x_{d-1}]` into a single
Church-frame term (`x₀` innermost). -/
def framePack {n : ℕ} : List (HOTerm Const n) → HOTerm Const n
  | [] => frameClosed
  | x :: rest => framePair (framePack rest) x

theorem betaSteps_frameParent {n : ℕ} {e e' : HOTerm Const n} (h : BetaSteps e e') :
    BetaSteps (frameParent e) (frameParent e') :=
  betaSteps_appL (betaSteps_appL h)

theorem betaSteps_frameVar {n : ℕ} {e e' : HOTerm Const n} (h : BetaSteps e e') :
    BetaSteps (frameVar e) (frameVar e') :=
  betaSteps_appL (betaSteps_appL h)

theorem betaSteps_frameParentN {n : ℕ} : ∀ (k : ℕ) {e e' : HOTerm Const n},
    BetaSteps e e' → BetaSteps (frameParentN k e) (frameParentN k e')
  | 0, _, _, h => h
  | k + 1, _, _, h => betaSteps_frameParentN k (betaSteps_frameParent h)

theorem betaSteps_frameProj {n : ℕ} (i : ℕ) {e e' : HOTerm Const n} (h : BetaSteps e e') :
    BetaSteps (frameProj i e) (frameProj i e') :=
  betaSteps_frameVar (betaSteps_frameParentN i h)

private theorem hoLiftSub_hoExtend_one {n : ℕ} (a : HOTerm Const n) :
    hoLiftSub (hoExtend a) (1 : Fin (n + 2)) = hoWeaken a := rfl

private theorem hoSub_hoExtend_weaken {n : ℕ} (u arg : HOTerm Const n) :
    hoSub (hoExtend arg) (hoWeaken u) = u :=
  hoInst_weaken u arg

/-- **Church-Frame Law 1 (`frameParent_pair`)**:
`frameParent (framePair e x)` β-reduces in 4 exact steps to `e`. -/
theorem frameParent_pair {n : ℕ} (e x : HOTerm Const n) :
    BetaSteps (frameParent (framePair e x)) e := by
  let kFst : HOTerm Const n := .lam (.lam (.var 1))
  have h1 : BetaStep
      (.app (framePair e x) kFst)
      (.lam (.app (.app (hoWeaken kFst) (hoWeaken e)) (hoWeaken x))) := by
    have hb := BetaStep.beta
      (.lam (.app (.app (.var 1) (hoWeaken (hoWeaken e))) (hoWeaken (hoWeaken x)))) kFst
    simpa only [framePair, hoInst, hoSub, hoLiftSub_hoExtend_one, hoSub_hoExtend_weaken2] using hb
  have h2 : BetaStep
      (.app (.lam (.app (.app (hoWeaken kFst) (hoWeaken e)) (hoWeaken x))) frameClosed)
      (.app (.app kFst e) x) := by
    have hb := BetaStep.beta
      (.app (.app (hoWeaken kFst) (hoWeaken e)) (hoWeaken x)) frameClosed
    simpa only [hoInst, hoSub, hoSub_hoExtend_weaken] using hb
  have h3 : BetaStep (.app kFst e) (.lam (hoWeaken e)) := by
    have hb := BetaStep.beta (.lam (.var (Const := Const) (n := n + 2) 1)) e
    simpa only [kFst, hoInst, hoSub, hoLiftSub_hoExtend_one] using hb
  have h4 : BetaStep (.app (.lam (hoWeaken e)) x) e := by
    have hb := BetaStep.beta (hoWeaken e) x
    rwa [hoInst_weaken] at hb
  exact ReflTransGen.head (.appL h1)
    (ReflTransGen.head h2
      (ReflTransGen.head (.appL h3) (ReflTransGen.single h4)))

/-- **Church-Frame Law 2 (`frameVar_pair`)**:
`frameVar (framePair e x)` β-reduces in 4 exact steps to `x`. -/
theorem frameVar_pair {n : ℕ} (e x : HOTerm Const n) :
    BetaSteps (frameVar (framePair e x)) x := by
  let kSnd : HOTerm Const n := .lam (.lam (.var 0))
  have h1 : BetaStep
      (.app (framePair e x) kSnd)
      (.lam (.app (.app (hoWeaken kSnd) (hoWeaken e)) (hoWeaken x))) := by
    have hb := BetaStep.beta
      (.lam (.app (.app (.var 1) (hoWeaken (hoWeaken e))) (hoWeaken (hoWeaken x)))) kSnd
    simpa only [framePair, hoInst, hoSub, hoLiftSub_hoExtend_one, hoSub_hoExtend_weaken2] using hb
  have h2 : BetaStep
      (.app (.lam (.app (.app (hoWeaken kSnd) (hoWeaken e)) (hoWeaken x))) boundSentinel)
      (.app (.app kSnd e) x) := by
    have hb := BetaStep.beta
      (.app (.app (hoWeaken kSnd) (hoWeaken e)) (hoWeaken x)) boundSentinel
    simpa only [hoInst, hoSub, hoSub_hoExtend_weaken] using hb
  have h3 : BetaStep (.app kSnd e) (.lam (.var 0)) := by
    have hb := BetaStep.beta (.lam (.var (Const := Const) (n := n + 2) 0)) e
    simpa only [kSnd, hoInst, hoSub, hoLiftSub, Fin.cases_zero] using hb
  have h4 : BetaStep (.app (.lam (.var 0)) x) x := by
    have hb := BetaStep.beta (.var (Const := Const) (n := n + 1) 0) x
    simpa only [hoInst, hoSub, hoExtend, Fin.cases_zero] using hb
  exact ReflTransGen.head (.appL h1)
    (ReflTransGen.head h2
      (ReflTransGen.head (.appL h3) (ReflTransGen.single h4)))

/-- **Church-Frame Law 3 (`frameParent_closed`)**:
`frameParent frameClosed` β-reduces to `frameClosed` (idempotent at any depth). -/
theorem frameParent_closed {n : ℕ} :
    BetaSteps (frameParent (Const := Const) (n := n) frameClosed) frameClosed := by
  have h1 : BetaStep (Const := Const) (n := n)
      (.app frameClosed (.lam (.lam (.var 1)))) (.lam (.var 0)) := by
    have hb := BetaStep.beta (.lam (.var (Const := Const) (n := n + 2) 0)) (.lam (.lam (.var 1)))
    simpa only [frameClosed, hoInst, hoSub, hoLiftSub, Fin.cases_zero] using hb
  have h2 : BetaStep (Const := Const) (n := n)
      (.app (.lam (.var 0)) frameClosed) frameClosed := by
    have hb := BetaStep.beta (.var (Const := Const) (n := n + 1) 0) (frameClosed (Const := Const) (n := n))
    simpa only [hoInst, hoSub, hoExtend, Fin.cases_zero] using hb
  exact ReflTransGen.head (.appL h1) (ReflTransGen.single h2)

theorem frameParentN_closed {n : ℕ} :
    ∀ k : ℕ, BetaSteps (frameParentN k (frameClosed (Const := Const) (n := n))) frameClosed
  | 0 => .refl
  | k + 1 => (betaSteps_frameParentN k frameParent_closed).trans (frameParentN_closed k)

/-- **Church-Frame Law 4 (`frameVar_closed`)**:
`frameVar frameClosed` β-reduces to `boundSentinel`. -/
theorem frameVar_closed {n : ℕ} :
    BetaSteps (frameVar (Const := Const) (n := n) frameClosed) boundSentinel := by
  have h1 : BetaStep (Const := Const) (n := n)
      (.app frameClosed (.lam (.lam (.var 0)))) (.lam (.var 0)) := by
    have hb := BetaStep.beta (.lam (.var (Const := Const) (n := n + 2) 0)) (.lam (.lam (.var 0)))
    simpa only [frameClosed, hoInst, hoSub, hoLiftSub, Fin.cases_zero] using hb
  have h2 : BetaStep (Const := Const) (n := n)
      (.app (.lam (.var 0)) boundSentinel) boundSentinel := by
    have hb := BetaStep.beta (.var (Const := Const) (n := n + 1) 0) (boundSentinel (Const := Const) (n := n))
    simpa only [hoInst, hoSub, hoExtend, Fin.cases_zero] using hb
  exact ReflTransGen.head (.appL h1) (ReflTransGen.single h2)

/-- **Church-Frame Law 5 (`frameProj_pack_exact`) — Arbitrary-Depth Telescope Packaging**:
For ANY depth `d : ℕ`, ANY binder telescope `xs : List (HOTerm Const n)` of length `d`,
and EVERY index `i : Fin xs.length`, projecting the `i`-th variable via
`frameVar (frameParent^[i] (framePack xs))` β-reduces **exactly** to `xs.get i`. -/
theorem frameProj_pack_exact {n : ℕ} :
    ∀ (xs : List (HOTerm Const n)) (i : Fin xs.length),
      BetaSteps (frameProj i.1 (framePack xs)) (xs.get i)
  | [], i => i.elim0
  | x :: rest, ⟨0, _⟩ => frameVar_pair (framePack rest) x
  | x :: rest, ⟨k + 1, hk⟩ => by
      have hStep : BetaSteps
          (frameProj (k + 1) (framePair (framePack rest) x))
          (frameProj k (framePack rest)) :=
        betaSteps_frameVar (betaSteps_frameParentN k (frameParent_pair (framePack rest) x))
      exact hStep.trans (frameProj_pack_exact rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Out-of-bounds projection past the packaged telescope β-reduces cleanly to `boundSentinel`. -/
theorem frameProj_pack_oob {n : ℕ} :
    ∀ (xs : List (HOTerm Const n)) (i : ℕ), xs.length ≤ i →
      BetaSteps (frameProj i (framePack xs)) boundSentinel
  | [], i, _ => (betaSteps_frameVar (frameParentN_closed i)).trans frameVar_closed
  | x :: rest, 0, h => by simp at h
  | x :: rest, k + 1, h => by
      have hStep : BetaSteps
          (frameProj (k + 1) (framePair (framePack rest) x))
          (frameProj k (framePack rest)) :=
        betaSteps_frameVar (betaSteps_frameParentN k (frameParent_pair (framePack rest) x))
      exact hStep.trans (frameProj_pack_oob rest k (Nat.le_of_succ_le_succ h))

end SubstAlgebra

end HOTermAlgebra

/-! ### Part 2B: Frame-Extended Signature, Cast-Free Packaging, and Strictly Finite HO Compilation -/

section EnvPackaging

variable {S : Signature}

/-- Frame-extended operators adjoining the Church-frame combinators (`fClosed`, `fPair`,
`fParent`, `fVar`) to any many-sorted binding signature `S`. -/
inductive EnvOp (S : Signature) : Option S.Srt → Type where
  | obj {s : S.Srt} : S.Op s → EnvOp S (some s)
  | fVar (s : S.Srt) : EnvOp S (some s)
  | fClosed : EnvOp S none
  | fPair (s : S.Srt) : EnvOp S none
  | fParent : EnvOp S none

/-- Arity function of `envSig S`, marked `abbrev` so `(envSig S).arity o` is
definitionally transparent whenever `o` is refined. -/
abbrev envArity {S : Signature} :
    {r : Option S.Srt} → EnvOp S r → List (List (Option S.Srt) × Option S.Srt)
  | _, .obj o => (S.arity o).map (fun p => (p.1.map some, some p.2))
  | _, .fVar _ => [([], none)]
  | _, .fClosed => []
  | _, .fPair s => [([], none), ([], some s)]
  | _, .fParent => [([], none)]

/-- The Church-frame-extended binding signature: sort `none` is the single frame sort `frm`,
and sort `some s` represents object sort `s : S.Srt`. -/
abbrev envSig (S : Signature) : Signature where
  Srt := Option S.Srt
  Op := EnvOp S
  arity := envArity

instance instDecidableEqEnvOp [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] :
    ∀ (r : Option S.Srt), DecidableEq (EnvOp S r)
  | some _, .obj o₁, .obj o₂ =>
      match decEq o₁ o₂ with
      | isTrue h => isTrue (congrArg EnvOp.obj h)
      | isFalse h => isFalse (fun heq => h (EnvOp.obj.inj heq))
  | some _, .obj _, .fVar _ => isFalse (fun h => nomatch h)
  | some _, .fVar _, .obj _ => isFalse (fun h => nomatch h)
  | some _, .fVar _, .fVar _ => isTrue rfl
  | none, .fClosed, .fClosed => isTrue rfl
  | none, .fClosed, .fPair _ => isFalse (fun h => nomatch h)
  | none, .fClosed, .fParent => isFalse (fun h => nomatch h)
  | none, .fPair _, .fClosed => isFalse (fun h => nomatch h)
  | none, .fPair s₁, .fPair s₂ =>
      match decEq s₁ s₂ with
      | isTrue h => isTrue (congrArg EnvOp.fPair h)
      | isFalse h => isFalse (fun heq => h (EnvOp.fPair.inj heq))
  | none, .fPair _, .fParent => isFalse (fun h => nomatch h)
  | none, .fParent, .fClosed => isFalse (fun h => nomatch h)
  | none, .fParent, .fPair _ => isFalse (fun h => nomatch h)
  | none, .fParent, .fParent => isTrue rfl

/-- De Bruijn depth (0-based position) of a variable in a context. -/
def varDepth {Srt : Type} : {Γ : List Srt} → {s : Srt} → Var Γ s → ℕ
  | _ :: _, _, .zero => 0
  | _ :: _, _, .succ w => varDepth w + 1

theorem varDepth_injective {Srt : Type} :
    ∀ {Γ : List Srt} {s : Srt} {v₁ v₂ : Var Γ s},
      varDepth v₁ = varDepth v₂ → v₁ = v₂
  | _ :: _, _, .zero, .zero, _ => rfl
  | _ :: _, _, .zero, .succ _, h => by simp [varDepth] at h
  | _ :: _, _, .succ _, .zero, h => by simp [varDepth] at h
  | _ :: _, _, .succ v₁, .succ v₂, h =>
      congrArg Var.succ (varDepth_injective (Nat.succ.inj h))

/-- `k`-fold `fParent` application in `envSig S`. -/
def fParentN {Δ : Ctx (envSig S)} :
    ℕ → Term (envSig S) Δ none → Term (envSig S) Δ none
  | 0, e => e
  | k + 1, e => Term.op (S := envSig S) .fParent (.cons (fParentN k e) .nil)

/-- Frame-variable projection `fVar s (fParent^[k] e)` in `envSig S`. -/
def fProj {Δ : Ctx (envSig S)} (s : S.Srt) (k : ℕ)
    (e : Term (envSig S) Δ none) : Term (envSig S) Δ (some s) :=
  Term.op (S := envSig S) (.fVar s) (.cons (fParentN k e) .nil)

theorem fParentN_inner {Δ : Ctx (envSig S)} :
    ∀ (k : ℕ) (e : Term (envSig S) Δ none),
      fParentN (k + 1) e = fParentN k (Term.op (S := envSig S) .fParent (.cons e .nil))
  | 0, _ => rfl
  | k + 1, e => congrArg (fun u => Term.op (S := envSig S) .fParent (.cons u .nil)) (fParentN_inner k e)

theorem fParentN_bind {Δ Δ' : Ctx (envSig S)} (σ : Sub (envSig S) Δ Δ') :
    ∀ (k : ℕ) (e : Term (envSig S) Δ none),
      Mettapedia.OSLF.Binding.bind σ (fParentN k e) =
        fParentN k (Mettapedia.OSLF.Binding.bind σ e)
  | 0, _ => rfl
  | k + 1, e => by
      simp only [fParentN, Mettapedia.OSLF.Binding.bind, bindArgs, liftSub, fParentN_bind σ k e]

theorem fProj_bind {Δ Δ' : Ctx (envSig S)} (σ : Sub (envSig S) Δ Δ') (s : S.Srt) (k : ℕ)
    (e : Term (envSig S) Δ none) :
    Mettapedia.OSLF.Binding.bind σ (fProj s k e) =
      fProj s k (Mettapedia.OSLF.Binding.bind σ e) := by
  simp only [fProj, Mettapedia.OSLF.Binding.bind, bindArgs, liftSub, fParentN_bind]

theorem fParentN_rename {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ') :
    ∀ (k : ℕ) (e : Term (envSig S) Δ none),
      rename ρ (fParentN k e) = fParentN k (rename ρ e)
  | 0, _ => rfl
  | k + 1, e => by
      simp only [fParentN, rename, renameArgs, liftRen, fParentN_rename ρ k e]

theorem fProj_rename {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ') (s : S.Srt) (k : ℕ)
    (e : Term (envSig S) Δ none) :
    rename ρ (fProj s k e) = fProj s k (rename ρ e) := by
  simp only [fProj, rename, renameArgs, liftRen, fParentN_rename]

/-- Lift a packaging environment under a binder prefix `bs`. -/
def liftPackEnv {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)) :
    (bs : Ctx S) → (s : S.Srt) → Var (bs ++ Δ) s →
      Term (envSig S) (bs.map some ++ Δ_env) (some s)
  | [], s, v => env s v
  | _ :: _, _, .zero => Term.var .zero
  | _ :: bs, s, .succ w => weaken (liftPackEnv env bs s w)

mutual
/-- Cast-free signature morphism packaging any open term of `S` into `envSig S`. -/
def packTermWith {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)) :
    {s : S.Srt} → Term S Δ s → Term (envSig S) Δ_env (some s)
  | s, .var v => env s v
  | _, .op o args => Term.op (S := envSig S) (.obj o) (packArgsWith env args)

def packArgsWith {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)) :
    {as : List (List S.Srt × S.Srt)} → Args S as Δ →
      Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) Δ_env
  | _, .nil => .nil
  | _, .cons (bs := bs) hd tl =>
      .cons (packTermWith (liftPackEnv env bs) hd) (packArgsWith env tl)
end

theorem liftPackEnv_bind {Δ : Ctx S} {Δ₁ Δ₂ : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ₁ (some s))
    (σ : Sub (envSig S) Δ₁ Δ₂) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Δ) s),
      Mettapedia.OSLF.Binding.bind (liftSub σ (bs.map some)) (liftPackEnv env bs s v) =
        liftPackEnv (fun r w => Mettapedia.OSLF.Binding.bind σ (env r w)) bs s v
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ w => by
      simp only [liftPackEnv, weaken, bind_rename]
      rw [← liftPackEnv_bind env σ bs s w]
      simp only [rename_bind]
      rfl

mutual
/-- Substitution on `envSig S` commutes directly with `packTermWith`. -/
theorem bind_packTermWith :
    ∀ {Δ : Ctx S} {Δ₁ Δ₂ : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ₁ (some s))
      (σ : Sub (envSig S) Δ₁ Δ₂) {s : S.Srt} (t : Term S Δ s),
      Mettapedia.OSLF.Binding.bind σ (packTermWith env t) =
        packTermWith (fun r w => Mettapedia.OSLF.Binding.bind σ (env r w)) t
  | _, _, _, _, _, _, .var _ => rfl
  | _, _, _, env, σ, _, .op o args => by
      simp only [packTermWith, Mettapedia.OSLF.Binding.bind,
        bindArgs_packArgsWith env σ args]

theorem bindArgs_packArgsWith :
    ∀ {Δ : Ctx S} {Δ₁ Δ₂ : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ₁ (some s))
      (σ : Sub (envSig S) Δ₁ Δ₂) {as : List (List S.Srt × S.Srt)} (args : Args S as Δ),
      bindArgs σ (packArgsWith env args) =
        packArgsWith (fun r w => Mettapedia.OSLF.Binding.bind σ (env r w)) args
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, env, σ, _, .cons (bs := bs) hd tl => by
      simp only [packArgsWith, bindArgs,
        bind_packTermWith (liftPackEnv env bs) (liftSub σ (bs.map some)) hd,
        bindArgs_packArgsWith env σ tl]
      congr 1
      have hFun : (fun r w => Mettapedia.OSLF.Binding.bind (liftSub σ (bs.map some))
          (liftPackEnv env bs r w)) =
          liftPackEnv (fun r w => Mettapedia.OSLF.Binding.bind σ (env r w)) bs := by
        funext r w
        exact liftPackEnv_bind env σ bs r w
      rw [hFun]
end

theorem rename_packTermWith {Δ : Ctx S} {Δ₁ Δ₂ : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ₁ (some s))
    (ρ : Ren (envSig S) Δ₁ Δ₂) {s : S.Srt} (t : Term S Δ s) :
    rename ρ (packTermWith env t) =
      packTermWith (fun r w => rename ρ (env r w)) t := by
  rw [← bind_var_eq_rename, bind_packTermWith]
  congr 1
  funext r w
  rw [bind_var_eq_rename]

theorem liftPackEnv_liftRen {Δ₁ Δ₂ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δ_env (some s))
    (ρ : Ren S Δ₁ Δ₂) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Δ₁) s),
      liftPackEnv env bs s (liftRen ρ bs s v) =
        liftPackEnv (fun r w => env r (ρ r w)) bs s v
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ w => by
      simp only [liftRen, liftPackEnv, liftPackEnv_liftRen env ρ bs s w]

mutual
theorem packTermWith_rename :
    ∀ {Δ₁ Δ₂ : Ctx S} {Δ_env : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δ_env (some s))
      (ρ : Ren S Δ₁ Δ₂) {s : S.Srt} (t : Term S Δ₁ s),
      packTermWith env (rename ρ t) = packTermWith (fun r w => env r (ρ r w)) t
  | _, _, _, _, _, _, .var _ => rfl
  | _, _, _, env, ρ, _, .op o args => by
      simp only [rename, packTermWith, packArgsWith_renameArgs env ρ args]

theorem packArgsWith_renameArgs :
    ∀ {Δ₁ Δ₂ : Ctx S} {Δ_env : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δ_env (some s))
      (ρ : Ren S Δ₁ Δ₂) {as : List (List S.Srt × S.Srt)} (args : Args S as Δ₁),
      packArgsWith env (renameArgs ρ args) = packArgsWith (fun r w => env r (ρ r w)) args
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, env, ρ, _, .cons (bs := bs) hd tl => by
      simp only [renameArgs, packArgsWith,
        packTermWith_rename (liftPackEnv env bs) (liftRen ρ bs) hd,
        packArgsWith_renameArgs env ρ tl]
      congr 1
      have hFun : (fun r w => liftPackEnv env bs r (liftRen ρ bs r w)) =
          liftPackEnv (fun r w => env r (ρ r w)) bs := by
        funext r w
        exact liftPackEnv_liftRen env ρ bs r w
      rw [hFun]
end

theorem liftPackEnv_liftSub {Δ₁ Δ₂ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δ_env (some s))
    (τ : Sub S Δ₁ Δ₂) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Δ₁) s),
      packTermWith (liftPackEnv env bs) (liftSub τ bs s v) =
        liftPackEnv (fun r w => packTermWith env (τ r w)) bs s v
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ w => by
      simp only [liftSub, liftPackEnv, weaken]
      rw [← liftPackEnv_liftSub env τ bs s w, rename_packTermWith, packTermWith_rename]
      rfl

mutual
/-- Object substitution on `S` commutes directly with `packTermWith`. -/
theorem packTermWith_bind :
    ∀ {Δ₁ Δ₂ : Ctx S} {Δ_env : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δ_env (some s))
      (τ : Sub S Δ₁ Δ₂) {s : S.Srt} (t : Term S Δ₁ s),
      packTermWith env (Mettapedia.OSLF.Binding.bind τ t) =
        packTermWith (fun r w => packTermWith env (τ r w)) t
  | _, _, _, _, _, _, .var _ => rfl
  | _, _, _, env, τ, _, .op o args => by
      simp only [Mettapedia.OSLF.Binding.bind, packTermWith, packArgsWith_bindArgs env τ args]

theorem packArgsWith_bindArgs :
    ∀ {Δ₁ Δ₂ : Ctx S} {Δ_env : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δ_env (some s))
      (τ : Sub S Δ₁ Δ₂) {as : List (List S.Srt × S.Srt)} (args : Args S as Δ₁),
      packArgsWith env (bindArgs τ args) =
        packArgsWith (fun r w => packTermWith env (τ r w)) args
  | _, _, _, _, _, _, .nil => rfl
  | _, _, _, env, τ, _, .cons (bs := bs) hd tl => by
      simp only [bindArgs, packArgsWith,
        packTermWith_bind (liftPackEnv env bs) (liftSub τ bs) hd,
        packArgsWith_bindArgs env τ tl]
      congr 1
      have hFun : (fun r w => packTermWith (liftPackEnv env bs) (liftSub τ bs r w)) =
          liftPackEnv (fun r w => packTermWith env (τ r w)) bs := by
        funext r w
        exact liftPackEnv_liftSub env τ bs r w
      rw [hFun]
end

/-- Closed-context single-frame-binder term type: every packaged term at ANY binder depth
`d = Γ.length` lives in this single fixed context `[none]`! -/
abbrev EnvTerm (S : Signature) (s : S.Srt) : Type :=
  Term (envSig S) [none] (some s)

/-- The canonical depth-packaging environment sending `v : Var Γ s` to `fProj s (varDepth v) env`. -/
def frameEnv (Γ : Ctx S) : (s : S.Srt) → Var Γ s → EnvTerm S s :=
  fun s v => fProj s (varDepth v) (.var .zero)

/-- Package an open term `t : Term S Γ s` (at ANY binder depth `d = Γ.length`) into a
single unary-binder closed-context `EnvTerm S s`. -/
def packTerm {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s) : EnvTerm S s :=
  packTermWith (frameEnv Γ) t

/-- Package a term `t : Term S (bs ++ Γ) s` keeping `bs` as native binders and folding `Γ`
into the single frame variable `env`. -/
def packTermUnder (bs : Ctx S) {Γ : Ctx S} {s : S.Srt} (t : Term S (bs ++ Γ) s) :
    Term (envSig S) (bs.map some ++ [none]) (some s) :=
  packTermWith (liftPackEnv (frameEnv Γ) bs) t

/-- Shift the single frame variable `env` by one parent step: `env ↦ fParent env`. -/
def shiftEnvSub : Sub (envSig S) [none] [none]
  | _, .zero => Term.op (S := envSig S) .fParent (.cons (.var .zero) .nil)

/-- Binder-entry substitution (at closed context `[none]`!): pushes `bs` into the single
frame variable via `fVar`/`fParent`. -/
def enterSub : (bs : Ctx S) → Sub (envSig S) (bs.map some ++ [none]) [none]
  | [] => fun _ v => .var v
  | b :: bs => fun s v => match v with
      | .zero => fProj b 0 (.var .zero)
      | .succ w => Mettapedia.OSLF.Binding.bind shiftEnvSub (enterSub bs s w)

theorem fParentN_shiftEnvSub :
    ∀ (k : ℕ),
      Mettapedia.OSLF.Binding.bind (S := envSig S) shiftEnvSub (fParentN k (.var .zero)) =
        fParentN (k + 1) (.var .zero)
  | 0 => rfl
  | k + 1 => by
      rw [fParentN_bind]
      exact (fParentN_inner (k + 1) (.var .zero)).symm

theorem enterSub_liftPackEnv (Γ : Ctx S) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Γ) s),
      Mettapedia.OSLF.Binding.bind (enterSub bs) (liftPackEnv (frameEnv Γ) bs s v) =
        frameEnv (bs ++ Γ) s v
  | [], _, _ => bind_id _
  | b :: bs, s, v => by
      cases v with
      | zero => rfl
      | succ w =>
          simp only [liftPackEnv, weaken, bind_rename]
          have hSub : (fun r u => enterSub (b :: bs) r (.succ u)) =
              (fun r u => Mettapedia.OSLF.Binding.bind shiftEnvSub (enterSub bs r u)) := rfl
          rw [hSub, ← bind_comp (enterSub bs) shiftEnvSub, enterSub_liftPackEnv Γ bs s w]
          simp only [frameEnv, fProj, Mettapedia.OSLF.Binding.bind, bindArgs, liftSub,
            fParentN_bind, shiftEnvSub, varDepth]
          rw [← fParentN_inner]

/-- **Exact Binder-Entry Packaging Law (`bind_enterSub_packTerm`)**:
Entering `bs` binders at ANY ambient depth `d = Γ.length` via the fixed closed-context
substitution `enterSub bs` produces `packTerm t` by exact syntactic equality. -/
theorem bind_enterSub_packTerm (bs : Ctx S) {Γ : Ctx S} {s : S.Srt} (t : Term S (bs ++ Γ) s) :
    Mettapedia.OSLF.Binding.bind (enterSub bs) (packTermUnder bs t) = packTerm t := by
  unfold packTermUnder packTerm
  rw [bind_packTermWith]
  congr 1
  funext r w
  exact enterSub_liftPackEnv Γ bs r w

/-! #### Binder Exit via `fPair` and Computable Church-Frame β-Normalization -/

/-- Nested `fPair` telescope pushing all binders in `bs` onto the outer frame variable. -/
def framePackEnv : (bs : Ctx S) → Term (envSig S) (bs.map some ++ [none]) none
  | [] => .var .zero
  | b :: bs =>
      Term.op (S := envSig S) (.fPair b)
        (.cons (weaken (framePackEnv bs)) (.cons (.var .zero) .nil))

/-- Binder-exit substitution: substitutes `env := framePackEnv bs`. -/
def exitSub (bs : Ctx S) : Sub (envSig S) [none] (bs.map some ++ [none])
  | _, .zero => framePackEnv bs

section FrameBetaNorm

variable [DecidableEq S.Srt]

/-- Helper matching `EnvOp S none` first so `envArity o` reduces cleanly. -/
def stepFrameParentOp {Δ : Ctx (envSig S)} :
    (o : EnvOp S none) → Args (envSig S) (envArity o) Δ → Term (envSig S) Δ none
  | .fPair _ => fun
      | .cons e (.cons _ .nil) => e
  | .fClosed => fun
      | .nil => Term.op (S := envSig S) .fClosed .nil
  | .fParent => fun
      | .cons e .nil =>
          Term.op (S := envSig S) .fParent
            (.cons (Term.op (S := envSig S) .fParent (.cons e .nil)) .nil)

/-- One-step Church-frame parent reduction (`fParent (fPair e x) ↦ e`, `fParent fClosed ↦ fClosed`). -/
def stepFrameParent {Δ : Ctx (envSig S)} :
    Term (envSig S) Δ none → Term (envSig S) Δ none
  | .var v => Term.op (S := envSig S) .fParent (.cons (.var v) .nil)
  | .op o args => stepFrameParentOp o args

/-- Helper matching `EnvOp S none` first for `fVar` projection reduction. -/
def stepFrameVarOp {Δ : Ctx (envSig S)} (s : S.Srt) :
    (o : EnvOp S none) → Args (envSig S) (envArity o) Δ → Term (envSig S) Δ (some s)
  | .fPair s' => fun
      | .cons e (.cons x .nil) =>
          if h : s' = s then h ▸ x
          else Term.op (S := envSig S) (.fVar s)
            (.cons (Term.op (S := envSig S) (.fPair s') (.cons e (.cons x .nil))) .nil)
  | .fClosed => fun
      | .nil =>
          Term.op (S := envSig S) (.fVar s) (.cons (Term.op (S := envSig S) .fClosed .nil) .nil)
  | .fParent => fun
      | .cons e .nil =>
          Term.op (S := envSig S) (.fVar s)
            (.cons (Term.op (S := envSig S) .fParent (.cons e .nil)) .nil)

/-- One-step Church-frame variable projection reduction (`fVar s (fPair s e x) ↦ x`). -/
def stepFrameVar {Δ : Ctx (envSig S)} (s : S.Srt) :
    Term (envSig S) Δ none → Term (envSig S) Δ (some s)
  | .var v => Term.op (S := envSig S) (.fVar s) (.cons (.var v) .nil)
  | .op o args => stepFrameVarOp s o args

/-- Operator-level dispatch for `frameBetaNorm` after normalizing arguments. -/
def frameBetaNormOp {Δ : Ctx (envSig S)} :
    {r : Option S.Srt} → (o : EnvOp S r) →
    Args (envSig S) (envArity o) Δ → Term (envSig S) Δ r
  | _, .obj o' => fun args => .op (.obj o') args
  | _, .fClosed => fun | .nil => .op .fClosed .nil
  | _, .fPair s => fun | .cons e (.cons x .nil) => .op (.fPair s) (.cons e (.cons x .nil))
  | _, .fParent => fun | .cons e .nil => stepFrameParent e
  | _, .fVar s => fun | .cons e .nil => stepFrameVar s e

mutual
/-- Structural Church-frame β-normalizer on `envSig S` (proved sound wrt Part 2A's
pure `HOTerm` `BetaSteps` below). -/
def frameBetaNorm : {Δ : Ctx (envSig S)} → {r : Option S.Srt} →
    Term (envSig S) Δ r → Term (envSig S) Δ r
  | _, _, .var v => .var v
  | _, _, .op o args => frameBetaNormOp o (frameBetaNormArgs args)

def frameBetaNormArgs : {as : List (List (Option S.Srt) × Option S.Srt)} →
    {Δ : Ctx (envSig S)} → Args (envSig S) as Δ → Args (envSig S) as Δ
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons (frameBetaNorm hd) (frameBetaNormArgs tl)
end

omit [DecidableEq S.Srt] in
theorem stepFrameParent_rename {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ')
    (e : Term (envSig S) Δ none) :
    rename ρ (stepFrameParent e) = stepFrameParent (rename ρ e) := by
  cases e with
  | var _ => rfl
  | op o args =>
      cases o with
      | fClosed => cases args; rfl
      | fPair _ =>
          match args with
          | .cons _ (.cons _ .nil) => rfl
      | fParent =>
          match args with
          | .cons _ .nil => rfl

theorem stepFrameVar_rename {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ')
    (s : S.Srt) (e : Term (envSig S) Δ none) :
    rename ρ (stepFrameVar s e) = stepFrameVar s (rename ρ e) := by
  cases e with
  | var _ => rfl
  | op o args =>
      cases o with
      | fClosed => cases args; rfl
      | fParent =>
          match args with
          | .cons _ .nil => rfl
      | fPair s' =>
          match args with
          | .cons e₀ (.cons x₀ .nil) =>
              simp only [stepFrameVar, stepFrameVarOp, rename, renameArgs, liftRen]
              by_cases h : s' = s
              · subst h; simp
              · simp [h, rename, renameArgs, liftRen]

theorem frameBetaNormOp_rename {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ')
    {r : Option S.Srt} (o : EnvOp S r) (args : Args (envSig S) ((envSig S).arity o) Δ) :
    rename ρ (frameBetaNormOp o args) = frameBetaNormOp o (renameArgs ρ args) := by
  cases o with
  | obj _ => rfl
  | fClosed => cases args; rfl
  | fPair _ =>
      match args with
      | .cons _ (.cons _ .nil) => rfl
  | fParent =>
      match args with
      | .cons e .nil => exact stepFrameParent_rename ρ e
  | fVar s =>
      match args with
      | .cons e .nil => exact stepFrameVar_rename ρ s e

mutual
theorem frameBetaNorm_rename :
    ∀ {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ') {r : Option S.Srt}
      (u : Term (envSig S) Δ r),
      rename ρ (frameBetaNorm u) = frameBetaNorm (rename ρ u)
  | _, _, _, _, .var _ => rfl
  | _, _, ρ, _, .op o args => by
      simp only [frameBetaNorm, rename, frameBetaNormOp_rename, frameBetaNormArgs_renameArgs ρ args]

theorem frameBetaNormArgs_renameArgs :
    ∀ {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ')
      {as : List (List (Option S.Srt) × Option S.Srt)} (args : Args (envSig S) as Δ),
      renameArgs ρ (frameBetaNormArgs args) = frameBetaNormArgs (renameArgs ρ args)
  | _, _, _, _, .nil => rfl
  | _, _, ρ, _, .cons (bs := bs) hd tl => by
      simp only [frameBetaNormArgs, renameArgs,
        frameBetaNorm_rename (liftRen ρ bs) hd, frameBetaNormArgs_renameArgs ρ tl]
end

theorem frameBetaNorm_weaken {Δ : Ctx (envSig S)} {r t : Option S.Srt}
    (u : Term (envSig S) Δ r) :
    frameBetaNorm (weaken (t := t) u) = weaken (t := t) (frameBetaNorm u) :=
  (frameBetaNorm_rename (fun _ v => Var.succ v) u).symm

theorem frameBetaNorm_liftPackEnv {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Δ) s),
      frameBetaNorm (liftPackEnv env bs s v) =
        liftPackEnv (fun r w => frameBetaNorm (env r w)) bs s v
  | [], _, _ => rfl
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ w => by
      simp only [liftPackEnv, frameBetaNorm_weaken, frameBetaNorm_liftPackEnv env bs s w]

mutual
theorem frameBetaNorm_packTermWith :
    ∀ {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s))
      {s : S.Srt} (t : Term S Δ s),
      frameBetaNorm (packTermWith env t) =
        packTermWith (fun r w => frameBetaNorm (env r w)) t
  | _, _, _, _, .var _ => rfl
  | _, _, env, _, .op o args => by
      simp only [packTermWith, frameBetaNorm, frameBetaNormOp,
        frameBetaNormArgs_packArgsWith env args]

theorem frameBetaNormArgs_packArgsWith :
    ∀ {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
      (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s))
      {as : List (List S.Srt × S.Srt)} (args : Args S as Δ),
      frameBetaNormArgs (packArgsWith env args) =
        packArgsWith (fun r w => frameBetaNorm (env r w)) args
  | _, _, _, _, .nil => rfl
  | _, _, env, _, .cons (bs := bs) hd tl => by
      simp only [packArgsWith, frameBetaNormArgs,
        frameBetaNorm_packTermWith (liftPackEnv env bs) hd,
        frameBetaNormArgs_packArgsWith env tl]
      congr 1
      have hFun : (fun r w => frameBetaNorm (liftPackEnv env bs r w)) =
          liftPackEnv (fun r w => frameBetaNorm (env r w)) bs := by
        funext r w
        exact frameBetaNorm_liftPackEnv env bs r w
      rw [hFun]
end

theorem frameBetaNorm_fParentN_var {Δ : Ctx (envSig S)} (v : Var Δ none) :
    ∀ k : ℕ, frameBetaNorm (fParentN (S := S) k (.var v)) = fParentN k (.var v)
  | 0 => rfl
  | k + 1 => by
      simp only [fParentN, frameBetaNorm, frameBetaNormArgs, frameBetaNormOp,
        frameBetaNorm_fParentN_var v k]
      cases k with
      | zero => rfl
      | succ _ => rfl

theorem frameBetaNorm_fProj_var {Δ : Ctx (envSig S)} (s : S.Srt) (v : Var Δ none) (k : ℕ) :
    frameBetaNorm (fProj (S := S) s k (.var v)) = fProj s k (.var v) := by
  simp only [fProj, frameBetaNorm, frameBetaNormArgs, frameBetaNormOp,
    frameBetaNorm_fParentN_var v k]
  cases k with
  | zero => rfl
  | succ _ => rfl

theorem frameBetaNorm_fParentN_fPair {Δ : Ctx (envSig S)} (b : S.Srt)
    (e : Term (envSig S) Δ none) (x : Term (envSig S) Δ (some b)) :
    ∀ k : ℕ,
      frameBetaNorm (fParentN (k + 1) (Term.op (S := envSig S) (.fPair b) (.cons e (.cons x .nil)))) =
        frameBetaNorm (fParentN k e)
  | 0 => rfl
  | k + 1 => by
      change stepFrameParent (frameBetaNorm (fParentN (k + 1)
          (Term.op (S := envSig S) (.fPair b) (.cons e (.cons x .nil))))) =
        stepFrameParent (frameBetaNorm (fParentN k e))
      rw [frameBetaNorm_fParentN_fPair b e x k]

theorem frameBetaNorm_fProj_fPair_succ {Δ : Ctx (envSig S)} (b s : S.Srt)
    (e : Term (envSig S) Δ none) (x : Term (envSig S) Δ (some b)) (k : ℕ) :
    frameBetaNorm (fProj s (k + 1) (Term.op (S := envSig S) (.fPair b) (.cons e (.cons x .nil)))) =
      frameBetaNorm (fProj s k e) := by
  change stepFrameVar s (frameBetaNorm (fParentN (k + 1)
      (Term.op (S := envSig S) (.fPair b) (.cons e (.cons x .nil))))) =
    stepFrameVar s (frameBetaNorm (fParentN k e))
  rw [frameBetaNorm_fParentN_fPair b e x k]

theorem frameBetaNorm_fProj_fPair_zero {Δ : Ctx (envSig S)} (b : S.Srt)
    (e : Term (envSig S) Δ none) (x : Term (envSig S) Δ (some b)) :
    frameBetaNorm (fProj b 0 (Term.op (S := envSig S) (.fPair b) (.cons e (.cons x .nil)))) =
      frameBetaNorm x := by
  simp [fProj, fParentN, frameBetaNorm, frameBetaNormArgs, frameBetaNormOp,
    stepFrameVar, stepFrameVarOp]

theorem frameBetaNorm_exitSub_frameEnv (Γ : Ctx S) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Γ) s),
      frameBetaNorm (Mettapedia.OSLF.Binding.bind (exitSub bs) (frameEnv (bs ++ Γ) s v)) =
        liftPackEnv (frameEnv Γ) bs s v
  | [], s, v => by
      simp only [frameEnv, fProj_bind, Mettapedia.OSLF.Binding.bind, exitSub, framePackEnv]
      exact frameBetaNorm_fProj_var s .zero (varDepth v)
  | b :: bs, s, v => by
      cases v with
      | zero =>
          simp only [frameEnv, varDepth, fProj_bind, Mettapedia.OSLF.Binding.bind, exitSub, framePackEnv]
          exact frameBetaNorm_fProj_fPair_zero b (weaken (framePackEnv bs)) (.var .zero)
      | succ w =>
          simp only [frameEnv, varDepth, fProj_bind, Mettapedia.OSLF.Binding.bind, exitSub, framePackEnv]
          rw [frameBetaNorm_fProj_fPair_succ]
          have hW : fProj s (varDepth w) (weaken (t := some b) (framePackEnv bs)) =
              weaken (t := some b) (fProj s (varDepth w) (framePackEnv bs)) := by
            simp only [weaken, fProj_rename]
          rw [hW, frameBetaNorm_weaken]
          have ih := frameBetaNorm_exitSub_frameEnv Γ bs s w
          simp only [frameEnv, fProj_bind, Mettapedia.OSLF.Binding.bind, exitSub] at ih
          rw [ih]
          rfl

/-- **Exact Binder-Exit Unpacking Law (`frameBetaNorm_exitSub_packTerm`)**:
Exiting `bs` binders at ANY ambient depth `d = Γ.length` via `exitSub bs` (packaging `bs`
into `fPair`s) followed by Church-frame β-normalization `frameBetaNorm` restores
`packTermUnder bs t` by exact syntactic equality. -/
theorem frameBetaNorm_exitSub_packTerm (bs : Ctx S) {Γ : Ctx S} {s : S.Srt}
    (t : Term S (bs ++ Γ) s) :
    frameBetaNorm (Mettapedia.OSLF.Binding.bind (exitSub bs) (packTerm t)) =
      packTermUnder bs t := by
  unfold packTerm packTermUnder
  rw [bind_packTermWith, frameBetaNorm_packTermWith]
  congr 1
  funext r w
  exact frameBetaNorm_exitSub_frameEnv Γ bs r w

/-! #### Direct Bridge from `frameBetaNorm` to Pure `HOTerm` β-Reduction (`BetaSteps`) -/

/-- Convert an intrinsically scoped variable into a `Fin` index. -/
def varToFin {Srt : Type} : {Δ : List Srt} → {r : Srt} → Var Δ r → Fin Δ.length
  | _ :: _, _, .zero => ⟨0, Nat.zero_lt_succ _⟩
  | _ :: _, _, .succ w => (varToFin w).succ

/-- Wrap `bs.length` nested `HOTerm.lam` abstractions without casts. -/
def wrapLams {α Const : Type} :
    (bs : List α) → {Δ : List α} → HOTermAlgebra.HOTerm Const (bs ++ Δ).length →
      HOTermAlgebra.HOTerm Const Δ.length
  | [], _, t => t
  | _ :: bs, _, t => wrapLams bs (.lam t)

theorem betaSteps_wrapLams {α Const : Type} :
    ∀ (bs : List α) {Δ : List α} {t t' : HOTermAlgebra.HOTerm Const (bs ++ Δ).length},
      HOTermAlgebra.BetaSteps t t' →
      HOTermAlgebra.BetaSteps (wrapLams bs t) (wrapLams bs t')
  | [], _, _, _, h => h
  | _ :: bs, _, _, _, h => betaSteps_wrapLams bs (HOTermAlgebra.betaSteps_lam h)

/-- Operator-level dispatch translating `EnvOp` applied to already-translated argument lists. -/
def toHOTermOp {n : ℕ} :
    {r : Option S.Srt} → EnvOp S r →
    List (HOTermAlgebra.HOTerm (Σ s, S.Op s) n) →
    HOTermAlgebra.HOTerm (Σ s, S.Op s) n
  | _, .obj o', xs => xs.foldl HOTermAlgebra.HOTerm.app (.const ⟨_, o'⟩)
  | _, .fClosed, _ => HOTermAlgebra.frameClosed
  | _, .fPair _, [e, x] => HOTermAlgebra.framePair e x
  | _, .fPair _, _ => HOTermAlgebra.boundSentinel
  | _, .fParent, [e] => HOTermAlgebra.frameParent e
  | _, .fParent, _ => HOTermAlgebra.boundSentinel
  | _, .fVar _, [e] => HOTermAlgebra.frameVar e
  | _, .fVar _, _ => HOTermAlgebra.boundSentinel

mutual
/-- Faithful translation from `Term (envSig S)` to pure untyped `HOTerm` carrying
Part 2A's native Church-frame combinators (`frameClosed`, `framePair`, `frameParent`,
`frameVar`). -/
def toHOTerm : {Δ : Ctx (envSig S)} → {r : Option S.Srt} →
    Term (envSig S) Δ r → HOTermAlgebra.HOTerm (Σ s, S.Op s) Δ.length
  | _, _, .var v => .var (varToFin v)
  | _, _, .op o args => toHOTermOp o (toHOArgList args)

def toHOArgList : {as : List (List (Option S.Srt) × Option S.Srt)} → {Δ : Ctx (envSig S)} →
    Args (envSig S) as Δ → List (HOTermAlgebra.HOTerm (Σ s, S.Op s) Δ.length)
  | _, _, .nil => []
  | _, _, .cons (bs := bs) hd tl => wrapLams bs (toHOTerm hd) :: toHOArgList tl
end

omit [DecidableEq S.Srt] in
theorem stepFrameParent_betaSteps {Δ : Ctx (envSig S)} (e : Term (envSig S) Δ none) :
    HOTermAlgebra.BetaSteps
      (HOTermAlgebra.frameParent (toHOTerm e))
      (toHOTerm (stepFrameParent e)) := by
  cases e with
  | var _ => exact .refl
  | op o args =>
      cases o with
      | fClosed =>
          cases args
          exact HOTermAlgebra.frameParent_closed
      | fPair _ =>
          match args with
          | .cons e₀ (.cons x₀ .nil) =>
              exact HOTermAlgebra.frameParent_pair (toHOTerm e₀) (toHOTerm x₀)
      | fParent =>
          match args with
          | .cons _ .nil => exact .refl

theorem stepFrameVar_betaSteps {Δ : Ctx (envSig S)} (s : S.Srt) (e : Term (envSig S) Δ none) :
    HOTermAlgebra.BetaSteps
      (HOTermAlgebra.frameVar (toHOTerm e))
      (toHOTerm (stepFrameVar s e)) := by
  cases e with
  | var _ => exact .refl
  | op o args =>
      cases o with
      | fClosed =>
          cases args
          exact .refl
      | fParent =>
          match args with
          | .cons _ .nil => exact .refl
      | fPair s' =>
          match args with
          | .cons e₀ (.cons x₀ .nil) =>
              simp only [stepFrameVar, stepFrameVarOp]
              split_ifs with h
              · subst h
                exact HOTermAlgebra.frameVar_pair (toHOTerm e₀) (toHOTerm x₀)
              · exact .refl

private theorem hoBetaSteps_weaken {C : Type} {n : ℕ} {a b : HOTermAlgebra.HOTerm C n}
    (h : HOTermAlgebra.BetaSteps a b) :
    HOTermAlgebra.BetaSteps (HOTermAlgebra.hoWeaken a) (HOTermAlgebra.hoWeaken b) := by
  have hSubRen : ∀ {a b c : ℕ} (σ : Fin a → HOTermAlgebra.HOTerm C b)
      (ρ' : Fin b → Fin c) (t : HOTermAlgebra.HOTerm C a),
      HOTermAlgebra.hoRename ρ' (HOTermAlgebra.hoSub σ t) =
        HOTermAlgebra.hoSub (fun i => HOTermAlgebra.hoRename ρ' (σ i)) t := by
    intro a b c σ ρ' t
    induction t generalizing b c with
    | var _ => rfl
    | sentinel => rfl
    | const _ => rfl
    | lam bd ih =>
        simp only [HOTermAlgebra.hoSub, HOTermAlgebra.hoRename,
          ih (HOTermAlgebra.hoLiftSub σ) (HOTermAlgebra.hoLiftRen ρ')]
        apply congrArg HOTermAlgebra.HOTerm.lam
        apply congrArg (fun τ => HOTermAlgebra.hoSub τ bd)
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simp only [HOTermAlgebra.hoLiftSub, Fin.cases_succ,
          HOTermAlgebra.hoWeaken, HOTermAlgebra.hoRename_comp]
        rfl
    | app f a' ihf iha =>
        simp only [HOTermAlgebra.hoSub, HOTermAlgebra.hoRename, ihf, iha]
  have hRen : ∀ {m k : ℕ} (ρ : Fin m → Fin k) {u v : HOTermAlgebra.HOTerm C m},
      HOTermAlgebra.BetaStep u v →
      HOTermAlgebra.BetaStep (HOTermAlgebra.hoRename ρ u) (HOTermAlgebra.hoRename ρ v) := by
    intro m k ρ u v hs
    induction hs generalizing k with
    | beta body arg =>
        simp only [HOTermAlgebra.hoRename]
        have hInst : HOTermAlgebra.hoRename ρ (HOTermAlgebra.hoInst body arg) =
            HOTermAlgebra.hoInst (HOTermAlgebra.hoRename (HOTermAlgebra.hoLiftRen ρ) body)
              (HOTermAlgebra.hoRename ρ arg) := by
          simp only [HOTermAlgebra.hoInst, hSubRen, HOTermAlgebra.hoSub_rename]
          apply congrArg (fun τ => HOTermAlgebra.hoSub τ body)
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [hInst]
        exact .beta _ _
    | appL _ ih => exact .appL (ih ρ)
    | appR _ ih => exact .appR (ih ρ)
    | lam _ ih => exact .lam (ih (HOTermAlgebra.hoLiftRen ρ))
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hRen Fin.succ hs)

private theorem betaSteps_foldl_app {C : Type} {n : ℕ} :
    ∀ {xs ys : List (HOTermAlgebra.HOTerm C n)} (f f' : HOTermAlgebra.HOTerm C n),
      HOTermAlgebra.BetaSteps f f' →
      List.Forall₂ (HOTermAlgebra.BetaSteps (Const := C) (n := n)) xs ys →
      HOTermAlgebra.BetaSteps (xs.foldl HOTermAlgebra.HOTerm.app f)
        (ys.foldl HOTermAlgebra.HOTerm.app f')
  | [], [], _, _, hf, .nil => hf
  | x :: _, y :: _, f, f', hf, .cons hx hRest =>
      betaSteps_foldl_app (.app f x) (.app f' y) (HOTermAlgebra.betaSteps_app hf hx) hRest

theorem toHOTerm_frameBetaNormOp_betaSteps {Δ : Ctx (envSig S)} {r : Option S.Srt}
    (o : EnvOp S r) (args : Args (envSig S) ((envSig S).arity o) Δ) :
    HOTermAlgebra.BetaSteps (toHOTerm (.op o args)) (toHOTerm (frameBetaNormOp o args)) := by
  cases o with
  | obj _ => exact .refl
  | fClosed => cases args; exact .refl
  | fPair _ =>
      match args with
      | .cons _ (.cons _ .nil) => exact .refl
  | fParent =>
      match args with
      | .cons e .nil => exact stepFrameParent_betaSteps e
  | fVar s =>
      match args with
      | .cons e .nil => exact stepFrameVar_betaSteps s e

omit [DecidableEq S.Srt] in
theorem toHOTermOp_betaSteps {Δ : Ctx (envSig S)} {r : Option S.Srt}
    (o : EnvOp S r) {xs ys : List (HOTermAlgebra.HOTerm (Σ s, S.Op s) Δ.length)}
    (hAll : List.Forall₂ HOTermAlgebra.BetaSteps xs ys) :
    HOTermAlgebra.BetaSteps (toHOTermOp o xs) (toHOTermOp o ys) := by
  cases o with
  | obj o' => exact betaSteps_foldl_app _ _ .refl hAll
  | fClosed => exact .refl
  | fPair _ =>
      cases hAll with
      | nil => exact .refl
      | cons h1 hRest1 =>
          cases hRest1 with
          | nil => exact .refl
          | cons h2 hRest2 =>
              cases hRest2 with
              | nil =>
                  exact HOTermAlgebra.betaSteps_lam (HOTermAlgebra.betaSteps_lam
                    (HOTermAlgebra.betaSteps_app
                      (HOTermAlgebra.betaSteps_appR (hoBetaSteps_weaken (hoBetaSteps_weaken h1)))
                      (hoBetaSteps_weaken (hoBetaSteps_weaken h2))))
              | cons _ _ => exact .refl
  | fParent =>
      cases hAll with
      | nil => exact .refl
      | cons h1 hRest1 =>
          cases hRest1 with
          | nil => exact HOTermAlgebra.betaSteps_frameParent h1
          | cons _ _ => exact .refl
  | fVar _ =>
      cases hAll with
      | nil => exact .refl
      | cons h1 hRest1 =>
          cases hRest1 with
          | nil => exact HOTermAlgebra.betaSteps_frameVar h1
          | cons _ _ => exact .refl

mutual
/-- Every step of `frameBetaNorm` is directly justified by Part 2A's pure `HOTerm`
β-reduction (`BetaSteps`). -/
theorem toHOTerm_frameBetaNorm_betaSteps :
    ∀ {Δ : Ctx (envSig S)} {r : Option S.Srt} (u : Term (envSig S) Δ r),
      HOTermAlgebra.BetaSteps (toHOTerm u) (toHOTerm (frameBetaNorm u))
  | _, _, .var _ => .refl
  | _, _, .op o args =>
      (toHOTermOp_betaSteps o (toHOArgList_frameBetaNormArgs_betaSteps args)).trans
        (toHOTerm_frameBetaNormOp_betaSteps o (frameBetaNormArgs args))

theorem toHOArgList_frameBetaNormArgs_betaSteps :
    ∀ {as : List (List (Option S.Srt) × Option S.Srt)} {Δ : Ctx (envSig S)}
      (args : Args (envSig S) as Δ),
      List.Forall₂ HOTermAlgebra.BetaSteps
        (toHOArgList args) (toHOArgList (frameBetaNormArgs args))
  | _, _, .nil => .nil
  | _, _, .cons (bs := bs) hd tl =>
      .cons (betaSteps_wrapLams bs (toHOTerm_frameBetaNorm_betaSteps hd))
        (toHOArgList_frameBetaNormArgs_betaSteps tl)
end

/-! #### Computable Unpacking & Exact Injectivity of `packTerm` -/

/-- Recover the variable at depth `k` and sort `s` from context `Γ`, if valid. -/
def varAtDepth? : (Γ : Ctx S) → ℕ → (s : S.Srt) → Option (Var Γ s)
  | [], _, _ => none
  | b :: _, 0, s => if h : b = s then some (h ▸ .zero) else none
  | _ :: rest, k + 1, s => (varAtDepth? rest k s).map Var.succ

theorem varAtDepth?_varDepth :
    ∀ {Γ : Ctx S} {s : S.Srt} (v : Var Γ s),
      varAtDepth? Γ (varDepth v) s = some v
  | _ :: _, _, .zero => by simp [varDepth, varAtDepth?]
  | _ :: _, _, .succ w => by simp [varDepth, varAtDepth?, varAtDepth?_varDepth w]

mutual
/-- Strict node-count measure on `Term` and `Args` (strictly decreasing on every `.op` and `.cons`). -/
def termNodes {S : Signature} : {Δ : Ctx S} → {s : S.Srt} → Term S Δ s → ℕ
  | _, _, .var _ => 1
  | _, _, .op _ args => argsNodes args + 1

def argsNodes {S : Signature} : {as : List (List S.Srt × S.Srt)} → {Δ : Ctx S} → Args S as Δ → ℕ
  | _, _, .nil => 1
  | _, _, .cons hd tl => termNodes hd + argsNodes tl + 1
end

/-- Non-recursive peeler extracting the inner frame term of `fParent`. -/
def peelParent? {Δ : Ctx (envSig S)} :
    (o : EnvOp S none) → Args (envSig S) (envArity o) Δ → Option (Term (envSig S) Δ none)
  | .fParent => fun | .cons e .nil => some e
  | .fClosed => fun _ => none
  | .fPair _ => fun _ => none

omit [DecidableEq S.Srt] in
theorem peelParent?_fParent {Δ : Ctx (envSig S)} (e : Term (envSig S) Δ none) :
    peelParent? .fParent (.cons e .nil) = some e := rfl

omit [DecidableEq S.Srt] in
theorem peelParent?_fClosed {Δ : Ctx (envSig S)} :
    peelParent? (S := S) (Δ := Δ) .fClosed .nil = none := rfl

omit [DecidableEq S.Srt] in
theorem peelParent?_fPair {Δ : Ctx (envSig S)} (s : S.Srt)
    (e : Term (envSig S) Δ none) (x : Term (envSig S) Δ (some s)) :
    peelParent? (.fPair s) (.cons e (.cons x .nil)) = none := rfl

omit [DecidableEq S.Srt] in
theorem termNodes_peelParent? {Δ : Ctx (envSig S)} {o : EnvOp S none}
    {args : Args (envSig S) (envArity o) Δ} {e : Term (envSig S) Δ none}
    (h : peelParent? o args = some e) : termNodes e < argsNodes args := by
  cases o with
  | fClosed => cases h
  | fPair _ => cases h
  | fParent =>
      match args with
      | .cons e₀ .nil =>
          have he := Option.some.inj h
          subst he
          simp only [argsNodes]
          omega

/-- Extract the depth `k` from a pure parent-chain `fParent^[k] envVar`. -/
def countParentChain? {Δ : Ctx (envSig S)} (envVar : Var Δ none) :
    Term (envSig S) Δ none → Option ℕ
  | .var v => if v = envVar then some 0 else none
  | .op o args =>
      match h : peelParent? o args with
      | none => none
      | some e =>
          have _ : termNodes e < termNodes (Term.op (S := envSig S) o args) := by
            have h1 := termNodes_peelParent? h
            simp only [termNodes]
            omega
          (countParentChain? envVar e).map (· + 1)
termination_by t => termNodes t

omit [DecidableEq S.Srt] in
theorem countParentChain?_fParent {Δ : Ctx (envSig S)} (envVar : Var Δ none)
    (e : Term (envSig S) Δ none) :
    countParentChain? envVar (.op .fParent (.cons e .nil)) =
      (countParentChain? envVar e).map (· + 1) := by
  rw [countParentChain?]
  split <;> rename_i hEq
  · simp [peelParent?_fParent] at hEq
  · simp only [peelParent?_fParent] at hEq
    have he := Option.some.inj hEq
    subst he
    rfl

omit [DecidableEq S.Srt] in
theorem countParentChain?_fClosed {Δ : Ctx (envSig S)} (envVar : Var Δ none) :
    countParentChain? envVar (.op .fClosed .nil) = none := by
  rw [countParentChain?]
  split <;> rename_i hEq
  · rfl
  · simp [peelParent?_fClosed] at hEq

omit [DecidableEq S.Srt] in
theorem countParentChain?_fPair {Δ : Ctx (envSig S)} (envVar : Var Δ none) (s : S.Srt)
    (e : Term (envSig S) Δ none) (x : Term (envSig S) Δ (some s)) :
    countParentChain? envVar (.op (.fPair s) (.cons e (.cons x .nil))) = none := by
  rw [countParentChain?]
  split <;> rename_i hEq
  · rfl
  · simp [peelParent?_fPair] at hEq

omit [DecidableEq S.Srt] in
theorem countParentChain?_fParentN {Δ : Ctx (envSig S)} (envVar : Var Δ none) :
    ∀ k : ℕ, countParentChain? envVar (fParentN k (.var envVar)) = some k
  | 0 => by simp [fParentN, countParentChain?]
  | k + 1 => by
      rw [fParentN, countParentChain?_fParent, countParentChain?_fParentN envVar k]
      rfl

/-- Map a variable of `bs` directly to its `some`-tagged copy in `bs.map some`. -/
def mapVarSome : ∀ {bs : Ctx S} {s : S.Srt}, Var bs s → Var (bs.map some) (some s)
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ w => .succ (mapVarSome w)

/-- Recover a variable in `bs` from its `some`-tagged copy in `bs.map some`. -/
def unmapVarSome : ∀ {bs : Ctx S} {s : S.Srt}, Var (bs.map some) (some s) → Var bs s
  | [], _, v => nomatch v
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ w => .succ (unmapVarSome w)

omit [DecidableEq S.Srt] in
theorem countParentChain?_eq_some {Δ' : Ctx (envSig S)} (ev : Var Δ' none) :
    ∀ {e' : Term (envSig S) Δ' none} {k' : ℕ},
      countParentChain? ev e' = some k' → e' = fParentN k' (.var ev)
  | .var v, k', hk => by
      simp only [countParentChain?] at hk
      split_ifs at hk with hv
      subst hv
      have hk' := Option.some.inj hk
      subst hk'
      rfl
  | .op o args, k', hk => by
      rw [countParentChain?] at hk
      split at hk <;> rename_i hPeel
      · cases hk
      · rename_i e₀
        have _ : termNodes e₀ < termNodes (Term.op (S := envSig S) o args) := by
          have h1 := termNodes_peelParent? hPeel
          simp only [termNodes]; omega
        cases h0 : countParentChain? ev e₀ with
        | none => rw [h0] at hk; cases hk
        | some k₀ =>
            rw [h0, Option.map_some] at hk
            have hk' := Option.some.inj hk
            subst hk'
            have hEq0 := countParentChain?_eq_some ev h0
            cases o with
            | fClosed => cases hPeel
            | fPair _ => cases hPeel
            | fParent =>
                match args with
                | .cons e₁ .nil =>
                    have he : e₁ = e₀ := Option.some.inj hPeel
                    subst he
                    exact congrArg (fun u => Term.op (S := envSig S) .fParent (.cons u .nil)) hEq0
termination_by e' => termNodes e'

omit [DecidableEq S.Srt] in
theorem unmapVarSome_mapVarSome :
    ∀ {bs : Ctx S} {s : S.Srt} (v : Var bs s),
      unmapVarSome (mapVarSome v) = v
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ w => congrArg Var.succ (unmapVarSome_mapVarSome w)

omit [DecidableEq S.Srt] in
theorem mapVarSome_unmapVarSome :
    ∀ {bs : Ctx S} {s : S.Srt} (v : Var (bs.map some) (some s)),
      mapVarSome (unmapVarSome v) = v
  | [], _, v => nomatch v
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ w => congrArg Var.succ (mapVarSome_unmapVarSome w)

omit [DecidableEq S.Srt] in
theorem countParentChain?_rename {Δ Δ' : Ctx (envSig S)} (ρ : Ren (envSig S) Δ Δ')
    (hInj : ∀ r, Function.Injective (ρ r)) (envVar : Var Δ none) :
    ∀ (e : Term (envSig S) Δ none),
      countParentChain? (ρ none envVar) (rename ρ e) = countParentChain? envVar e
  | .var v => by
      simp only [rename, countParentChain?]
      by_cases h : v = envVar
      · subst h; simp
      · have hne : ρ none v ≠ ρ none envVar := fun heq => h (hInj none heq)
        simp [h, hne]
  | .op o args => by
      rw [rename, countParentChain?, countParentChain?]
      split <;> rename_i hPeel1 <;> split <;> rename_i hPeel2
      · rfl
      · exfalso
        cases o with
        | fClosed => cases hPeel2
        | fPair _ => cases hPeel2
        | fParent =>
            match args with
            | .cons e₁ .nil =>
                simp [renameArgs, peelParent?_fParent] at hPeel1
      · exfalso
        cases o with
        | fClosed => cases args; simp [renameArgs, peelParent?_fClosed] at hPeel1
        | fPair _ =>
            match args with
            | .cons _ (.cons _ .nil) => simp [renameArgs, peelParent?_fPair] at hPeel1
        | fParent =>
            match args with
            | .cons _ .nil => simp [peelParent?_fParent] at hPeel2
      · rename_i e₁' e₂'
        have _ : termNodes e₂' < termNodes (Term.op (S := envSig S) o args) := by
          have h1 := termNodes_peelParent? hPeel2
          simp only [termNodes]; omega
        cases o with
        | fClosed => cases hPeel2
        | fPair _ => cases hPeel2
        | fParent =>
            match args with
            | .cons e₀ .nil =>
                simp only [peelParent?_fParent] at hPeel2
                have he₂ : e₀ = e₂' := Option.some.inj hPeel2
                subst he₂
                simp only [renameArgs, liftRen, peelParent?_fParent] at hPeel1
                have he₁ : rename ρ e₀ = e₁' := Option.some.inj hPeel1
                subst he₁
                exact congrArg (Option.map (· + 1)) (countParentChain?_rename ρ hInj envVar e₀)
termination_by e => termNodes e

/-- Lift local/ambient unpackers under an additional binder prefix `bs` (completely cast-free!). -/
def liftUnLoc {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s) (bs : Ctx S) :
    ∀ s, Var (bs.map some ++ Δ_env) (some s) → Var (bs ++ Δ) s :=
  fun s v => match splitVar (bs.map some) v with
    | .inl v₁ => injPrefix bs (unmapVarSome v₁)
    | .inr v₂ => weakenVar bs (unLoc s v₂)

def liftUnAmb {Δ : Ctx S} (unAmb : ∀ s, ℕ → Option (Var Δ s)) (bs : Ctx S) :
    ∀ s, ℕ → Option (Var (bs ++ Δ) s) :=
  fun s k => (unAmb s k).map (weakenVar bs)

/-- Non-recursive view peeling `EnvOp S (some s)` together with its arguments. -/
inductive SomeOpView (S : Signature) (Δ_env : Ctx (envSig S)) (s : S.Srt) where
  | fVar (e : Term (envSig S) Δ_env none)
  | obj (o' : S.Op s)
      (args : Args (envSig S) ((S.arity o').map fun p => (p.1.map some, some p.2)) Δ_env)

def viewSomeOp {Δ_env : Ctx (envSig S)} {s : S.Srt} :
    (o : EnvOp S (some s)) → Args (envSig S) (envArity o) Δ_env → SomeOpView S Δ_env s
  | .fVar _ => fun | .cons e .nil => .fVar e
  | .obj o' => fun a => .obj o' a

omit [DecidableEq S.Srt] in
theorem viewSomeOp_fVar {Δ_env : Ctx (envSig S)} (s : S.Srt)
    (e : Term (envSig S) Δ_env none) :
    viewSomeOp (.fVar s) (.cons e .nil) = .fVar e := rfl

omit [DecidableEq S.Srt] in
theorem viewSomeOp_obj {Δ_env : Ctx (envSig S)} {s : S.Srt} (o' : S.Op s)
    (a : Args (envSig S) ((S.arity o').map fun p => (p.1.map some, some p.2)) Δ_env) :
    viewSomeOp (.obj o') a = .obj o' a := rfl

omit [DecidableEq S.Srt] in
theorem argsNodes_viewSomeOp_obj {Δ_env : Ctx (envSig S)} {s : S.Srt}
    {o : EnvOp S (some s)} {args : Args (envSig S) (envArity o) Δ_env}
    {o' : S.Op s} {a : Args (envSig S) ((S.arity o').map fun p => (p.1.map some, some p.2)) Δ_env}
    (h : viewSomeOp o args = .obj o' a) : argsNodes a = argsNodes args := by
  cases o with
  | fVar _ =>
      match args with
      | .cons _ .nil => cases h
  | obj o'' =>
      simp only [viewSomeOp_obj, SomeOpView.obj.injEq] at h
      rcases h with ⟨rfl, hA⟩
      rw [eq_of_heq hA]

mutual
/-- Cast-free computable unpacker inverting `packTermWith` at arbitrary ambient context `Δ`. -/
def unpackTermAt? {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) :
    {s : S.Srt} → Term (envSig S) Δ_env (some s) → Option (Term S Δ s)
  | s, .var v => some (.var (unLoc s v))
  | s, .op o args =>
      match h : viewSomeOp o args with
      | .fVar e =>
          match countParentChain? envVar e with
          | none => none
          | some k => (unAmb s k).map Term.var
      | .obj o' a =>
          have _ : argsNodes a < termNodes (Term.op (S := envSig S) o args) := by
            have h1 := argsNodes_viewSomeOp_obj h
            simp only [termNodes]
            omega
          (unpackArgsAt? envVar unLoc unAmb (S.arity o') a).map (Term.op o')
termination_by _ t => termNodes t

def unpackArgsAt? {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) :
    (as : List (List S.Srt × S.Srt)) →
    Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) Δ_env →
    Option (Args S as Δ)
  | [], .nil => some .nil
  | (bs, _) :: as', .cons hd tl =>
      have _ : termNodes hd < argsNodes (Args.cons hd tl) := by
        simp only [argsNodes]; omega
      have _ : argsNodes tl < argsNodes (Args.cons hd tl) := by
        simp only [argsNodes]; omega
      match unpackTermAt? (weakenVar (bs.map some) envVar) (liftUnLoc unLoc bs) (liftUnAmb unAmb bs) hd,
            unpackArgsAt? envVar unLoc unAmb as' tl with
      | some hd', some tl' => some (Args.cons hd' tl')
      | _, _ => none
termination_by _ args => argsNodes args
end

omit [DecidableEq S.Srt] in
theorem unpackTermAt?_var {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) {s : S.Srt} (v : Var Δ_env (some s)) :
    unpackTermAt? envVar unLoc unAmb (.var v) = some (.var (unLoc s v)) := by
  rw [unpackTermAt?]

omit [DecidableEq S.Srt] in
theorem unpackTermAt?_fVar {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) {s : S.Srt} (e : Term (envSig S) Δ_env none) :
    unpackTermAt? envVar unLoc unAmb (.op (.fVar s) (.cons e .nil)) =
      match countParentChain? envVar e with
      | none => none
      | some k => (unAmb s k).map Term.var := by
  rw [unpackTermAt?]
  split <;> rename_i hEq
  · simp only [viewSomeOp_fVar] at hEq
    have he := SomeOpView.fVar.inj hEq
    subst he; rfl
  · simp [viewSomeOp_fVar] at hEq

omit [DecidableEq S.Srt] in
theorem unpackTermAt?_obj {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) {s : S.Srt} (o' : S.Op s)
    (args : Args (envSig S) ((S.arity o').map fun p => (p.1.map some, some p.2)) Δ_env) :
    unpackTermAt? envVar unLoc unAmb (.op (.obj o') args) =
      (unpackArgsAt? envVar unLoc unAmb (S.arity o') args).map (Term.op o') := by
  rw [unpackTermAt?]
  split <;> rename_i hEq
  · simp [viewSomeOp_obj] at hEq
  · simp only [viewSomeOp_obj, SomeOpView.obj.injEq] at hEq
    rcases hEq with ⟨rfl, hA⟩
    cases eq_of_heq hA
    rfl

omit [DecidableEq S.Srt] in
theorem unpackArgsAt?_nil {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) :
    unpackArgsAt? envVar unLoc unAmb [] .nil = some .nil := by
  rw [unpackArgsAt?]

omit [DecidableEq S.Srt] in
theorem unpackArgsAt?_cons {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s))
    {bs : Ctx S} {r : S.Srt} {as' : List (List S.Srt × S.Srt)}
    (hd : Term (envSig S) (bs.map some ++ Δ_env) (some r))
    (tl : Args (envSig S) (as'.map fun p => (p.1.map some, some p.2)) Δ_env) :
    unpackArgsAt? envVar unLoc unAmb ((bs, r) :: as') (.cons hd tl) =
      match unpackTermAt? (weakenVar (bs.map some) envVar) (liftUnLoc unLoc bs) (liftUnAmb unAmb bs) hd,
            unpackArgsAt? envVar unLoc unAmb as' tl with
      | some hd', some tl' => some (Args.cons hd' tl')
      | _, _ => none := by
  rw [unpackArgsAt?]
  rfl

/-- Compatibility between a packaging map `env` and an unpacker `(envVar, unLoc, unAmb)`. -/
def PackUnpackPair {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s))
    (envVar : Var Δ_env none)
    (unLoc : ∀ s, Var Δ_env (some s) → Var Δ s)
    (unAmb : ∀ s, ℕ → Option (Var Δ s)) : Prop :=
  (∀ s (v : Var Δ s), unpackTermAt? envVar unLoc unAmb (env s v) = some (.var v)) ∧
  (∀ s (w : Var Δ_env (some s)), env s (unLoc s w) = .var w) ∧
  (∀ s (k : ℕ) (v : Var Δ s), unAmb s k = some v → env s v = fProj s k (.var envVar))

omit [DecidableEq S.Srt] in
theorem packUnpackPair_lift {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    {env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)}
    {envVar : Var Δ_env none}
    {unLoc : ∀ s, Var Δ_env (some s) → Var Δ s}
    {unAmb : ∀ s, ℕ → Option (Var Δ s)}
    (hPair : PackUnpackPair env envVar unLoc unAmb) :
    ∀ (bs : Ctx S),
      PackUnpackPair (liftPackEnv env bs)
        (weakenVar (bs.map some) envVar) (liftUnLoc unLoc bs) (liftUnAmb unAmb bs) := by
  intro bs
  have hWeakenVarLift : ∀ (bs' : Ctx S) (s : S.Srt) (v : Var Δ s),
      liftPackEnv env bs' s (weakenVar bs' v) =
        rename (fun _ w => weakenVar (bs'.map some) w) (env s v) := by
    intro bs'
    induction bs' with
    | nil => intro _ v; exact (rename_id _).symm
    | cons _ rest ih =>
        intro s v
        simp only [weakenVar, liftPackEnv, ih s v, weaken, rename_comp]
        rfl
  have hInjLift : ∀ (bs' : Ctx S) (s : S.Srt) (v : Var bs' s),
      liftPackEnv env bs' s (injPrefix bs' v) =
        Term.var (S := envSig S) (injPrefix (bs'.map some) (mapVarSome v)) := by
    intro bs'
    induction bs' with
    | nil => intro _ v; exact nomatch v
    | cons _ rest ih =>
        intro s v
        cases v with
        | zero => rfl
        | succ w =>
            simp only [injPrefix, liftPackEnv, ih s w, weaken, rename, mapVarSome]
            rfl
  have hWeakenInj : ∀ (bs' : Ctx S) (r : Option S.Srt),
      Function.Injective (weakenVar (S := envSig S) (Δ := Δ_env) (c := r) (bs'.map some)) := by
    intro bs'
    induction bs' with
    | nil => intro _ _ _ h; exact h
    | cons _ rest ih =>
        intro r x y h
        exact ih r (Var.succ.inj h)
  refine ⟨?_, ?_, ?_⟩
  · intro s v
    have hJoin := join_splitVar bs v
    cases hSp : splitVar bs v with
    | inl v₁ =>
        rw [hSp] at hJoin
        subst hJoin
        rw [hInjLift bs s v₁, unpackTermAt?_var]
        simp only [liftUnLoc, splitVar_injPrefix, unmapVarSome_mapVarSome]
    | inr v₂ =>
        rw [hSp] at hJoin
        subst hJoin
        rw [hWeakenVarLift bs s v₂]
        have hU := hPair.1 s v₂
        cases hEnv : env s v₂ with
        | var w =>
            rw [hEnv, unpackTermAt?_var] at hU
            have hv₂ := Term.var.inj (Option.some.inj hU)
            simp only [rename, unpackTermAt?_var, liftUnLoc, splitVar_weakenVar, hv₂]
        | op o args =>
            cases o with
            | obj o' =>
                rw [hEnv, unpackTermAt?_obj] at hU
                cases hA : unpackArgsAt? envVar unLoc unAmb (S.arity o') args with
                | none => rw [hA] at hU; cases hU
                | some a' => rw [hA] at hU; cases Option.some.inj hU
            | fVar _ =>
                match args with
                | .cons e .nil =>
                    rw [hEnv, unpackTermAt?_fVar] at hU
                    cases hCnt : countParentChain? envVar e with
                    | none => rw [hCnt] at hU; cases hU
                    | some k =>
                        simp only [hCnt] at hU
                        cases hAmb : unAmb s k with
                        | none => rw [hAmb] at hU; cases hU
                        | some y =>
                            rw [hAmb, Option.map_some] at hU
                            have hy := Term.var.inj (Option.some.inj hU)
                            subst hy
                            simp only [rename, renameArgs, liftRen, unpackTermAt?_fVar]
                            have hRenCnt :
                                countParentChain? (weakenVar (bs.map some) envVar)
                                  (rename (fun _ x => weakenVar (bs.map some) x) e) =
                                countParentChain? envVar e :=
                              countParentChain?_rename (fun _ w => weakenVar (bs.map some) w)
                                (hWeakenInj bs) envVar e
                            rw [hRenCnt, hCnt]
                            simp only [liftUnAmb, hAmb, Option.map_some]
  · intro s w
    have hJoin := join_splitVar (S := envSig S) (bs.map some) w
    unfold liftUnLoc
    cases hSp : splitVar (S := envSig S) (bs.map some) w with
    | inl w₁ =>
        rw [hSp] at hJoin
        rw [hInjLift bs s (unmapVarSome w₁), mapVarSome_unmapVarSome, hJoin]
    | inr w₂ =>
        rw [hSp] at hJoin
        rw [hWeakenVarLift bs s (unLoc s w₂), hPair.2.1 s w₂, rename, hJoin]
  · intro s k v hAmb
    unfold liftUnAmb at hAmb
    cases hA : unAmb s k with
    | none => rw [hA] at hAmb; cases hAmb
    | some y =>
        rw [hA, Option.map_some] at hAmb
        have hv := Option.some.inj hAmb
        subst hv
        rw [hWeakenVarLift bs s y, hPair.2.2 s k y hA, fProj_rename, rename]

section UnpackNoDec

omit [DecidableEq S.Srt]

mutual
theorem unpackTermAt?_packTermWith :
    ∀ {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
      {env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)}
      {envVar : Var Δ_env none}
      {unLoc : ∀ s, Var Δ_env (some s) → Var Δ s}
      {unAmb : ∀ s, ℕ → Option (Var Δ s)}
      (_ : PackUnpackPair env envVar unLoc unAmb) {s : S.Srt} (t : Term S Δ s),
      unpackTermAt? envVar unLoc unAmb (packTermWith env t) = some t
  | _, _, _, _, _, _, hPair, s, .var v => hPair.1 s v
  | _, _, _, _, _, _, hPair, _, .op o args => by
      rw [packTermWith, unpackTermAt?_obj, unpackArgsAt?_packArgsWith hPair (S.arity o) args]
      rfl

theorem unpackArgsAt?_packArgsWith :
    ∀ {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
      {env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)}
      {envVar : Var Δ_env none}
      {unLoc : ∀ s, Var Δ_env (some s) → Var Δ s}
      {unAmb : ∀ s, ℕ → Option (Var Δ s)}
      (_ : PackUnpackPair env envVar unLoc unAmb) (as : List (List S.Srt × S.Srt))
      (args : Args S as Δ),
      unpackArgsAt? envVar unLoc unAmb as (packArgsWith env args) = some args
  | _, _, _, _, _, _, _, [], .nil => unpackArgsAt?_nil _ _ _
  | _, _, _, _, _, _, hPair, (bs, _) :: as', .cons hd tl => by
      rw [packArgsWith, unpackArgsAt?_cons,
        unpackTermAt?_packTermWith (packUnpackPair_lift hPair bs) hd,
        unpackArgsAt?_packArgsWith hPair as' tl]
end

mutual
theorem packTermWith_of_unpackTermAt?_some :
    ∀ {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
      {env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)}
      {envVar : Var Δ_env none}
      {unLoc : ∀ s, Var Δ_env (some s) → Var Δ s}
      {unAmb : ∀ s, ℕ → Option (Var Δ s)}
      (_ : PackUnpackPair env envVar unLoc unAmb) {s : S.Srt}
      {u : Term (envSig S) Δ_env (some s)} {t : Term S Δ s},
      unpackTermAt? envVar unLoc unAmb u = some t → packTermWith env t = u
  | _, _, _, _, _, _, hPair, s, .var w, t, h => by
      rw [unpackTermAt?_var] at h
      have ht := Option.some.inj h
      subst ht
      exact hPair.2.1 s w
  | _, _, _, envVar, unLoc, unAmb, hPair, s, .op o args, t, h => by
      rw [unpackTermAt?] at h
      split at h <;> rename_i hView
      · rename_i e
        cases hCnt : countParentChain? envVar e with
        | none => simp [hCnt] at h
        | some k =>
            simp only [hCnt] at h
            cases hAmb : unAmb s k with
            | none => simp [hAmb] at h
            | some y =>
                rw [hAmb, Option.map_some] at h
                have ht := Option.some.inj h
                subst ht
                have heEq := countParentChain?_eq_some envVar hCnt
                cases o with
                | obj _ => cases hView
                | fVar _ =>
                    match args with
                    | .cons e₁ .nil =>
                        have he : e₁ = e := SomeOpView.fVar.inj hView
                        subst he
                        rw [heEq]
                        exact hPair.2.2 s k y hAmb
      · rename_i o' a
        have _ : argsNodes a < termNodes (Term.op (S := envSig S) o args) := by
          have h1 := argsNodes_viewSomeOp_obj hView
          simp only [termNodes]; omega
        cases hArgs : unpackArgsAt? envVar unLoc unAmb (S.arity o') a with
        | none => rw [hArgs] at h; cases h
        | some a' =>
            rw [hArgs, Option.map_some] at h
            have ht := Option.some.inj h
            subst ht
            have hPack := packArgsWith_of_unpackArgsAt?_some hPair (S.arity o') hArgs
            cases o with
            | fVar _ =>
                match args with
                | .cons _ .nil => cases hView
            | obj o'' =>
                simp only [viewSomeOp_obj, SomeOpView.obj.injEq] at hView
                rcases hView with ⟨rfl, hA⟩
                rw [← eq_of_heq hA] at hPack
                exact congrArg (Term.op (S := envSig S) (.obj o'')) hPack
termination_by _ _ _ _ _ _ _ _ u _ _ => termNodes u

theorem packArgsWith_of_unpackArgsAt?_some :
    ∀ {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
      {env : (s : S.Srt) → Var Δ s → Term (envSig S) Δ_env (some s)}
      {envVar : Var Δ_env none}
      {unLoc : ∀ s, Var Δ_env (some s) → Var Δ s}
      {unAmb : ∀ s, ℕ → Option (Var Δ s)}
      (_ : PackUnpackPair env envVar unLoc unAmb) (as : List (List S.Srt × S.Srt))
      {args : Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) Δ_env}
      {args' : Args S as Δ},
      unpackArgsAt? envVar unLoc unAmb as args = some args' → packArgsWith env args' = args
  | _, _, _, _, _, _, _, [], .nil, _, h => by
      rw [unpackArgsAt?_nil] at h
      have h' := Option.some.inj h
      subst h'
      rfl
  | _, _, _, envVar, unLoc, unAmb, hPair, (bs, _) :: as', .cons hd tl, args', h => by
      rw [unpackArgsAt?_cons] at h
      cases hHd : unpackTermAt? (weakenVar (bs.map some) envVar)
          (liftUnLoc unLoc bs) (liftUnAmb unAmb bs) hd with
      | none => simp [hHd] at h
      | some hd' =>
          cases hTl : unpackArgsAt? envVar unLoc unAmb as' tl with
          | none => simp [hHd, hTl] at h
          | some tl' =>
              simp only [hHd, hTl] at h
              have h' := Option.some.inj h
              subst h'
              have _ : termNodes hd < argsNodes (Args.cons hd tl) := by simp only [argsNodes]; omega
              have _ : argsNodes tl < argsNodes (Args.cons hd tl) := by simp only [argsNodes]; omega
              exact congrArg₂ Args.cons
                (packTermWith_of_unpackTermAt?_some (packUnpackPair_lift hPair bs) hHd)
                (packArgsWith_of_unpackArgsAt?_some hPair as' hTl)
termination_by _ _ _ _ _ _ _ _ args _ _ => argsNodes args
end

end UnpackNoDec

/-- Eliminator for the empty type `Var [none] (some s)`. -/
def noSomeVarInSingleEnv {Γ : Ctx S} (s : S.Srt) (w : Var [none] (some s)) : Var Γ s :=
  match w with
  | .succ w' => nomatch w'

/-- Base `PackUnpackPair` for `frameEnv Γ` at closed context `[none]`. -/
theorem packUnpackPair_frameEnv (Γ : Ctx S) :
    PackUnpackPair (frameEnv Γ) (.zero : Var [none] none)
      (noSomeVarInSingleEnv (Γ := Γ))
      (fun s k => varAtDepth? Γ k s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s v
    simp only [frameEnv, fProj, unpackTermAt?_fVar, countParentChain?_fParentN,
      varAtDepth?_varDepth, Option.map_some]
  · intro s w
    cases w with
    | succ w' => exact nomatch w'
  · intro s k v hv
    have hDepth : varDepth v = k := by
      induction Γ generalizing k with
      | nil => cases hv
      | cons b rest ih =>
          cases k with
          | zero =>
              simp only [varAtDepth?] at hv
              split_ifs at hv with h
              subst h
              have hv' := Option.some.inj hv
              subst hv'
              rfl
          | succ k' =>
              simp only [varAtDepth?] at hv
              cases h0 : varAtDepth? rest k' s with
              | none => rw [h0] at hv; cases hv
              | some w =>
                  rw [h0, Option.map_some] at hv
                  have hv' := Option.some.inj hv
                  subst hv'
                  simp only [varDepth, ih k' w h0]
    simp only [frameEnv, hDepth]

/-- Canonical unpacker for `packTermUnder bs` at any ambient context `Γ`. -/
def unpackTermUnder? (Γ bs : Ctx S) {s : S.Srt}
    (u : Term (envSig S) (bs.map some ++ [none]) (some s)) : Option (Term S (bs ++ Γ) s) :=
  unpackTermAt? (weakenVar (bs.map some) .zero)
    (liftUnLoc (noSomeVarInSingleEnv (Γ := Γ)) bs)
    (liftUnAmb (fun s k => varAtDepth? Γ k s) bs) u

theorem unpackTermUnder?_packTermUnder (Γ bs : Ctx S) {s : S.Srt} (t : Term S (bs ++ Γ) s) :
    unpackTermUnder? Γ bs (packTermUnder bs t) = some t :=
  unpackTermAt?_packTermWith (packUnpackPair_lift (packUnpackPair_frameEnv Γ) bs) t

theorem packTermUnder_of_unpackTermUnder?_some (Γ bs : Ctx S) {s : S.Srt}
    {u : Term (envSig S) (bs.map some ++ [none]) (some s)} {t : Term S (bs ++ Γ) s}
    (h : unpackTermUnder? Γ bs u = some t) :
    packTermUnder bs t = u :=
  packTermWith_of_unpackTermAt?_some (packUnpackPair_lift (packUnpackPair_frameEnv Γ) bs) h

/-- **Exact Injectivity of Depth-Independent Packaging (`packTerm_injective`)**:
At EVERY binder depth `d = Γ.length`, `packTerm : Term S Γ s → EnvTerm S s` is injective. -/
theorem packTerm_injective {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : Term S Γ s}
    (h : packTerm t₁ = packTerm t₂) : t₁ = t₂ := by
  have h1 := unpackTermUnder?_packTermUnder Γ [] t₁
  have h2 := unpackTermUnder?_packTermUnder Γ [] t₂
  change unpackTermUnder? Γ [] (packTerm t₁) = some t₁ at h1
  change unpackTermUnder? Γ [] (packTerm t₂) = some t₂ at h2
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem packTermUnder_injective (bs : Ctx S) {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : Term S (bs ++ Γ) s}
    (h : packTermUnder bs t₁ = packTermUnder bs t₂) : t₁ = t₂ := by
  have h1 := unpackTermUnder?_packTermUnder Γ bs t₁
  have h2 := unpackTermUnder?_packTermUnder Γ bs t₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! #### Cast-Free Closed-Context Pattern Instantiation & Exact Miller Matching -/

/-- Closed-context packaged metavariable assignment: each metavariable `i` of arity `(deps, r)`
receives a body in `Term (envSig S) (deps.map some ++ [none]) (some r)` — completely
independent of any ambient binder depth `d = Γ.length`! -/
abbrev EnvAssign (S : Signature) (M : List (MetaArity S)) : Type :=
  (i : Fin M.length) → Term (envSig S) ((M.get i).1.map some ++ [none]) (some (M.get i).2)

/-- Package any contextual assignment `body : ContextualAssignment S M Γ` (at arbitrary
depth `Γ.length`) into a closed-context `EnvAssign S M`. -/
def packAssign {M : List (MetaArity S)} {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    EnvAssign S M :=
  fun i => packTermUnder (M.get i).1 (body i)

/-- Build the substitution `Sub (envSig S) (deps.map some ++ [none]) Δ_env` feeding packaged
metavariable arguments and the single frame term `eTerm`. -/
def joinEnvSub {Δ_env : Ctx (envSig S)} :
    (deps : Ctx S) →
    Args (envSig S) (deps.map fun b => ([], some b)) Δ_env →
    Term (envSig S) Δ_env none →
    Sub (envSig S) (deps.map some ++ [none]) Δ_env
  | [], .nil, eTerm => fun _ v => match v with | .zero => eTerm
  | _ :: rest, .cons hd tl, eTerm => fun r v => match v with
      | .zero => hd
      | .succ w => joinEnvSub rest tl eTerm r w

/-- Lift a local pattern-variable map under object binders `bs`. -/
def liftPatLoc {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (loc : (s : S.Srt) → Var Δ s → Var Δ_env (some s)) :
    (bs : Ctx S) → (s : S.Srt) → Var (bs ++ Δ) s → Var (bs.map some ++ Δ_env) (some s)
  | [], s, v => loc s v
  | _ :: _, _, .zero => .zero
  | _ :: bs, s, .succ w => .succ (liftPatLoc loc bs s w)

mutual
/-- Closed-context instantiation of any schema term `u : Term (withMetas S M) Δ s` under
an `EnvAssign S M`, threading only the single frame variable `envVar` (zero casts!). -/
def instEnvWith {M : List (MetaArity S)} {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (σ : EnvAssign S M) (envVar : Var Δ_env none)
    (loc : (s : S.Srt) → Var Δ s → Var Δ_env (some s)) :
    {s : S.Srt} → Term (withMetas S M) Δ s → Term (envSig S) Δ_env (some s)
  | s, .var v => .var (loc s v)
  | _, .op (.inl o) args =>
      Term.op (S := envSig S) (.obj o) (instEnvArgsWith σ envVar loc args)
  | _, .op (.inr (.mk i)) args =>
      Mettapedia.OSLF.Binding.bind
        (joinEnvSub (M.get i).1 (instEnvMetaArgsWith σ envVar loc (M.get i).1 args) (.var envVar))
        (σ i)
termination_by _ u => termNodes u
decreasing_by all_goals simp [termNodes]

def instEnvArgsWith {M : List (MetaArity S)} {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (σ : EnvAssign S M) (envVar : Var Δ_env none)
    (loc : (s : S.Srt) → Var Δ s → Var Δ_env (some s)) :
    {as : List (List S.Srt × S.Srt)} → Args (withMetas S M) as Δ →
      Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) Δ_env
  | _, .nil => .nil
  | _, .cons (bs := bs) hd tl =>
      .cons (instEnvWith σ (weakenVar (bs.map some) envVar) (liftPatLoc loc bs) hd)
        (instEnvArgsWith σ envVar loc tl)
termination_by _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]

def instEnvMetaArgsWith {M : List (MetaArity S)} {Δ : Ctx S} {Δ_env : Ctx (envSig S)}
    (σ : EnvAssign S M) (envVar : Var Δ_env none)
    (loc : (s : S.Srt) → Var Δ s → Var Δ_env (some s)) :
    (deps : Ctx S) → Args (withMetas S M) (deps.map fun b => ([], b)) Δ →
      Args (envSig S) (deps.map fun b => ([], some b)) Δ_env
  | [], .nil => .nil
  | _ :: rest, .cons hd tl =>
      .cons (instEnvWith σ envVar loc hd) (instEnvMetaArgsWith σ envVar loc rest tl)
termination_by _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

/-- Closed-context instantiation of a schema term under local binders `Ξ` at `[none]`. -/
def instEnvUnder {M : List (MetaArity S)} (Ξ : Ctx S) (σ : EnvAssign S M) {s : S.Srt}
    (u : Term (withMetas S M) Ξ s) :
    Term (envSig S) (Ξ.map some ++ [none]) (some s) :=
  instEnvWith σ (weakenVar (Ξ.map some) .zero)
    (fun _ v => injPrefix (S := envSig S) (Ξ.map some) (mapVarSome v)) u

/-- Closed-context instantiation of a closed-in-object-variables schema term at `[none]`. -/
def instEnvClosed {M : List (MetaArity S)} (σ : EnvAssign S M) {s : S.Srt}
    (u : Term (withMetas S M) [] s) : EnvTerm S s :=
  instEnvUnder [] σ u

/-- Extract a variable in `deps` from a `some s`-sorted variable in `deps.map some ++ [none]`. -/
def unmapLocalSome : (bs : Ctx S) → {s : S.Srt} → Var (bs.map some ++ [none]) (some s) → Var bs s
  | [], _, .succ w => nomatch w
  | _ :: _, _, .zero => .zero
  | _ :: rest, _, .succ w => .succ (unmapLocalSome rest w)

/-- Package an injective Miller spine `p : RenInj S deps Ξ` into a renaming on `envSig S`
sending `deps.map some` via `p` and mapping the frame variable `env` to `envVar`. -/
def packSpineRen {deps Ξ : Ctx S} {Δe : Ctx (envSig S)}
    (envVar : Var Δe none) (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
    (p : RenInj S deps Ξ) : Ren (envSig S) (deps.map some ++ [none]) Δe
  | some s, z => loc s (p.toFun s (unmapLocalSome deps z))
  | none, _ => envVar

section PackMatchBridge

omit [DecidableEq S.Srt]

private theorem joinEnvSub_liftPackEnv {Γ Δ' : Ctx S} {Δ_env : Ctx (envSig S)}
    (envVar : Var Δ_env none) :
    ∀ (deps : Ctx S)
      (a : Args (envSig S) (deps.map fun b => ([], some b)) Δ_env)
      (argSub : Sub S deps Δ')
      (env : (r : S.Srt) → Var Δ' r → Term (envSig S) Δ_env (some r))
      (ambSub : Sub S Γ Δ')
      (_ : ∀ r (v : Var deps r),
        joinEnvSub deps a (.var envVar) (some r)
            (injPrefix (S := envSig S) (deps.map some) (mapVarSome v)) =
          packTermWith env (argSub r v))
      (_ : ∀ r (y : Var Γ r), packTermWith env (ambSub r y) = fProj r (varDepth y) (.var envVar))
      (r : S.Srt) (z : Var (deps ++ Γ) r),
      Mettapedia.OSLF.Binding.bind (joinEnvSub deps a (.var envVar))
        (liftPackEnv (frameEnv Γ) deps r z) =
        packTermWith env (ContextualAssignment.joinSub argSub ambSub r z) := by
  intro deps
  induction deps with
  | nil =>
      intro a argSub env ambSub _ hAmb r z
      cases a
      simp only [liftPackEnv, frameEnv, fProj_bind, ContextualAssignment.joinSub]
      exact (hAmb r z).symm
  | cons b rest ih =>
      intro a argSub env ambSub hArg hAmb r z
      cases a with
      | cons hd tl =>
          cases z with
          | zero =>
              have h0 := hArg b .zero
              exact h0
          | succ w =>
              simp only [liftPackEnv, weaken, bind_rename]
              have hSub : (fun s' v' => joinEnvSub (b :: rest) (.cons hd tl) (.var envVar) s' (.succ v')) =
                  joinEnvSub rest tl (.var envVar) := rfl
              rw [hSub]
              exact ih tl (fun r' w' => argSub r' (.succ w')) env ambSub
                (fun r' w' => hArg r' (.succ w')) hAmb r w

private theorem packEnv_lift {Ξ Γ Δ : Ctx S} {Δe : Ctx (envSig S)}
    (P : CtxPartition S Ξ Γ Δ) (envVar : Var Δe none)
    (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
    (env : (r : S.Srt) → Var Δ r → Term (envSig S) Δe (some r))
    (hLoc : ∀ r (x : Var Ξ r), env r (P.inLocal r x) = Term.var (loc r x))
    (hAmb : ∀ r (y : Var Γ r), env r (P.inAmbient r y) = fProj r (varDepth y) (.var envVar))
    (bs : Ctx S) :
    (∀ r (x : Var (bs ++ Ξ) r),
      liftPackEnv env bs r ((P.lift bs).inLocal r x) = Term.var (liftPatLoc loc bs r x)) ∧
    (∀ r (y : Var Γ r),
      liftPackEnv env bs r ((P.lift bs).inAmbient r y) =
        fProj r (varDepth y) (.var (weakenVar (bs.map some) envVar))) := by
  induction bs with
  | nil => exact ⟨hLoc, hAmb⟩
  | cons b rest ih =>
      refine ⟨fun r x => ?_, fun r y => ?_⟩
      · cases x with
        | zero => rfl
        | succ w =>
            simp only [CtxPartition.lift, liftRen, liftPackEnv, liftPatLoc, weaken]
            have h1 := ih.1 r w
            simp only [CtxPartition.lift] at h1
            rw [h1]; rfl
      · simp only [CtxPartition.lift, weakenVar, liftPackEnv, weaken]
        have h2 := ih.2 r y
        simp only [CtxPartition.lift] at h2
        rw [h2, fProj_rename, rename]
        rfl

mutual
private theorem instEnvWith_packAssign {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) :
    ∀ {Ξ Δ : Ctx S} {Δe : Ctx (envSig S)} {s : S.Srt}
      (P : CtxPartition S Ξ Γ Δ) (envVar : Var Δe none)
      (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
      (env : (r : S.Srt) → Var Δ r → Term (envSig S) Δe (some r))
      (_ : ∀ r (x : Var Ξ r), env r (P.inLocal r x) = Term.var (loc r x))
      (_ : ∀ r (y : Var Γ r), env r (P.inAmbient r y) = fProj r (varDepth y) (.var envVar))
      (u : Term (withMetas S M) Ξ s),
      instEnvWith (packAssign body) envVar loc u =
        packTermWith env (ContextualAssignment.instantiate body P.ambientSub P.localSub u)
  | _, _, _, _, P, _, _, env, hLoc, _, .var x => by
      simp only [instEnvWith, ContextualAssignment.instantiate]
      exact (hLoc _ x).symm
  | _, _, _, _, P, envVar, loc, env, hLoc, hAmb, .op (.inl o) args => by
      simp only [instEnvWith, ContextualAssignment.instantiate, packTermWith,
        instEnvArgsWith_packAssign body P envVar loc env hLoc hAmb args]
  | _, _, _, _, P, envVar, loc, env, hLoc, hAmb, .op (.inr (.mk i)) args => by
      simp only [instEnvWith, ContextualAssignment.instantiate, ContextualAssignment.apply,
        packAssign, packTermUnder, bind_packTermWith, packTermWith_bind]
      congr 1
      funext r z
      exact joinEnvSub_liftPackEnv envVar (M.get i).1
        (instEnvMetaArgsWith (packAssign body) envVar loc (M.get i).1 args)
        (argsToSub (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args))
        env P.ambientSub
        (instEnvMetaArgsWith_packAssign body P envVar loc env hLoc hAmb (M.get i).1 args)
        (fun r' y' => hAmb r' y') r z
termination_by _ _ _ _ _ _ _ _ _ _ u => termNodes u
decreasing_by all_goals simp [termNodes]

private theorem instEnvArgsWith_packAssign {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Δ : Ctx S} {Δe : Ctx (envSig S)}
      (P : CtxPartition S Ξ Γ Δ) (envVar : Var Δe none)
      (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
      (env : (r : S.Srt) → Var Δ r → Term (envSig S) Δe (some r))
      (_ : ∀ r (x : Var Ξ r), env r (P.inLocal r x) = Term.var (loc r x))
      (_ : ∀ r (y : Var Γ r), env r (P.inAmbient r y) = fProj r (varDepth y) (.var envVar))
      (args : Args (withMetas S M) as Ξ),
      instEnvArgsWith (packAssign body) envVar loc args =
        packArgsWith env (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args)
  | _, _, _, _, _, _, _, _, _, _, .nil => by
      simp only [instEnvArgsWith, ContextualAssignment.instantiateArgs, packArgsWith]
  | _, _, _, _, P, envVar, loc, env, hLoc, hAmb, .cons (bs := bs) hd tl => by
      have hLift := packEnv_lift P envVar loc env hLoc hAmb bs
      simp only [instEnvArgsWith, ContextualAssignment.instantiateArgs, packArgsWith]
      apply congrArg₂ Args.cons
      · rw [P.weakenSub_ambientSub bs, P.liftSub_localSub bs]
        exact instEnvWith_packAssign body (P.lift bs) (weakenVar (bs.map some) envVar)
          (liftPatLoc loc bs) (liftPackEnv env bs) hLift.1 hLift.2 hd
      · exact instEnvArgsWith_packAssign body P envVar loc env hLoc hAmb tl
termination_by _ _ _ _ _ _ _ _ _ _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]

private theorem instEnvMetaArgsWith_packAssign {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) :
    ∀ {Ξ Δ : Ctx S} {Δe : Ctx (envSig S)}
      (P : CtxPartition S Ξ Γ Δ) (envVar : Var Δe none)
      (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
      (env : (r : S.Srt) → Var Δ r → Term (envSig S) Δe (some r))
      (_ : ∀ r (x : Var Ξ r), env r (P.inLocal r x) = Term.var (loc r x))
      (_ : ∀ r (y : Var Γ r), env r (P.inAmbient r y) = fProj r (varDepth y) (.var envVar))
      (deps : Ctx S) (args : Args (withMetas S M) (deps.map fun b => ([], b)) Ξ)
      (r : S.Srt) (v : Var deps r),
      joinEnvSub deps (instEnvMetaArgsWith (packAssign body) envVar loc deps args) (.var envVar)
        (some r) (injPrefix (S := envSig S) (deps.map some) (mapVarSome v)) =
      packTermWith env
        (argsToSub (ContextualAssignment.instantiateArgs body P.ambientSub P.localSub args) r v)
  | _, _, _, _, _, _, _, _, _, [], .nil, _, v => nomatch v
  | _, _, _, P, envVar, loc, env, hLoc, hAmb, _ :: rest, .cons hd tl, r, v => by
      cases v with
      | zero =>
          simp only [instEnvMetaArgsWith, joinEnvSub, ContextualAssignment.instantiateArgs,
            argsToSub, ContextualAssignment.weakenSub_nil, liftSub]
          exact instEnvWith_packAssign body P envVar loc env hLoc hAmb hd
      | succ w =>
          simp only [instEnvMetaArgsWith, joinEnvSub, ContextualAssignment.instantiateArgs,
            argsToSub]
          exact instEnvMetaArgsWith_packAssign body P envVar loc env hLoc hAmb rest tl r w
termination_by _ _ _ _ _ _ _ _ _ _ args _ _ => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

/-- **Exact Instantiation Commutation (`instEnvUnder_packAssign`)**:
For EVERY binder depth `Γ.length` (`Γ : Ctx S`), EVERY local scope `Ξ`, EVERY contextual
assignment `body : ContextualAssignment S M Γ`, and EVERY schema term `u`:
closed-context instantiation under `packAssign body` equals `packTermUnder Ξ (instAt body u)`. -/
theorem instEnvUnder_packAssign {M : List (MetaArity S)} {Ξ Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s : S.Srt} (u : Term (withMetas S M) Ξ s) :
    instEnvUnder Ξ (packAssign body) u = packTermUnder Ξ (instAt body u) := by
  have hLocStd : ∀ (Δl : Ctx S) r (x : Var Δl r),
      liftPackEnv (frameEnv Γ) Δl r ((CtxPartition.std Δl Γ).inLocal r x) =
        Term.var (injPrefix (S := envSig S) (Δl.map some) (mapVarSome x)) := by
    intro Δl
    induction Δl with
    | nil => intro _ x; exact nomatch x
    | cons _ rest ih =>
        intro r x
        cases x with
        | zero => rfl
        | succ w =>
            change weaken (liftPackEnv (frameEnv Γ) rest r ((CtxPartition.std rest Γ).inLocal r w)) = _
            rw [ih r w]; rfl
  have hAmbStd : ∀ (Δl : Ctx S) r (y : Var Γ r),
      liftPackEnv (frameEnv Γ) Δl r ((CtxPartition.std Δl Γ).inAmbient r y) =
        fProj r (varDepth y) (.var (weakenVar (Δl.map some) .zero)) := by
    intro Δl
    induction Δl with
    | nil => intro _ _; rfl
    | cons _ rest ih =>
        intro r y
        change weaken (liftPackEnv (frameEnv Γ) rest r ((CtxPartition.std rest Γ).inAmbient r y)) = _
        rw [ih r y]; simp only [weaken, fProj_rename, rename]; rfl
  exact instEnvWith_packAssign body (CtxPartition.std Ξ Γ) (weakenVar (Ξ.map some) .zero)
    (fun _ v => injPrefix (S := envSig S) (Ξ.map some) (mapVarSome v))
    (liftPackEnv (frameEnv Γ) Ξ) (hLocStd Ξ) (hAmbStd Ξ) u

theorem instEnvClosed_packAssign {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) {s : S.Srt} (u : Term (withMetas S M) [] s) :
    instEnvClosed (packAssign body) u = packTerm (instClosed body u) := by
  have h := instEnvUnder_packAssign (Ξ := []) body u
  simpa only [instEnvClosed, packTerm, packTermUnder, liftPackEnv, instAt_nil] using h

private theorem joinEnvSub_varSpine {M : List (MetaArity S)} {deps Ξ : Ctx S} {Δe : Ctx (envSig S)}
    (σ : EnvAssign S M) (envVar : Var Δe none)
    (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
    (p : RenInj S deps Ξ) :
    ∀ (args : Args (withMetas S M) (deps.map fun b => ([], b)) Ξ),
      (∀ s (v : Var deps s), argsToSub args s v = Term.var (S := withMetas S M) (p.toFun s v)) →
      joinEnvSub deps (instEnvMetaArgsWith σ envVar loc deps args) (.var envVar) =
        fun r z => Term.var (packSpineRen envVar loc p r z) := by
  induction deps with
  | nil =>
      intro args _
      cases args
      funext r z
      cases z with
      | zero => simp only [instEnvMetaArgsWith, joinEnvSub, packSpineRen]
      | succ w => exact nomatch w
  | cons b rest ih =>
      intro args hp
      cases args with
      | cons hd tl =>
          have hHd : hd = Term.var (S := withMetas S M) (p.toFun b .zero) := hp b .zero
          subst hHd
          have hTail := ih (p := p.tail) tl (fun s w => hp s (.succ w))
          funext r z
          cases z with
          | zero => simp only [instEnvMetaArgsWith, instEnvWith, joinEnvSub, packSpineRen, unmapLocalSome]
          | succ w =>
              have hRec := congrFun (congrFun hTail r) w
              cases r with
              | none =>
                  simpa only [instEnvMetaArgsWith, instEnvWith, joinEnvSub, packSpineRen] using hRec
              | some s =>
                  simpa only [instEnvMetaArgsWith, instEnvWith, joinEnvSub, packSpineRen,
                    unmapLocalSome, RenInj.tail] using hRec

private theorem packSpineRen_injective {deps Ξ : Ctx S} {Δe : Ctx (envSig S)}
    (envVar : Var Δe none) (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
    (hLocInj : ∀ r, Function.Injective (loc r)) (p : RenInj S deps Ξ) :
    ∀ r, Function.Injective (packSpineRen envVar loc p r) := by
  have hUnmapInj : ∀ (bs : Ctx S) (s : S.Srt), Function.Injective (unmapLocalSome bs (s := s)) := by
    intro bs
    induction bs with
    | nil => intro _ v; cases v with | succ w => exact nomatch w
    | cons _ rest ih =>
        intro s v₁ v₂ h
        cases v₁ with
        | zero =>
            cases v₂ with
            | zero => rfl
            | succ _ => cases h
        | succ w₁ =>
            cases v₂ with
            | zero => cases h
            | succ w₂ => exact congrArg Var.succ (ih s (Var.succ.inj h))
  intro r z₁ z₂ h
  cases r with
  | none =>
      have hUnique : ∀ (bs : Ctx S) (a b : Var (bs.map some ++ [none]) none), a = b := by
        intro bs
        induction bs with
        | nil =>
            intro a b
            cases a with
            | zero => cases b with | zero => rfl | succ w => exact nomatch w
            | succ w => exact nomatch w
        | cons _ rest ih =>
            intro a b
            cases a with
            | succ a' => cases b with | succ b' => exact congrArg Var.succ (ih a' b')
      exact hUnique deps z₁ z₂
  | some s =>
      exact hUnmapInj deps s (p.toFun_injective s (hLocInj s h))

private theorem packSpineRen_bottom {deps Ξ : Ctx S} {Δe : Ctx (envSig S)}
    (envVar : Var Δe none) (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
    (p : RenInj S deps Ξ) :
    packSpineRen envVar loc p none
      (weakenVar (S := envSig S) (deps.map some) (Var.zero (Γ := ([] : Ctx (envSig S))))) = envVar :=
  rfl

mutual
private theorem unpack_of_rename_packTermWith :
    ∀ {Δ₁ Δ₂ : Ctx S} {Δe₁ Δe₂ : Ctx (envSig S)}
      {env₁ : (s : S.Srt) → Var Δ₁ s → Term (envSig S) Δe₁ (some s)}
      {envVar₁ : Var Δe₁ none}
      {unLoc₁ : ∀ s, Var Δe₁ (some s) → Var Δ₁ s}
      {unAmb₁ : ∀ s, ℕ → Option (Var Δ₁ s)}
      {env₂ : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δe₂ (some s)}
      {envVar₂ : Var Δe₂ none}
      {unLoc₂ : ∀ s, Var Δe₂ (some s) → Var Δ₂ s}
      {unAmb₂ : ∀ s, ℕ → Option (Var Δ₂ s)}
      (_ : PackUnpackPair env₁ envVar₁ unLoc₁ unAmb₁)
      (_ : PackUnpackPair env₂ envVar₂ unLoc₂ unAmb₂)
      (ρ : Ren (envSig S) Δe₁ Δe₂)
      (_ : ∀ r, Function.Injective (ρ r))
      (_ : ρ none envVar₁ = envVar₂)
      (_ : ∀ s k, (unAmb₂ s k).isSome = true → (unAmb₁ s k).isSome = true)
      {s : S.Srt} (u : Term (envSig S) Δe₁ (some s)) (t : Term S Δ₂ s),
      rename ρ u = packTermWith env₂ t →
      (unpackTermAt? envVar₁ unLoc₁ unAmb₁ u).isSome = true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .var w, _, _ => by
      rw [unpackTermAt?_var]; rfl
  | _, _, _, _, _, envVar₁, unLoc₁, unAmb₁, _, envVar₂, unLoc₂, unAmb₂,
      _, hP₂, ρ, hInj, hEV, hAA, s, .op (.fVar _) (.cons e .nil), t, hRen => by
      have hU2 : unpackTermAt? envVar₂ unLoc₂ unAmb₂
          (rename ρ (.op (.fVar s) (.cons e .nil))) = some t := by
        rw [hRen]; exact unpackTermAt?_packTermWith hP₂ t
      simp only [rename, renameArgs, liftRen, unpackTermAt?_fVar] at hU2
      rw [← hEV, countParentChain?_rename ρ hInj envVar₁ e] at hU2
      cases hCnt : countParentChain? envVar₁ e with
      | none => rw [hCnt] at hU2; cases hU2
      | some k =>
          simp only [hCnt] at hU2
          have hSome2 : (unAmb₂ s k).isSome = true := by
            cases h2 : unAmb₂ s k with
            | none => rw [h2] at hU2; cases hU2
            | some _ => rfl
          rw [unpackTermAt?_fVar, hCnt, Option.isSome_map]
          exact hAA s k hSome2
  | _, _, _, _, _, envVar₁, unLoc₁, unAmb₁, env₂, envVar₂, unLoc₂, unAmb₂,
      hP₁, hP₂, ρ, hInj, hEV, hAA, s, .op (.obj o') args, t, hRen => by
      cases t with
      | var y =>
          have hU2 := hP₂.1 s y
          change rename ρ (.op (.obj o') args) = env₂ s y at hRen
          rw [← hRen, rename, unpackTermAt?_obj] at hU2
          cases hA : unpackArgsAt? envVar₂ unLoc₂ unAmb₂ (S.arity o') (renameArgs ρ args) with
          | none => rw [hA] at hU2; cases hU2
          | some _ => rw [hA] at hU2; cases Option.some.inj hU2
      | op o'' targs =>
          simp only [rename, packTermWith] at hRen
          have hOpEq : o' = o'' := EnvOp.obj.inj (Term.op.inj hRen).1
          subst hOpEq
          have hArgsEq : renameArgs ρ args = packArgsWith env₂ targs :=
            eq_of_heq (Term.op.inj hRen).2
          rw [unpackTermAt?_obj, Option.isSome_map]
          exact unpackArgs_of_renameArgs_packArgsWith hP₁ hP₂ ρ hInj hEV hAA
            (S.arity o') args targs hArgsEq
termination_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u _ _ => termNodes u
decreasing_by simp [termNodes]

private theorem unpackArgs_of_renameArgs_packArgsWith :
    ∀ {Δ₁ Δ₂ : Ctx S} {Δe₁ Δe₂ : Ctx (envSig S)}
      {env₁ : (s : S.Srt) → Var Δ₁ s → Term (envSig S) Δe₁ (some s)}
      {envVar₁ : Var Δe₁ none}
      {unLoc₁ : ∀ s, Var Δe₁ (some s) → Var Δ₁ s}
      {unAmb₁ : ∀ s, ℕ → Option (Var Δ₁ s)}
      {env₂ : (s : S.Srt) → Var Δ₂ s → Term (envSig S) Δe₂ (some s)}
      {envVar₂ : Var Δe₂ none}
      {unLoc₂ : ∀ s, Var Δe₂ (some s) → Var Δ₂ s}
      {unAmb₂ : ∀ s, ℕ → Option (Var Δ₂ s)}
      (_ : PackUnpackPair env₁ envVar₁ unLoc₁ unAmb₁)
      (_ : PackUnpackPair env₂ envVar₂ unLoc₂ unAmb₂)
      (ρ : Ren (envSig S) Δe₁ Δe₂)
      (_ : ∀ r, Function.Injective (ρ r))
      (_ : ρ none envVar₁ = envVar₂)
      (_ : ∀ s k, (unAmb₂ s k).isSome = true → (unAmb₁ s k).isSome = true)
      (as : List (List S.Srt × S.Srt))
      (args : Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) Δe₁)
      (targs : Args S as Δ₂),
      renameArgs ρ args = packArgsWith env₂ targs →
      (unpackArgsAt? envVar₁ unLoc₁ unAmb₁ as args).isSome = true
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [], .nil, .nil, _ => by
      rw [unpackArgsAt?_nil]; rfl
  | _, _, _, _, _, envVar₁, unLoc₁, unAmb₁, _, envVar₂, unLoc₂, unAmb₂,
      hP₁, hP₂, ρ, hInj, hEV, hAA, (bs, _) :: as', .cons hd tl, .cons thd ttl, hEq => by
      have hp := Args.cons.inj hEq
      have hLiftEV : liftRen ρ (bs.map some) none (weakenVar (bs.map some) envVar₁) =
          weakenVar (bs.map some) envVar₂ := by
        rw [liftRen_weakenVar, hEV]
      have hLiftAA : ∀ s k, (liftUnAmb unAmb₂ bs s k).isSome = true →
          (liftUnAmb unAmb₁ bs s k).isSome = true := by
        intro s k h
        simp only [liftUnAmb, Option.isSome_map] at h ⊢
        exact hAA s k h
      have hHd := unpack_of_rename_packTermWith (packUnpackPair_lift hP₁ bs)
        (packUnpackPair_lift hP₂ bs) (liftRen ρ (bs.map some)) (liftRen_injective hInj (bs.map some))
        hLiftEV hLiftAA hd thd hp.1
      have hTl := unpackArgs_of_renameArgs_packArgsWith hP₁ hP₂ ρ hInj hEV hAA as' tl ttl hp.2
      rw [unpackArgsAt?_cons]
      cases h1 : unpackTermAt? (weakenVar (bs.map some) envVar₁) (liftUnLoc unLoc₁ bs) (liftUnAmb unAmb₁ bs) hd with
      | none => rw [h1] at hHd; cases hHd
      | some _ =>
          cases h2 : unpackArgsAt? envVar₁ unLoc₁ unAmb₁ as' tl with
          | none => rw [h2] at hTl; cases hTl
          | some _ => rfl
termination_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ args _ _ => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

private theorem liftPatLoc_injective {Δ : Ctx S} {Δe : Ctx (envSig S)}
    {loc : (r : S.Srt) → Var Δ r → Var Δe (some r)}
    (hInj : ∀ r, Function.Injective (loc r)) :
    ∀ (bs : Ctx S) (r : S.Srt), Function.Injective (liftPatLoc loc bs r)
  | [], r => hInj r
  | _ :: bs, r => by
      intro v₁ v₂ h
      cases v₁ with
      | zero =>
          cases v₂ with
          | zero => rfl
          | succ _ => cases h
      | succ w₁ =>
          cases v₂ with
          | zero => cases h
          | succ w₂ => exact congrArg Var.succ (liftPatLoc_injective hInj bs r (Var.succ.inj h))

end PackMatchBridge

mutual
private theorem instEnvWith_unpack_bodies {M : List (MetaArity S)} {Γ : Ctx S}
    (σ : EnvAssign S M) :
    ∀ {Ξ Δ : Ctx S} {Δe : Ctx (envSig S)} {s : S.Srt}
      {env : (r : S.Srt) → Var Δ r → Term (envSig S) Δe (some r)}
      {envVar : Var Δe none}
      {unLoc : ∀ r, Var Δe (some r) → Var Δ r}
      {unAmb : ∀ r, ℕ → Option (Var Δ r)}
      (_ : PackUnpackPair env envVar unLoc unAmb)
      (_ : ∀ r k, (unAmb r k).isSome = true → (varAtDepth? Γ k r).isSome = true)
      (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
      (_ : ∀ r, Function.Injective (loc r))
      (pat : Term (withMetas S M) Ξ s) (_ : IsMillerPattern pat)
      (t : Term S Δ s),
      instEnvWith σ envVar loc pat = packTermWith env t →
      ∀ i : Fin M.length, 0 < metaCount i pat →
        (unpackTermUnder? Γ (M.get i).1 (σ i)).isSome = true
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, _, _, _, _, hCnt => by simp [metaCount] at hCnt
  | _, _, _, _, env, envVar, unLoc, unAmb, hPair, hAmbΓ, loc, hLocInj,
      .op (.inl o) args, hPat, t, hEq, i, hCnt => by
      cases t with
      | var y =>
          have hU := hPair.1 _ y
          change instEnvWith σ envVar loc (.op (.inl o) args) = env _ y at hEq
          rw [← hEq, instEnvWith, unpackTermAt?_obj] at hU
          cases hA : unpackArgsAt? envVar unLoc unAmb (S.arity o) _ with
          | none => rw [hA] at hU; cases hU
          | some _ => rw [hA] at hU; cases Option.some.inj hU
      | op o' targs =>
          simp only [instEnvWith, packTermWith] at hEq
          have hO : o = o' := EnvOp.obj.inj (Term.op.inj hEq).1
          subst hO
          exact instEnvArgsWith_unpack_bodies σ hPair hAmbΓ loc hLocInj args hPat targs
            (eq_of_heq (Term.op.inj hEq).2) i hCnt
  | _, _, _, _, _, envVar, _, unAmb, hPair, hAmbΓ, loc, hLocInj,
      .op (.inr (.mk j)) spineArgs, hPat, t, hEq, i, hCnt => by
      have hZero := metaCountArgs_zero_of_injMillerSpine i spineArgs hPat
      simp only [metaCount, hZero, Nat.add_zero] at hCnt
      have hji : j = i := by by_contra hne; simp [hne] at hCnt
      subst hji
      obtain ⟨p, hp⟩ := hPat
      rw [instEnvWith, joinEnvSub_varSpine σ envVar loc p spineArgs hp, bind_var_eq_rename] at hEq
      have hPair1 := packUnpackPair_lift (packUnpackPair_frameEnv Γ) (M.get j).1
      have hAmbAgree : ∀ r k, (unAmb r k).isSome = true →
          (liftUnAmb (fun s' k' => varAtDepth? Γ k' s') (M.get j).1 r k).isSome = true := by
        intro r k h
        simp only [liftUnAmb, Option.isSome_map]
        exact hAmbΓ r k h
      exact unpack_of_rename_packTermWith hPair1 hPair
        (packSpineRen envVar loc p) (packSpineRen_injective envVar loc hLocInj p)
        (packSpineRen_bottom envVar loc p) hAmbAgree (σ j) t hEq
termination_by _ _ _ _ _ _ _ _ _ _ _ _ pat _ _ _ _ _ => termNodes pat
decreasing_by simp [termNodes]

private theorem instEnvArgsWith_unpack_bodies {M : List (MetaArity S)} {Γ : Ctx S}
    (σ : EnvAssign S M) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Δ : Ctx S} {Δe : Ctx (envSig S)}
      {env : (r : S.Srt) → Var Δ r → Term (envSig S) Δe (some r)}
      {envVar : Var Δe none}
      {unLoc : ∀ r, Var Δe (some r) → Var Δ r}
      {unAmb : ∀ r, ℕ → Option (Var Δ r)}
      (_ : PackUnpackPair env envVar unLoc unAmb)
      (_ : ∀ r k, (unAmb r k).isSome = true → (varAtDepth? Γ k r).isSome = true)
      (loc : (r : S.Srt) → Var Ξ r → Var Δe (some r))
      (_ : ∀ r, Function.Injective (loc r))
      (args : Args (withMetas S M) as Ξ) (_ : IsMillerPatternArgs args)
      (targs : Args S as Δ),
      instEnvArgsWith σ envVar loc args = packArgsWith env targs →
      ∀ i : Fin M.length, 0 < metaCountArgs i args →
        (unpackTermUnder? Γ (M.get i).1 (σ i)).isSome = true
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, .nil, _, _, hCnt => by simp [metaCountArgs] at hCnt
  | _, _, _, _, _, _, _, unAmb, hPair, hAmbΓ, loc, hLocInj,
      .cons (bs := bs) hd tl, hPat, .cons thd ttl, hEq, i, hCnt => by
      simp only [IsMillerPatternArgs] at hPat
      rcases hPat with ⟨hPatHd, hPatTl⟩
      simp only [instEnvArgsWith, packArgsWith] at hEq
      have hp := Args.cons.inj hEq
      simp only [metaCountArgs] at hCnt
      by_cases h1 : 0 < metaCount i hd
      · have hLiftAmb : ∀ r k, (liftUnAmb unAmb bs r k).isSome = true →
            (varAtDepth? Γ k r).isSome = true := by
          intro r k h; simp only [liftUnAmb, Option.isSome_map] at h; exact hAmbΓ r k h
        exact instEnvWith_unpack_bodies σ (packUnpackPair_lift hPair bs) hLiftAmb
          (liftPatLoc loc bs) (liftPatLoc_injective hLocInj bs) hd hPatHd thd hp.1 i h1
      · exact instEnvArgsWith_unpack_bodies σ hPair hAmbΓ loc hLocInj tl hPatTl ttl hp.2 i (by omega)
termination_by _ _ _ _ _ _ _ _ _ _ _ _ args _ _ _ _ _ => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

/-- **Exact Closed-Context Miller Matching Theorem (`instEnvClosed_match_iff`)**:
For ANY `IsMillerPattern lhs : Term (withMetas S M) [] s` using all of its metavariables,
ANY binder depth `d = Γ.length` (`Γ : Ctx S`), and ANY target term `t : Term S Γ s`:
a closed-context `EnvAssign S M` matches `lhs` against `packTerm t` **if and only if**
it is `packAssign body` for the unique contextual assignment `body` with `instClosed body lhs = t`. -/
theorem instEnvClosed_match_iff {M : List (MetaArity S)} {Γ : Ctx S} {s : S.Srt}
    (lhs : Term (withMetas S M) [] s) (hPat : IsMillerPattern lhs)
    (hAll : ∀ i : Fin M.length, 0 < metaCount i lhs)
    (σ : EnvAssign S M) (t : Term S Γ s) :
    instEnvClosed σ lhs = packTerm t ↔
      ∃ body : ContextualAssignment S M Γ, instClosed body lhs = t ∧ σ = packAssign body := by
  constructor
  · intro hEq
    have hUnpack : ∀ i : Fin M.length,
        ∃ b : Term S ((M.get i).1 ++ Γ) (M.get i).2, packTermUnder (M.get i).1 b = σ i := by
      intro i
      have hSome := instEnvWith_unpack_bodies σ (packUnpackPair_frameEnv Γ)
        (fun _ _ h => h)
        (fun _ (v : Var ([] : Ctx S) _) =>
          injPrefix (S := envSig S) (([] : Ctx S).map some) (mapVarSome v))
        (fun _ (v : Var ([] : Ctx S) _) => nomatch v)
        lhs hPat t hEq i (hAll i)
      cases hU : unpackTermUnder? Γ (M.get i).1 (σ i) with
      | none => rw [hU] at hSome; cases hSome
      | some b => exact ⟨b, packTermUnder_of_unpackTermUnder?_some Γ (M.get i).1 hU⟩
    obtain ⟨body, hBody⟩ := fin_choice_prop hUnpack
    have hSigEq : σ = packAssign body := funext fun i => (hBody i).symm
    refine ⟨body, ?_, hSigEq⟩
    apply packTerm_injective
    rw [← instEnvClosed_packAssign, ← hSigEq, hEq]
  · rintro ⟨body, rfl, rfl⟩
    exact instEnvClosed_packAssign body lhs

/-! ### Part 2B (cont.): Strictly Finite Instantiable Higher-Order Compilation (`compileFiniteHO`) -/

section FiniteHOCompilationCore

/-- Premise language of `FiniteHOTheory` supporting equations (`==*`), rewrite steps (`~>`),
judgments, arbitrary nested hypothetical scopes (`fresh x in { with h(x) in { ... } }`),
and stratified scoped negation (`absent`). -/
inductive HOPremise (S : Signature) (Judg : Type) (M : List (MetaArity S)) : Ctx S → Type where
  | eq {Ξ : Ctx S} (s : S.Srt) (t₁ t₂ : Term (withMetas S M) Ξ s) : HOPremise S Judg M Ξ
  | step {Ξ : Ctx S} (s : S.Srt) (t₁ t₂ : Term (withMetas S M) Ξ s) : HOPremise S Judg M Ξ
  | judg {Ξ : Ctx S} (j : Judg) (s : S.Srt) (t : Term (withMetas S M) Ξ s) : HOPremise S Judg M Ξ
  | freshWith {Ξ : Ctx S} (b : S.Srt) (jh : Judg) (sh : S.Srt)
      (hyp : Term (withMetas S M) (b :: Ξ) sh)
      (body : HOPremise S Judg M (b :: Ξ)) : HOPremise S Judg M Ξ
  | absent {Ξ : Ctx S} (j : Judg) (s : S.Srt) (t : Term (withMetas S M) Ξ s) : HOPremise S Judg M Ξ

/-- Stratification check on premises: every `absent j` refers to a strictly lower stratum
`< maxRank`, and every positive `judg j` sits at stratum `≤ maxRank`. -/
def PremiseStratified {Judg : Type} {M : List (MetaArity S)} (rank : Judg → ℕ) (maxRank : ℕ) :
    {Ξ : Ctx S} → HOPremise S Judg M Ξ → Prop
  | _, .eq _ _ _ => True
  | _, .step _ _ _ => True
  | _, .judg j _ _ => rank j ≤ maxRank
  | _, .freshWith _ _ _ _ body => PremiseStratified rank maxRank body
  | _, .absent j _ _ => rank j < maxRank

/-- Bidirectional conditional equation with arbitrary injective Miller patterns on both sides.

**Scope note**: Because an equation can fire in both directions (`eqFwd` and `eqRev`),
both `lhs` and `rhs` require balanced metavariables (`lhsAllMetas` and `rhsAllMetas`),
excluding erasing equations (whereas directional `HORewriteRule` allows erasing rewrites). -/
structure HOEquation (S : Signature) (Judg : Type) where
  metas : List (MetaArity S)
  sort : S.Srt
  lhs : Term (withMetas S metas) [] sort
  rhs : Term (withMetas S metas) [] sort
  premises : List (HOPremise S Judg metas [])
  lhsMiller : IsMillerPattern lhs
  lhsLinear : IsLinearTerm lhs
  lhsAllMetas : ∀ i : Fin metas.length, 0 < metaCount i lhs
  rhsMiller : IsMillerPattern rhs
  rhsLinear : IsLinearTerm rhs
  rhsAllMetas : ∀ i : Fin metas.length, 0 < metaCount i rhs

/-- Conditional higher-order rewrite rule with arbitrary injective Miller LHS pattern.
Directional rewrites allow erasing metavariables on `rhs` (`lhsAllMetas` bounds only `lhs`). -/
structure HORewriteRule (S : Signature) (Judg : Type) where
  metas : List (MetaArity S)
  sort : S.Srt
  lhs : Term (withMetas S metas) [] sort
  rhs : Term (withMetas S metas) [] sort
  premises : List (HOPremise S Judg metas [])
  lhsMiller : IsMillerPattern lhs
  lhsLinear : IsLinearTerm lhs
  lhsAllMetas : ∀ i : Fin metas.length, 0 < metaCount i lhs

/-- Conditional higher-order inference rule with arbitrary injective Miller head pattern.

**Scope note**: All rule metavariables are head-bound (`lhsAllMetas`); existential
premise-only variables are handled via explicit delayed-guard or index-carrying encodings
(see Sections 3A and 4). -/
structure HOInferenceRule (S : Signature) (Judg : Type) where
  head : Judg
  metas : List (MetaArity S)
  sort : S.Srt
  lhs : Term (withMetas S metas) [] sort
  premises : List (HOPremise S Judg metas [])
  lhsMiller : IsMillerPattern lhs
  lhsLinear : IsLinearTerm lhs
  lhsAllMetas : ∀ i : Fin metas.length, 0 < metaCount i lhs

/-- A general higher-order conditional theory over an arbitrary many-sorted binding
signature `S` and judgment family `Judg`. -/
structure FiniteHOTheory (S : Signature) (Judg : Type) where
  rank : Judg → ℕ
  equations : List (HOEquation S Judg)
  rewrites : List (HORewriteRule S Judg)
  inferences : List (HOInferenceRule S Judg)
  eqStratified : ∀ e ∈ equations, ∀ p ∈ e.premises, PremiseStratified rank 0 p
  rwStratified : ∀ r ∈ rewrites, ∀ p ∈ r.premises, PremiseStratified rank 0 p
  infStratified : ∀ inf ∈ inferences, ∀ p ∈ inf.premises, PremiseStratified rank (rank inf.head) p

/-- Scoped hypothesis list at ambient context `Γ`. -/
abbrev TheoryHyps (S : Signature) (Judg : Type) (Γ : Ctx S) : Type :=
  List (Σ _ : Judg, Σ s : S.Srt, Term S Γ s)

/-- Weaken every hypothesis in `H` under newly entered binders `bs`. -/
def weakenHyps {Judg : Type} {Γ : Ctx S} (bs : Ctx S) (H : TheoryHyps S Judg Γ) :
    TheoryHyps S Judg (bs ++ Γ) :=
  H.map fun ⟨j, s, t⟩ => ⟨j, s, rename (fun _ v => weakenVar bs v) t⟩

/-- Source-level goals at ambient context `Γ`. -/
inductive TheoryGoal (S : Signature) (Judg : Type) (Γ : Ctx S) : Type where
  | eqStep (s : S.Srt) (t₁ t₂ : Term S Γ s) : TheoryGoal S Judg Γ
  | eq (s : S.Srt) (t₁ t₂ : Term S Γ s) : TheoryGoal S Judg Γ
  | rwStep (s : S.Srt) (t₁ t₂ : Term S Γ s) : TheoryGoal S Judg Γ
  | step (s : S.Srt) (t₁ t₂ : Term S Γ s) : TheoryGoal S Judg Γ
  | judg (j : Judg) (s : S.Srt) (t : Term S Γ s) : TheoryGoal S Judg Γ
  | hypLookup (j : Judg) (s : S.Srt) (t : Term S Γ s) : TheoryGoal S Judg Γ
  | absent (j : Judg) (s : S.Srt) (t : Term S Γ s) : TheoryGoal S Judg Γ

/-- Replace the `idx`-th argument of an argument list `args : Args S as Γ`. -/
inductive ArgsStepAt {Γ : Ctx S}
    (R : ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop) :
    (as : List (List S.Srt × S.Srt)) → Fin as.length → Args S as Γ → Args S as Γ → Prop where
  | zero {bs : Ctx S} {r : S.Srt} {as : List (List S.Srt × S.Srt)}
      {hd hd' : Term S (bs ++ Γ) r} (tl : Args S as Γ) :
      R bs r hd hd' →
      ArgsStepAt R ((bs, r) :: as) ⟨0, Nat.zero_lt_succ _⟩ (.cons hd tl) (.cons hd' tl)
  | succ {bs : Ctx S} {r : S.Srt} {as : List (List S.Srt × S.Srt)}
      (hd : Term S (bs ++ Γ) r) {idx : Fin as.length} {tl tl' : Args S as Γ} :
      ArgsStepAt R as idx tl tl' →
      ArgsStepAt R ((bs, r) :: as) idx.succ (.cons hd tl) (.cons hd tl')

/-- Evaluate a source premise under a given derivation oracle `D`. -/
def PremiseEval {Judg : Type} {M : List (MetaArity S)}
    (D : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S}, TheoryHyps S Judg (Ξ ++ Γ) → HOPremise S Judg M Ξ → Prop
  | _, H, .eq s t₁ t₂ => D H (.eq s (instAt body t₁) (instAt body t₂))
  | _, H, .step s t₁ t₂ => D H (.step s (instAt body t₁) (instAt body t₂))
  | _, H, .judg j s t => D H (.judg j s (instAt body t))
  | _, H, .absent j s t => D H (.absent j s (instAt body t))
  | _, H, .freshWith b jh sh hyp pBody =>
      let H' : TheoryHyps S Judg (b :: (_ ++ Γ)) :=
        ⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H
      PremiseEval D body H' pBody

/-- One-step inference operator for `FiniteHOTheory` at stratum `k`, given lower-stratum
oracle `prevD` and current-height oracle `D`. -/
inductive TheoryStep {Judg : Type} (T : FiniteHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (D : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop) :
    ∀ {Γ : Ctx S}, TheoryHyps S Judg Γ → TheoryGoal S Judg Γ → Prop where
  | hypStart {Γ : Ctx S} {j : Judg} {s : S.Srt} {t : Term S Γ s} {H : TheoryHyps S Judg Γ} :
      D H (.hypLookup j s t) →
      TheoryStep T k prevD D H (.judg j s t)
  | hypHit {Γ : Ctx S} {j : Judg} {s : S.Srt} {t : Term S Γ s} {H : TheoryHyps S Judg Γ} :
      TheoryStep T k prevD D (⟨j, s, t⟩ :: H) (.hypLookup j s t)
  | hypSkip {Γ : Ctx S} {h : Σ _ : Judg, Σ s : S.Srt, Term S Γ s}
      {H : TheoryHyps S Judg Γ} {j : Judg} {s : S.Srt} {t : Term S Γ s} :
      D H (.hypLookup j s t) →
      TheoryStep T k prevD D (h :: H) (.hypLookup j s t)
  | eqRefl {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} (t : Term S Γ s) :
      TheoryStep T k prevD D H (.eq s t t)
  | eqTrans {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} {t₁ t₂ t₃ : Term S Γ s} :
      D H (.eqStep s t₁ t₂) → D H (.eq s t₂ t₃) →
      TheoryStep T k prevD D H (.eq s t₁ t₃)
  | stepMod {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} {t₁ u₁ u₂ t₂ : Term S Γ s} :
      D H (.eq s t₁ u₁) → D H (.rwStep s u₁ u₂) → D H (.eq s u₂ t₂) →
      TheoryStep T k prevD D H (.step s t₁ t₂)
  | congEq {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} (o : S.Op s)
      (idx : Fin (S.arity o).length) {args args' : Args S (S.arity o) Γ} :
      ArgsStepAt (fun bs r u u' => D (weakenHyps bs H) (.eqStep r u u'))
        (S.arity o) idx args args' →
      TheoryStep T k prevD D H (.eqStep s (.op o args) (.op o args'))
  | congRw {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {s : S.Srt} (o : S.Op s)
      (idx : Fin (S.arity o).length) {args args' : Args S (S.arity o) Γ} :
      ArgsStepAt (fun bs r u u' => D (weakenHyps bs H) (.rwStep r u u'))
        (S.arity o) idx args args' →
      TheoryStep T k prevD D H (.rwStep s (.op o args) (.op o args'))
  | eqFwd {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {e : HOEquation S Judg}
      (he : e ∈ T.equations) (body : ContextualAssignment S e.metas Γ) :
      (∀ p ∈ e.premises, PremiseEval D body (Ξ := []) H p) →
      TheoryStep T k prevD D H (.eqStep e.sort (instClosed body e.lhs) (instClosed body e.rhs))
  | eqRev {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {e : HOEquation S Judg}
      (he : e ∈ T.equations) (body : ContextualAssignment S e.metas Γ) :
      (∀ p ∈ e.premises, PremiseEval D body (Ξ := []) H p) →
      TheoryStep T k prevD D H (.eqStep e.sort (instClosed body e.rhs) (instClosed body e.lhs))
  | rwRule {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {r : HORewriteRule S Judg}
      (hr : r ∈ T.rewrites) (body : ContextualAssignment S r.metas Γ) :
      (∀ p ∈ r.premises, PremiseEval D body (Ξ := []) H p) →
      TheoryStep T k prevD D H (.rwStep r.sort (instClosed body r.lhs) (instClosed body r.rhs))
  | infRule {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {inf : HOInferenceRule S Judg}
      (hinf : inf ∈ T.inferences) (hRank : T.rank inf.head ≤ k)
      (body : ContextualAssignment S inf.metas Γ) :
      (∀ p ∈ inf.premises, PremiseEval D body (Ξ := []) H p) →
      TheoryStep T k prevD D H (.judg inf.head inf.sort (instClosed body inf.lhs))
  | absentRule {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {j : Judg} {s : S.Srt} {t : Term S Γ s}
      {D0 : ∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop} :
      prevD = some D0 → T.rank j < k → ¬ D0 Γ H (.judg j s t) →
      TheoryStep T k prevD D H (.absent j s t)

/-- Height-indexed single-stratum source derivations (`n` = derivation height). -/
def TheoryDerivesAtN {Judg : Type} (T : FiniteHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)) :
    ℕ → ∀ {Γ : Ctx S}, TheoryHyps S Judg Γ → TheoryGoal S Judg Γ → Prop
  | 0, _, _, _ => False
  | n + 1, _, H, g => TheoryStep T k prevD (TheoryDerivesAtN T k prevD n) H g

/-- Least fixed point of `TheoryStep T k prevD` (exact ω-continuous closure). -/
def TheoryDerivesAt {Judg : Type} (T : FiniteHOTheory S Judg) (k : ℕ)
    (prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ) : Prop :=
  ∃ n : ℕ, TheoryDerivesAtN T k prevD n H g

/-- Stratified source semantics of `FiniteHOTheory` at stratum `k : ℕ`, at arbitrary
ambient binder depth `Γ.length`. -/
def TheoryDerives {Judg : Type} (T : FiniteHOTheory S Judg) :
    ℕ → ∀ {Γ : Ctx S}, TheoryHyps S Judg Γ → TheoryGoal S Judg Γ → Prop
  | 0 => TheoryDerivesAt T 0 none
  | k + 1 => TheoryDerivesAt T (k + 1) (some (fun Δ H g => TheoryDerives T k (Γ := Δ) H g))

section TheoryDerivesMono

omit [DecidableEq S.Srt]

private theorem argsStepAt_mono {Γ : Ctx S}
    {R₁ R₂ : ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop}
    (hImp : ∀ bs r u u', R₁ bs r u u' → R₂ bs r u u') :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {a b : Args S as Γ},
      ArgsStepAt R₁ as idx a b → ArgsStepAt R₂ as idx a b
  | _, _, _, _, .zero tl h => .zero tl (hImp _ _ _ _ h)
  | _, _, _, _, .succ hd h => .succ hd (argsStepAt_mono hImp h)

private theorem premiseEval_mono {Judg : Type} {M : List (MetaArity S)}
    {D₁ D₂ : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    (hImp : ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ), D₁ H g → D₂ H g)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S} (H : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      PremiseEval D₁ body H p → PremiseEval D₂ body H p
  | _, H, .eq _ _ _, h => hImp H _ h
  | _, H, .step _ _ _, h => hImp H _ h
  | _, H, .judg _ _ _, h => hImp H _ h
  | _, H, .absent _ _ _, h => hImp H _ h
  | _, H, .freshWith b jh sh hyp pBody, h =>
      premiseEval_mono hImp body (⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H) pBody h

private theorem theoryStep_mono {Judg : Type} {T : FiniteHOTheory S Judg} {k : ℕ}
    {prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)}
    {D₁ D₂ : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    (hImp : ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ), D₁ H g → D₂ H g)
    {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ}
    (h : TheoryStep T k prevD D₁ H g) : TheoryStep T k prevD D₂ H g := by
  cases h with
  | hypStart h1 => exact .hypStart (hImp _ _ h1)
  | hypHit => exact .hypHit
  | hypSkip h1 => exact .hypSkip (hImp _ _ h1)
  | eqRefl t => exact .eqRefl t
  | eqTrans h1 h2 => exact .eqTrans (hImp _ _ h1) (hImp _ _ h2)
  | stepMod h1 h2 h3 => exact .stepMod (hImp _ _ h1) (hImp _ _ h2) (hImp _ _ h3)
  | congEq o idx hA => exact .congEq o idx (argsStepAt_mono (fun _ _ _ _ h1 => hImp _ _ h1) hA)
  | congRw o idx hA => exact .congRw o idx (argsStepAt_mono (fun _ _ _ _ h1 => hImp _ _ h1) hA)
  | eqFwd he body hp => exact .eqFwd he body (fun p hm => premiseEval_mono hImp body _ p (hp p hm))
  | eqRev he body hp => exact .eqRev he body (fun p hm => premiseEval_mono hImp body _ p (hp p hm))
  | rwRule hr body hp => exact .rwRule hr body (fun p hm => premiseEval_mono hImp body _ p (hp p hm))
  | infRule hinf hR body hp =>
      exact .infRule hinf hR body (fun p hm => premiseEval_mono hImp body _ p (hp p hm))
  | absentRule hP hR hN => exact .absentRule hP hR hN

theorem theoryDerivesAtN_mono {Judg : Type} {T : FiniteHOTheory S Judg} {k : ℕ}
    {prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)} :
    ∀ {n m : ℕ}, n ≤ m → ∀ {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ},
      TheoryDerivesAtN T k prevD n H g → TheoryDerivesAtN T k prevD m H g
  | 0, _, _, _, _, _, h => False.elim h
  | _ + 1, 0, hle, _, _, _, _ => by omega
  | n + 1, m + 1, hle, _, _, _, h =>
      theoryStep_mono (fun _ _ h' => theoryDerivesAtN_mono (Nat.le_of_succ_le_succ hle) h') h

private theorem premiseEval_exists_bound {Judg : Type} {M : List (MetaArity S)}
    {DN : ℕ → ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    (hMono : ∀ {n m}, n ≤ m → ∀ {Δ} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
      DN n H g → DN m H g)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S} (H : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      PremiseEval (fun H' g' => ∃ n, DN n H' g') body H p →
      ∃ n : ℕ, PremiseEval (DN n) body H p
  | _, _, .eq _ _ _, h => h
  | _, _, .step _ _ _, h => h
  | _, _, .judg _ _ _, h => h
  | _, _, .absent _ _ _, h => h
  | _, H, .freshWith b jh sh hyp pBody, h =>
      premiseEval_exists_bound hMono body (⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H) pBody h

private theorem list_premiseEval_uniform_bound {Judg : Type} {M : List (MetaArity S)}
    {DN : ℕ → ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    (hMono : ∀ {n m}, n ≤ m → ∀ {Δ} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
      DN n H g → DN m H g)
    {Γ : Ctx S} (body : ContextualAssignment S M Γ) (H : TheoryHyps S Judg Γ) :
    ∀ (ps : List (HOPremise S Judg M [])),
      (∀ p ∈ ps, PremiseEval (fun H' g' => ∃ n, DN n H' g') body (Ξ := []) H p) →
      ∃ N : ℕ, ∀ p ∈ ps, PremiseEval (DN N) body (Ξ := []) H p
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | p :: rest, hAll => by
      obtain ⟨n1, hn1⟩ := premiseEval_exists_bound hMono body (Ξ := []) H p (hAll p (List.mem_cons_self))
      obtain ⟨n2, hn2⟩ := list_premiseEval_uniform_bound hMono body H rest
        (fun q hq => hAll q (List.mem_cons_of_mem p hq))
      refine ⟨max n1 n2, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hIn
      · exact premiseEval_mono (fun _ _ h => hMono (Nat.le_max_left n1 n2) _ _ h) body (Ξ := []) H q hn1
      · exact premiseEval_mono (fun _ _ h => hMono (Nat.le_max_right n1 n2) _ _ h) body (Ξ := []) H q (hn2 q hIn)

/-- Fixed-point equivalence: `TheoryDerivesAt T k prevD` is closed under every rule of `TheoryStep`. -/
theorem theoryDerivesAt_iff_step {Judg : Type} {T : FiniteHOTheory S Judg} {k : ℕ}
    {prevD : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)}
    {Γ : Ctx S} {H : TheoryHyps S Judg Γ} {g : TheoryGoal S Judg Γ} :
    TheoryDerivesAt T k prevD H g ↔
      TheoryStep T k prevD (TheoryDerivesAt T k prevD) H g := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        exact theoryStep_mono (fun _ _ h => ⟨m, h⟩) hn
  · intro hStep
    cases hStep with
    | hypStart h1 => obtain ⟨n, hn⟩ := h1; exact ⟨n + 1, .hypStart hn⟩
    | hypHit => exact ⟨1, .hypHit⟩
    | hypSkip h1 => obtain ⟨n, hn⟩ := h1; exact ⟨n + 1, .hypSkip hn⟩
    | eqRefl t => exact ⟨1, .eqRefl t⟩
    | eqTrans h1 h2 =>
        obtain ⟨n1, hn1⟩ := h1
        obtain ⟨n2, hn2⟩ := h2
        exact ⟨max n1 n2 + 1, .eqTrans
          (theoryDerivesAtN_mono (Nat.le_max_left _ _) hn1)
          (theoryDerivesAtN_mono (Nat.le_max_right _ _) hn2)⟩
    | stepMod h1 h2 h3 =>
        obtain ⟨n1, hn1⟩ := h1
        obtain ⟨n2, hn2⟩ := h2
        obtain ⟨n3, hn3⟩ := h3
        let N := max n1 (max n2 n3)
        exact ⟨N + 1, .stepMod
          (theoryDerivesAtN_mono (Nat.le_max_left _ _) hn1)
          (theoryDerivesAtN_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn2)
          (theoryDerivesAtN_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn3)⟩
    | congEq o idx hA =>
        have hLift : ∀ {as : List (List S.Srt × S.Srt)} {i : Fin as.length} {a b : Args S as Γ},
            ArgsStepAt (fun bs r u u' => TheoryDerivesAt T k prevD (weakenHyps bs H) (.eqStep r u u')) as i a b →
            ∃ n, ArgsStepAt (fun bs r u u' => TheoryDerivesAtN T k prevD n (weakenHyps bs H) (.eqStep r u u')) as i a b := by
          intro as i a b h
          induction h with
          | zero tl h1 => obtain ⟨n, hn⟩ := h1; exact ⟨n, .zero tl hn⟩
          | succ hd _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, .succ hd hn⟩
        obtain ⟨n, hn⟩ := hLift hA
        exact ⟨n + 1, .congEq o idx hn⟩
    | congRw o idx hA =>
        have hLift : ∀ {as : List (List S.Srt × S.Srt)} {i : Fin as.length} {a b : Args S as Γ},
            ArgsStepAt (fun bs r u u' => TheoryDerivesAt T k prevD (weakenHyps bs H) (.rwStep r u u')) as i a b →
            ∃ n, ArgsStepAt (fun bs r u u' => TheoryDerivesAtN T k prevD n (weakenHyps bs H) (.rwStep r u u')) as i a b := by
          intro as i a b h
          induction h with
          | zero tl h1 => obtain ⟨n, hn⟩ := h1; exact ⟨n, .zero tl hn⟩
          | succ hd _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, .succ hd hn⟩
        obtain ⟨n, hn⟩ := hLift hA
        exact ⟨n + 1, .congRw o idx hn⟩
    | eqFwd he body hp =>
        obtain ⟨N, hN⟩ := list_premiseEval_uniform_bound (DN := TheoryDerivesAtN T k prevD)
          (fun {_ _} hle {_} _ _ h => theoryDerivesAtN_mono hle h) body H _ hp
        exact ⟨N + 1, .eqFwd he body hN⟩
    | eqRev he body hp =>
        obtain ⟨N, hN⟩ := list_premiseEval_uniform_bound (DN := TheoryDerivesAtN T k prevD)
          (fun {_ _} hle {_} _ _ h => theoryDerivesAtN_mono hle h) body H _ hp
        exact ⟨N + 1, .eqRev he body hN⟩
    | rwRule hr body hp =>
        obtain ⟨N, hN⟩ := list_premiseEval_uniform_bound (DN := TheoryDerivesAtN T k prevD)
          (fun {_ _} hle {_} _ _ h => theoryDerivesAtN_mono hle h) body H _ hp
        exact ⟨N + 1, .rwRule hr body hN⟩
    | infRule hinf hR body hp =>
        obtain ⟨N, hN⟩ := list_premiseEval_uniform_bound (DN := TheoryDerivesAtN T k prevD)
          (fun {_ _} hle {_} _ _ h => theoryDerivesAtN_mono hle h) body H _ hp
        exact ⟨N + 1, .infRule hinf hR body hN⟩
    | absentRule hP hR hN => exact ⟨1, .absentRule hP hR hN⟩

end TheoryDerivesMono

/-! #### Strictly Finite Compiled Closed-Context Program (`compileFiniteHO`) -/

/-- Closed-context packaged hypothesis list (every hypothesis sits at fixed context `[none]`). -/
abbrev EnvHyps (S : Signature) (Judg : Type) : Type :=
  List (Σ _ : Judg, Σ s : S.Srt, EnvTerm S s)

/-- Shift every packaged hypothesis outward under `bs.length` newly entered binders:
substitutes `env ↦ fParent^[|bs|] env` (completely depth-independent!). -/
def shiftEnvN (k : ℕ) : Sub (envSig S) [none] [none]
  | _, .zero => fParentN k (.var .zero)

def liftEnvHyps {Judg : Type} (bs : Ctx S) (H : EnvHyps S Judg) : EnvHyps S Judg :=
  H.map fun ⟨j, s, u⟩ => ⟨j, s, Mettapedia.OSLF.Binding.bind (shiftEnvN bs.length) u⟩

/-- Package a source hypothesis list `H` (at ANY depth `Γ.length`) into closed-context `EnvHyps`. -/
def packHyps {Judg : Type} {Γ : Ctx S} (H : TheoryHyps S Judg Γ) : EnvHyps S Judg :=
  H.map fun ⟨j, s, t⟩ => ⟨j, s, packTerm t⟩

omit [DecidableEq S.Srt] in
theorem fParentN_add {Δ : Ctx (envSig S)} (e : Term (envSig S) Δ none) :
    ∀ a b : ℕ, fParentN a (fParentN b e) = fParentN (a + b) e
  | 0, _ => by simp [fParentN]
  | a + 1, b => by
      simp only [fParentN, fParentN_add e a b, Nat.succ_add]

omit [DecidableEq S.Srt] in
theorem varDepth_weakenVar {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) :
    ∀ bs : Ctx S, varDepth (weakenVar bs v) = varDepth v + bs.length
  | [] => by simp [weakenVar]
  | _ :: bs => by simp [weakenVar, varDepth, varDepth_weakenVar v bs]

omit [DecidableEq S.Srt] in
theorem liftEnvHyps_packHyps {Judg : Type} {Γ : Ctx S} (bs : Ctx S) (H : TheoryHyps S Judg Γ) :
    liftEnvHyps bs (packHyps H) = packHyps (weakenHyps bs H) := by
  induction H with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨j, s, t⟩
      simp only [packHyps, liftEnvHyps, weakenHyps, List.map_cons]
      refine congrArg₂ List.cons ?_ ih
      apply congrArg (fun u => (⟨j, s, u⟩ : Σ _ : Judg, Σ s : S.Srt, EnvTerm S s))
      unfold packTerm
      rw [bind_packTermWith, packTermWith_rename]
      congr 1
      funext r w
      simp only [frameEnv]
      rw [fProj_bind]
      simp only [Mettapedia.OSLF.Binding.bind, shiftEnvN, fProj, fParentN_add, varDepth_weakenVar]

/-- Closed-context compiled goals (all terms live in `EnvTerm S s` at `[none]`). -/
inductive EnvGoal (S : Signature) (Judg : Type) : Type where
  | eqStep (s : S.Srt) (u₁ u₂ : EnvTerm S s) : EnvGoal S Judg
  | eq (s : S.Srt) (u₁ u₂ : EnvTerm S s) : EnvGoal S Judg
  | rwStep (s : S.Srt) (u₁ u₂ : EnvTerm S s) : EnvGoal S Judg
  | step (s : S.Srt) (u₁ u₂ : EnvTerm S s) : EnvGoal S Judg
  | judg (j : Judg) (s : S.Srt) (u : EnvTerm S s) : EnvGoal S Judg
  | hypLookup (j : Judg) (s : S.Srt) (u : EnvTerm S s) : EnvGoal S Judg
  | absent (j : Judg) (s : S.Srt) (u : EnvTerm S s) : EnvGoal S Judg

/-- Package any source goal at ANY binder depth `Γ.length` into a closed-context `EnvGoal`. -/
def packGoal {Judg : Type} {Γ : Ctx S} : TheoryGoal S Judg Γ → EnvGoal S Judg
  | .eqStep s t₁ t₂ => .eqStep s (packTerm t₁) (packTerm t₂)
  | .eq s t₁ t₂ => .eq s (packTerm t₁) (packTerm t₂)
  | .rwStep s t₁ t₂ => .rwStep s (packTerm t₁) (packTerm t₂)
  | .step s t₁ t₂ => .step s (packTerm t₁) (packTerm t₂)
  | .judg j s t => .judg j s (packTerm t)
  | .hypLookup j s t => .hypLookup j s (packTerm t)
  | .absent j s t => .absent j s (packTerm t)

/-- Every rule in a `FiniteHOProgram` is a closed-context (`Γ = []`) higher-order rule
operating solely on unary-frame-packaged `EnvTerm S` terms and `EnvHyps`. -/
inductive FiniteHORule (S : Signature) (Judg : Type) : Type where
  | exchangeStay : FiniteHORule S Judg
  | exchangeStep : FiniteHORule S Judg
  | stepMod : FiniteHORule S Judg
  | hypStart : FiniteHORule S Judg
  | hypHit : FiniteHORule S Judg
  | hypSkip : FiniteHORule S Judg
  | freshWithEnter : FiniteHORule S Judg
  | freshWithExit : FiniteHORule S Judg
  | absentH (j : Judg) : FiniteHORule S Judg
  | congEnterEq {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length) : FiniteHORule S Judg
  | congExitEq {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length) : FiniteHORule S Judg
  | congEnterRw {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length) : FiniteHORule S Judg
  | congExitRw {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length) : FiniteHORule S Judg
  | eqFwd (e : HOEquation S Judg) : FiniteHORule S Judg
  | eqRev (e : HOEquation S Judg) : FiniteHORule S Judg
  | rwRule (r : HORewriteRule S Judg) : FiniteHORule S Judg
  | infRule (inf : HOInferenceRule S Judg) (rank : ℕ) : FiniteHORule S Judg

/-- A strictly finite higher-order compiled program: an explicit `List` of closed-context
`FiniteHORule`s (zero depth parameter!).

**Execution model note**: `FHOProgramStep` / `FHOProgramDerives` below is a big-step
relational closed-context (`[none]`) higher-order rule machine whose transitions cite
explicit elements of `P.rules` over Church-frame-packaged `EnvTerm S` terms (as distinct
from a flat small-step multiset/focus-stack machine invoking `matchMillerPattern?`
step-by-step). Closed-context matching soundness is proved constructively via
`instEnvClosed_match_iff`. -/
structure FiniteHOProgram (S : Signature) (Judg : Type) where
  rules : List (FiniteHORule S Judg)

/-- Total number of constructor argument positions across a finite binding signature `S`. -/
noncomputable def argPositions (S : Signature) [Fintype S.Srt] [∀ s, Fintype (S.Op s)] : ℕ :=
  ((Finset.univ : Finset S.Srt).toList.map fun s =>
    ((Finset.univ : Finset (S.Op s)).toList.map fun o => (S.arity o).length).sum).sum

/-- **Strictly Finite Higher-Order Compiler (`compileFiniteHO`)**:
Compiles any `FiniteHOTheory S Judg` over a finite many-sorted binding signature into an
explicit finite `List` of closed-context (`Γ = []`) Church-frame higher-order rules —
with **ZERO `maxDepth` parameter**, even when `S` contains arbitrary binders! -/
noncomputable def compileFiniteHO {Judg : Type}
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    (T : FiniteHOTheory S Judg) : FiniteHOProgram S Judg where
  rules :=
    [ .exchangeStay, .exchangeStep, .stepMod, .hypStart, .hypHit, .hypSkip,
      .freshWithEnter, .freshWithExit ] ++
    ((Finset.univ : Finset Judg).toList.map FiniteHORule.absentH) ++
    ((Finset.univ : Finset S.Srt).toList.flatMap fun s =>
      (Finset.univ : Finset (S.Op s)).toList.flatMap fun o =>
        (List.finRange (S.arity o).length).flatMap fun idx =>
          [.congEnterEq o idx, .congExitEq o idx, .congEnterRw o idx, .congExitRw o idx]) ++
    (T.equations.flatMap fun e => [.eqFwd e, .eqRev e]) ++
    (T.rewrites.map FiniteHORule.rwRule) ++
    (T.inferences.map fun inf => .infRule inf (T.rank inf.head))

omit [DecidableEq S.Srt] in
/-- **Strict Finiteness Theorem (`compileFiniteHO_finite`)**:
`(compileFiniteHO T).rules.length` is a concrete explicit finite natural number
independent of binder/derivation depth — even when `S` contains binders! -/
theorem compileFiniteHO_finite {Judg : Type}
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    (T : FiniteHOTheory S Judg) :
    (compileFiniteHO T).rules.length =
      8 + Fintype.card Judg + 4 * argPositions S +
      2 * T.equations.length + T.rewrites.length + T.inferences.length ∧
    Finite (Fin (compileFiniteHO T).rules.length) := by
  refine ⟨?_, inferInstance⟩
  have hCongLen :
      ((Finset.univ : Finset S.Srt).toList.flatMap fun s =>
        (Finset.univ : Finset (S.Op s)).toList.flatMap fun o =>
          (List.finRange (S.arity o).length).flatMap fun idx =>
            [FiniteHORule.congEnterEq (Judg := Judg) o idx,
             .congExitEq o idx, .congEnterRw o idx, .congExitRw o idx]).length =
      4 * argPositions S := by
    unfold argPositions
    have hSumMul : ∀ (xs : List ℕ), (xs.map (4 * ·)).sum = 4 * xs.sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons a rest ih => simp [ih, Nat.mul_add]
    have hInner : ∀ s : S.Srt,
        ((Finset.univ : Finset (S.Op s)).toList.flatMap fun o =>
          (List.finRange (S.arity o).length).flatMap fun idx =>
            [FiniteHORule.congEnterEq (Judg := Judg) o idx,
             .congExitEq o idx, .congEnterRw o idx, .congExitRw o idx]).length =
        4 * ((Finset.univ : Finset (S.Op s)).toList.map fun o => (S.arity o).length).sum := by
      intro s
      rw [List.length_flatMap]
      have hMap : ((Finset.univ : Finset (S.Op s)).toList.map fun o =>
          ((List.finRange (S.arity o).length).flatMap fun idx =>
            [FiniteHORule.congEnterEq (Judg := Judg) o idx,
             .congExitEq o idx, .congEnterRw o idx, .congExitRw o idx]).length) =
          (((Finset.univ : Finset (S.Op s)).toList.map fun o => (S.arity o).length).map (4 * ·)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro o _
        simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
      rw [hMap, hSumMul]
    rw [List.length_flatMap]
    have hOuter : ((Finset.univ : Finset S.Srt).toList.map fun s =>
        ((Finset.univ : Finset (S.Op s)).toList.flatMap fun o =>
          (List.finRange (S.arity o).length).flatMap fun idx =>
            [FiniteHORule.congEnterEq (Judg := Judg) o idx,
             .congExitEq o idx, .congEnterRw o idx, .congExitRw o idx]).length) =
        (((Finset.univ : Finset S.Srt).toList.map fun s =>
          ((Finset.univ : Finset (S.Op s)).toList.map fun o => (S.arity o).length).sum).map (4 * ·)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro s _
      exact hInner s
    rw [hOuter, hSumMul]
  have hEqLen : (T.equations.flatMap fun e => [FiniteHORule.eqFwd e, .eqRev e]).length =
      2 * T.equations.length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
  have hJudgLen : ((Finset.univ : Finset Judg).toList.map (FiniteHORule.absentH (S := S))).length =
      Fintype.card Judg := by
    simp [Finset.length_toList, Finset.card_univ]
  simp only [compileFiniteHO, List.length_append, List.length_cons, List.length_nil,
    List.length_map, hCongLen, hEqLen, hJudgLen]

/-- Closed-context binder-stepping congruence on packaged argument lists: enters `bs` via
`enterSub bs`, evaluates `R` at closed context `[none]`, and exits `bs` via
`frameBetaNorm (bind (exitSub bs) mid)`. -/
inductive EnvArgsStepAt
    (R : ∀ (_bs : Ctx S) (r : S.Srt), EnvTerm S r → EnvTerm S r → Prop) :
    ∀ (as : List (List S.Srt × S.Srt)), Fin as.length →
      Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) [none] →
      Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) [none] → Prop where
  | zero {bs : Ctx S} {r : S.Srt} {as : List (List S.Srt × S.Srt)}
      {hd hd' : Term (envSig S) (bs.map some ++ [none]) (some r)}
      {mid : EnvTerm S r}
      (tl : Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) [none]) :
      R bs r (Mettapedia.OSLF.Binding.bind (enterSub bs) hd) mid →
      hd' = frameBetaNorm (Mettapedia.OSLF.Binding.bind (exitSub bs) mid) →
      EnvArgsStepAt R ((bs, r) :: as) ⟨0, Nat.zero_lt_succ _⟩ (.cons hd tl) (.cons hd' tl)
  | succ {bs : Ctx S} {r : S.Srt} {as : List (List S.Srt × S.Srt)}
      (hd : Term (envSig S) (bs.map some ++ [none]) (some r))
      {idx : Fin as.length}
      {tl tl' : Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) [none]} :
      EnvArgsStepAt R as idx tl tl' →
      EnvArgsStepAt R ((bs, r) :: as) idx.succ (.cons hd tl) (.cons hd tl')

/-- Closed-context premise evaluation firing `freshWithEnter`/`freshWithExit` via
`enterSub [b]` and `liftEnvHyps [b]` (zero depth parameter!). -/
def EnvPremiseEval {Judg : Type} {M : List (MetaArity S)}
    (P : FiniteHOProgram S Judg)
    (D : EnvHyps S Judg → EnvGoal S Judg → Prop)
    (σ : EnvAssign S M) :
    ∀ {Ξ : Ctx S}, EnvHyps S Judg → HOPremise S Judg M Ξ → Prop
  | Ξ, H, .eq s t₁ t₂ =>
      D H (.eq s (Mettapedia.OSLF.Binding.bind (enterSub Ξ) (instEnvUnder Ξ σ t₁))
                 (Mettapedia.OSLF.Binding.bind (enterSub Ξ) (instEnvUnder Ξ σ t₂)))
  | Ξ, H, .step s t₁ t₂ =>
      D H (.step s (Mettapedia.OSLF.Binding.bind (enterSub Ξ) (instEnvUnder Ξ σ t₁))
                   (Mettapedia.OSLF.Binding.bind (enterSub Ξ) (instEnvUnder Ξ σ t₂)))
  | Ξ, H, .judg j s t =>
      D H (.judg j s (Mettapedia.OSLF.Binding.bind (enterSub Ξ) (instEnvUnder Ξ σ t)))
  | Ξ, H, .absent j s t =>
      D H (.absent j s (Mettapedia.OSLF.Binding.bind (enterSub Ξ) (instEnvUnder Ξ σ t)))
  | Ξ, H, .freshWith b jh sh hyp pBody =>
      FiniteHORule.freshWithEnter ∈ P.rules ∧ FiniteHORule.freshWithExit ∈ P.rules ∧
      let hypEnv : EnvTerm S sh :=
        Mettapedia.OSLF.Binding.bind (enterSub (b :: Ξ)) (instEnvUnder (b :: Ξ) σ hyp)
      EnvPremiseEval P D σ (⟨jh, sh, hypEnv⟩ :: liftEnvHyps [b] H) pBody

/-- One-step execution operator of a compiled closed-context `FiniteHOProgram`:
every single step cites an explicit rule in `P.rules` and operates purely on `[none]`! -/
inductive FHOProgramStep {Judg : Type} (P : FiniteHOProgram S Judg) (k : ℕ)
    (rank : Judg → ℕ)
    (prevD : Option (EnvHyps S Judg → EnvGoal S Judg → Prop))
    (D : EnvHyps S Judg → EnvGoal S Judg → Prop) :
    EnvHyps S Judg → EnvGoal S Judg → Prop where
  | hypStart {j : Judg} {s : S.Srt} {u : EnvTerm S s} {H : EnvHyps S Judg} :
      FiniteHORule.hypStart ∈ P.rules →
      D H (.hypLookup j s u) →
      FHOProgramStep P k rank prevD D H (.judg j s u)
  | hypHit {j : Judg} {s : S.Srt} {u : EnvTerm S s} {H : EnvHyps S Judg} :
      FiniteHORule.hypHit ∈ P.rules →
      FHOProgramStep P k rank prevD D (⟨j, s, u⟩ :: H) (.hypLookup j s u)
  | hypSkip {h : Σ _ : Judg, Σ s : S.Srt, EnvTerm S s} {H : EnvHyps S Judg}
      {j : Judg} {s : S.Srt} {u : EnvTerm S s} :
      FiniteHORule.hypSkip ∈ P.rules →
      D H (.hypLookup j s u) →
      FHOProgramStep P k rank prevD D (h :: H) (.hypLookup j s u)
  | exchangeStay {H : EnvHyps S Judg} {s : S.Srt} (u : EnvTerm S s) :
      FiniteHORule.exchangeStay ∈ P.rules →
      FHOProgramStep P k rank prevD D H (.eq s u u)
  | exchangeStep {H : EnvHyps S Judg} {s : S.Srt} {u₁ u₂ u₃ : EnvTerm S s} :
      FiniteHORule.exchangeStep ∈ P.rules →
      D H (.eqStep s u₁ u₂) →
      D H (.eq s u₂ u₃) →
      FHOProgramStep P k rank prevD D H (.eq s u₁ u₃)
  | stepMod {H : EnvHyps S Judg} {s : S.Srt} {u₁ m₁ m₂ u₂ : EnvTerm S s} :
      FiniteHORule.stepMod ∈ P.rules →
      D H (.eq s u₁ m₁) →
      D H (.rwStep s m₁ m₂) →
      D H (.eq s m₂ u₂) →
      FHOProgramStep P k rank prevD D H (.step s u₁ u₂)
  | congEq {H : EnvHyps S Judg} {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length)
      {args args' : Args (envSig S) ((S.arity o).map fun p => (p.1.map some, some p.2)) [none]} :
      FiniteHORule.congEnterEq o idx ∈ P.rules →
      FiniteHORule.congExitEq o idx ∈ P.rules →
      EnvArgsStepAt (fun bs r a a' => D (liftEnvHyps bs H) (.eqStep r a a'))
        (S.arity o) idx args args' →
      FHOProgramStep P k rank prevD D H (.eqStep s (.op (.obj o) args) (.op (.obj o) args'))
  | congRw {H : EnvHyps S Judg} {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length)
      {args args' : Args (envSig S) ((S.arity o).map fun p => (p.1.map some, some p.2)) [none]} :
      FiniteHORule.congEnterRw o idx ∈ P.rules →
      FiniteHORule.congExitRw o idx ∈ P.rules →
      EnvArgsStepAt (fun bs r a a' => D (liftEnvHyps bs H) (.rwStep r a a'))
        (S.arity o) idx args args' →
      FHOProgramStep P k rank prevD D H (.rwStep s (.op (.obj o) args) (.op (.obj o) args'))
  | eqFwd {H : EnvHyps S Judg} {e : HOEquation S Judg}
      (hRule : FiniteHORule.eqFwd e ∈ P.rules) (σ : EnvAssign S e.metas) :
      (∀ p ∈ e.premises, EnvPremiseEval P D σ (Ξ := []) H p) →
      FHOProgramStep P k rank prevD D H
        (.eqStep e.sort (instEnvClosed σ e.lhs) (instEnvClosed σ e.rhs))
  | eqRev {H : EnvHyps S Judg} {e : HOEquation S Judg}
      (hRule : FiniteHORule.eqRev e ∈ P.rules) (σ : EnvAssign S e.metas) :
      (∀ p ∈ e.premises, EnvPremiseEval P D σ (Ξ := []) H p) →
      FHOProgramStep P k rank prevD D H
        (.eqStep e.sort (instEnvClosed σ e.rhs) (instEnvClosed σ e.lhs))
  | rwRule {H : EnvHyps S Judg} {r : HORewriteRule S Judg}
      (hRule : FiniteHORule.rwRule r ∈ P.rules) (σ : EnvAssign S r.metas) :
      (∀ p ∈ r.premises, EnvPremiseEval P D σ (Ξ := []) H p) →
      FHOProgramStep P k rank prevD D H
        (.rwStep r.sort (instEnvClosed σ r.lhs) (instEnvClosed σ r.rhs))
  | infRule {H : EnvHyps S Judg} {inf : HOInferenceRule S Judg} {rk : ℕ}
      (hRule : FiniteHORule.infRule inf rk ∈ P.rules) (hRank : rk ≤ k) (σ : EnvAssign S inf.metas) :
      (∀ p ∈ inf.premises, EnvPremiseEval P D σ (Ξ := []) H p) →
      FHOProgramStep P k rank prevD D H
        (.judg inf.head inf.sort (instEnvClosed σ inf.lhs))
  | absentH {H : EnvHyps S Judg} {j : Judg} {s : S.Srt} {u : EnvTerm S s}
      {D0 : EnvHyps S Judg → EnvGoal S Judg → Prop} :
      FiniteHORule.absentH j ∈ P.rules →
      prevD = some D0 → rank j < k → ¬ D0 H (.judg j s u) →
      FHOProgramStep P k rank prevD D H (.absent j s u)

/-- Height-indexed compiled program derivations at stratum `k`. -/
def FHOProgramDerivesAtN {Judg : Type} (P : FiniteHOProgram S Judg) (k : ℕ)
    (rank : Judg → ℕ)
    (prevD : Option (EnvHyps S Judg → EnvGoal S Judg → Prop)) :
    ℕ → EnvHyps S Judg → EnvGoal S Judg → Prop
  | 0, _, _ => False
  | n + 1, H, g => FHOProgramStep P k rank prevD (FHOProgramDerivesAtN P k rank prevD n) H g

/-- Least fixed point of `FHOProgramStep` at stratum `k`. -/
def FHOProgramDerivesAt {Judg : Type} (P : FiniteHOProgram S Judg) (k : ℕ)
    (rank : Judg → ℕ)
    (prevD : Option (EnvHyps S Judg → EnvGoal S Judg → Prop))
    (H : EnvHyps S Judg) (g : EnvGoal S Judg) : Prop :=
  ∃ n : ℕ, FHOProgramDerivesAtN P k rank prevD n H g

/-- Stratified execution of a compiled closed-context `FiniteHOProgram`. -/
def FHOProgramDerives {Judg : Type} (P : FiniteHOProgram S Judg) (rank : Judg → ℕ) :
    ℕ → EnvHyps S Judg → EnvGoal S Judg → Prop
  | 0 => FHOProgramDerivesAt P 0 rank none
  | k + 1 => FHOProgramDerivesAt P (k + 1) rank (some (FHOProgramDerives P rank k))

/-! #### Exact Soundness & Completeness at ALL Binder Depths (`compileFiniteHO_adequate`) -/

section AdequacyProof

variable {Judg : Type} [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]

omit [DecidableEq S.Srt] in
private theorem mem_compileFiniteHO_rules (T : FiniteHOTheory S Judg) :
    FiniteHORule.exchangeStay ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.exchangeStep ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.stepMod ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.hypStart ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.hypHit ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.hypSkip ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.freshWithEnter ∈ (compileFiniteHO T).rules ∧
    FiniteHORule.freshWithExit ∈ (compileFiniteHO T).rules ∧
    (∀ j : Judg, FiniteHORule.absentH j ∈ (compileFiniteHO T).rules) ∧
    (∀ {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length),
      FiniteHORule.congEnterEq o idx ∈ (compileFiniteHO T).rules ∧
      FiniteHORule.congExitEq o idx ∈ (compileFiniteHO T).rules ∧
      FiniteHORule.congEnterRw o idx ∈ (compileFiniteHO T).rules ∧
      FiniteHORule.congExitRw o idx ∈ (compileFiniteHO T).rules) ∧
    (∀ e ∈ T.equations, FiniteHORule.eqFwd e ∈ (compileFiniteHO T).rules ∧
      FiniteHORule.eqRev e ∈ (compileFiniteHO T).rules) ∧
    (∀ r ∈ T.rewrites, FiniteHORule.rwRule r ∈ (compileFiniteHO T).rules) ∧
    (∀ inf ∈ T.inferences, FiniteHORule.infRule inf (T.rank inf.head) ∈ (compileFiniteHO T).rules) := by
  refine ⟨by simp [compileFiniteHO], by simp [compileFiniteHO], by simp [compileFiniteHO],
    by simp [compileFiniteHO], by simp [compileFiniteHO], by simp [compileFiniteHO],
    by simp [compileFiniteHO], by simp [compileFiniteHO], ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simp [compileFiniteHO]
  · intro s o idx
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, Finset.mem_toList,
        Finset.mem_univ, true_and, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; right
      exact ⟨s, o, idx, by simp⟩
  · intro e he
    refine ⟨?_, ?_⟩ <;>
    · simp only [compileFiniteHO, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false]
      left; left; right
      exact ⟨e, he, by simp⟩
  · intro r hr
    simp only [compileFiniteHO, List.mem_append, List.mem_map]
    left; right
    exact ⟨r, hr, rfl⟩
  · intro inf hinf
    simp only [compileFiniteHO, List.mem_append, List.mem_map]
    right
    exact ⟨inf, hinf, rfl⟩

omit [DecidableEq S.Srt] in
private theorem eqFwd_mem_compile_iff {T : FiniteHOTheory S Judg} {e : HOEquation S Judg} :
    FiniteHORule.eqFwd e ∈ (compileFiniteHO T).rules ↔ e ∈ T.equations := by
  simp [compileFiniteHO]

omit [DecidableEq S.Srt] in
private theorem eqRev_mem_compile_iff {T : FiniteHOTheory S Judg} {e : HOEquation S Judg} :
    FiniteHORule.eqRev e ∈ (compileFiniteHO T).rules ↔ e ∈ T.equations := by
  simp [compileFiniteHO]

omit [DecidableEq S.Srt] in
private theorem rwRule_mem_compile_iff {T : FiniteHOTheory S Judg} {r : HORewriteRule S Judg} :
    FiniteHORule.rwRule r ∈ (compileFiniteHO T).rules ↔ r ∈ T.rewrites := by
  simp [compileFiniteHO]

omit [DecidableEq S.Srt] in
private theorem infRule_mem_compile_iff {T : FiniteHOTheory S Judg} {inf : HOInferenceRule S Judg}
    {rk : ℕ} :
    FiniteHORule.infRule inf rk ∈ (compileFiniteHO T).rules ↔
      inf ∈ T.inferences ∧ rk = T.rank inf.head := by
  simp [compileFiniteHO, eq_comm]

omit [DecidableEq S.Srt] in
private theorem premiseEval_iff_env {T : FiniteHOTheory S Judg}
    {DSrc : ∀ {Δ : Ctx S}, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop}
    {DEnv : EnvHyps S Judg → EnvGoal S Judg → Prop}
    (hEquiv : ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
      DEnv (packHyps H) (packGoal g) ↔ DSrc H g)
    {M : List (MetaArity S)} {Γ : Ctx S} (body : ContextualAssignment S M Γ) :
    ∀ {Ξ : Ctx S} (H : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      EnvPremiseEval (compileFiniteHO T) DEnv (packAssign body) (packHyps H) p ↔
        PremiseEval DSrc body H p
  | Ξ, H, .eq s t₁ t₂ => by
      simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
      exact hEquiv H (.eq s (instAt body t₁) (instAt body t₂))
  | Ξ, H, .step s t₁ t₂ => by
      simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
      exact hEquiv H (.step s (instAt body t₁) (instAt body t₂))
  | Ξ, H, .judg j s t => by
      simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
      exact hEquiv H (.judg j s (instAt body t))
  | Ξ, H, .absent j s t => by
      simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
      exact hEquiv H (.absent j s (instAt body t))
  | Ξ, H, .freshWith b jh sh hyp pBody => by
      have hRules := mem_compileFiniteHO_rules T
      simp only [EnvPremiseEval, PremiseEval, hRules.2.2.2.2.2.2.1, hRules.2.2.2.2.2.2.2.1, true_and,
        instEnvUnder_packAssign, bind_enterSub_packTerm, liftEnvHyps_packHyps]
      exact premiseEval_iff_env hEquiv body (⟨jh, sh, instAt body hyp⟩ :: weakenHyps [b] H) pBody

omit [Fintype S.Srt] [∀ s, Fintype (S.Op s)] in
private theorem argsStepAt_to_env {Γ : Ctx S}
    {RSrc : ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop}
    {REnv : ∀ (_bs : Ctx S) (r : S.Srt), EnvTerm S r → EnvTerm S r → Prop}
    (hStep : ∀ bs r (u u' : Term S (bs ++ Γ) r), RSrc bs r u u' → REnv bs r (packTerm u) (packTerm u')) :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {args args' : Args S as Γ},
      ArgsStepAt RSrc as idx args args' →
      EnvArgsStepAt REnv as idx (packArgsWith (frameEnv Γ) args) (packArgsWith (frameEnv Γ) args')
  | _, _, _, _, .zero (bs := bs) (hd := hd) (hd' := hd') tl hHd =>
      EnvArgsStepAt.zero (packArgsWith (frameEnv Γ) tl)
        (by
          change REnv bs _ (Mettapedia.OSLF.Binding.bind (enterSub bs) (packTermUnder bs hd)) (packTerm hd')
          rw [bind_enterSub_packTerm]
          exact hStep bs _ hd hd' hHd)
        (by
          change packTermUnder bs hd' = frameBetaNorm (Mettapedia.OSLF.Binding.bind (exitSub bs) (packTerm hd'))
          exact (frameBetaNorm_exitSub_packTerm bs hd').symm)
  | _, _, _, _, .succ hd hTl =>
      EnvArgsStepAt.succ (packTermWith (liftPackEnv (frameEnv Γ) _) hd)
        (argsStepAt_to_env hStep hTl)

omit [Fintype S.Srt] [∀ s, Fintype (S.Op s)] in
private theorem envArgsStepAt_to_src {Γ : Ctx S}
    {RSrc : ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop}
    {REnv : ∀ (_bs : Ctx S) (r : S.Srt), EnvTerm S r → EnvTerm S r → Prop}
    (hSound : ∀ bs r (u : Term S (bs ++ Γ) r) (v : EnvTerm S r),
      REnv bs r (packTerm u) v → ∃ u' : Term S (bs ++ Γ) r, v = packTerm u' ∧ RSrc bs r u u') :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length}
      (args : Args S as Γ)
      {argsEnv' : Args (envSig S) (as.map fun p => (p.1.map some, some p.2)) [none]},
      EnvArgsStepAt REnv as idx (packArgsWith (frameEnv Γ) args) argsEnv' →
      ∃ args' : Args S as Γ, argsEnv' = packArgsWith (frameEnv Γ) args' ∧
        ArgsStepAt RSrc as idx args args'
  | [], _, .nil, _, hEnv => by cases hEnv
  | (bs, r) :: _, _, .cons hd tl, _, hEnv => by
      cases hEnv with
      | zero _ hMid hEqHd =>
          change REnv bs r (Mettapedia.OSLF.Binding.bind (enterSub bs) (packTermUnder bs hd)) _ at hMid
          rw [bind_enterSub_packTerm] at hMid
          obtain ⟨hd', rfl, hSrc⟩ := hSound bs r hd _ hMid
          refine ⟨.cons hd' tl, ?_, .zero tl hSrc⟩
          subst hEqHd
          simp only [packArgsWith]
          exact congrArg (fun x => Args.cons x _) (frameBetaNorm_exitSub_packTerm bs hd')
      | succ _ hTl =>
          obtain ⟨tl', rfl, hSrc⟩ := envArgsStepAt_to_src hSound tl hTl
          exact ⟨.cons hd tl', rfl, .succ hd hSrc⟩

omit [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)] in
private theorem packTerm_eq_obj {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s)
    (o : S.Op s)
    (args : Args (envSig S) ((S.arity o).map fun p => (p.1.map some, some p.2)) [none])
    (h : packTerm t = Term.op (S := envSig S) (.obj o) args) :
    ∃ targs : Args S (S.arity o) Γ, t = .op o targs ∧ args = packArgsWith (frameEnv Γ) targs := by
  cases t with
  | var y => simp [packTerm, packTermWith, frameEnv, fProj] at h
  | op o' targs =>
      simp only [packTerm, packTermWith] at h
      have hO : o' = o := EnvOp.obj.inj (Term.op.inj h).1
      subst hO
      exact ⟨targs, rfl, (eq_of_heq (Term.op.inj h).2).symm⟩

/-- Packaged-target soundness invariant at derivation height `n`. -/
private def HeightSoundInv (T : FiniteHOTheory S Judg) (k : ℕ)
    (prevSrc : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (prevEnv : Option (EnvHyps S Judg → EnvGoal S Judg → Prop)) (n : ℕ) : Prop :=
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) {s : S.Srt} (t₁ : Term S Γ s) (u₂ : EnvTerm S s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.eqStep s (packTerm t₁) u₂) →
    ∃ t₂ : Term S Γ s, u₂ = packTerm t₂ ∧ TheoryDerivesAtN T k prevSrc n H (.eqStep s t₁ t₂)) ∧
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) {s : S.Srt} (t₁ : Term S Γ s) (u₂ : EnvTerm S s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.eq s (packTerm t₁) u₂) →
    ∃ t₂ : Term S Γ s, u₂ = packTerm t₂ ∧ TheoryDerivesAtN T k prevSrc n H (.eq s t₁ t₂)) ∧
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) {s : S.Srt} (t₁ : Term S Γ s) (u₂ : EnvTerm S s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.rwStep s (packTerm t₁) u₂) →
    ∃ t₂ : Term S Γ s, u₂ = packTerm t₂ ∧ TheoryDerivesAtN T k prevSrc n H (.rwStep s t₁ t₂)) ∧
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) {s : S.Srt} (t₁ : Term S Γ s) (u₂ : EnvTerm S s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.step s (packTerm t₁) u₂) →
    ∃ t₂ : Term S Γ s, u₂ = packTerm t₂ ∧ TheoryDerivesAtN T k prevSrc n H (.step s t₁ t₂)) ∧
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (j : Judg) {s : S.Srt} (t : Term S Γ s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.judg j s (packTerm t)) →
    TheoryDerivesAtN T k prevSrc n H (.judg j s t)) ∧
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (j : Judg) {s : S.Srt} (t : Term S Γ s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.hypLookup j s (packTerm t)) →
    TheoryDerivesAtN T k prevSrc n H (.hypLookup j s t)) ∧
  (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (j : Judg) {s : S.Srt} (t : Term S Γ s),
    FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (.absent j s (packTerm t)) →
    TheoryDerivesAtN T k prevSrc n H (.absent j s t))

private theorem heightSoundInv_to_sound {T : FiniteHOTheory S Judg} {k : ℕ}
    {prevSrc : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop)}
    {prevEnv : Option (EnvHyps S Judg → EnvGoal S Judg → Prop)} {n : ℕ}
    (hInv : HeightSoundInv T k prevSrc prevEnv n)
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ)
    (hE : FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (packGoal g)) :
    TheoryDerivesAtN T k prevSrc n H g := by
  cases g with
  | eqStep s t₁ t₂ =>
      obtain ⟨t₂', hEq, hD⟩ := hInv.1 H t₁ (packTerm t₂) hE
      exact (packTerm_injective hEq) ▸ hD
  | eq s t₁ t₂ =>
      obtain ⟨t₂', hEq, hD⟩ := hInv.2.1 H t₁ (packTerm t₂) hE
      exact (packTerm_injective hEq) ▸ hD
  | rwStep s t₁ t₂ =>
      obtain ⟨t₂', hEq, hD⟩ := hInv.2.2.1 H t₁ (packTerm t₂) hE
      exact (packTerm_injective hEq) ▸ hD
  | step s t₁ t₂ =>
      obtain ⟨t₂', hEq, hD⟩ := hInv.2.2.2.1 H t₁ (packTerm t₂) hE
      exact (packTerm_injective hEq) ▸ hD
  | judg j s t => exact hInv.2.2.2.2.1 H j t hE
  | hypLookup j s t => exact hInv.2.2.2.2.2.1 H j t hE
  | absent j s t => exact hInv.2.2.2.2.2.2 H j t hE

/-- Exact height-preserving soundness & completeness at stratum `k`! -/
private theorem compileFiniteHO_height_adequate (T : FiniteHOTheory S Judg) (k : ℕ)
    (prevSrc : Option (∀ Δ : Ctx S, TheoryHyps S Judg Δ → TheoryGoal S Judg Δ → Prop))
    (prevEnv : Option (EnvHyps S Judg → EnvGoal S Judg → Prop))
    (hPrev : match prevSrc, prevEnv with
      | none, none => True
      | some DS, some DE => ∀ (Δ : Ctx S) (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
          DE (packHyps H) (packGoal g) ↔ DS Δ H g
      | _, _ => False) :
    ∀ n : ℕ,
      HeightSoundInv T k prevSrc prevEnv n ∧
      (∀ {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
        TheoryDerivesAtN T k prevSrc n H g →
        FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv n (packHyps H) (packGoal g)) := by
  have hRules := mem_compileFiniteHO_rules T
  intro n
  induction n with
  | zero =>
      refine ⟨⟨fun {_} _ {_} _ _ h => False.elim h, fun {_} _ {_} _ _ h => False.elim h,
        fun {_} _ {_} _ _ h => False.elim h, fun {_} _ {_} _ _ h => False.elim h,
        fun {_} _ _ {_} _ h => False.elim h, fun {_} _ _ {_} _ h => False.elim h,
        fun {_} _ _ {_} _ h => False.elim h⟩,
        fun {_} _ _ h => False.elim h⟩
  | succ m ih =>
      have hEquivM : ∀ {Δ : Ctx S} (H : TheoryHyps S Judg Δ) (g : TheoryGoal S Judg Δ),
          FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv m (packHyps H) (packGoal g) ↔
            TheoryDerivesAtN T k prevSrc m H g := fun H g =>
        ⟨heightSoundInv_to_sound ih.1 H g, ih.2 H g⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · -- eqStep soundness
        intro Γ H s t₁ u₂ hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t₁ = u₁ at hStep
        generalize hGEq : EnvGoal.eqStep s u₁ u₂ = G at hStep
        cases hStep with
        | congEq o idx _ _ hEnvArgs =>
            cases hGEq
            subst hHEq
            obtain ⟨targs, rfl, hArgsEq⟩ := packTerm_eq_obj t₁ o _ hU1
            subst hArgsEq
            obtain ⟨targs', rfl, hSrcArgs⟩ := envArgsStepAt_to_src
              (fun bs r u v h => by
                rw [liftEnvHyps_packHyps] at h
                exact ih.1.1 (weakenHyps bs H) u v h) targs hEnvArgs
            exact ⟨.op o targs', rfl, TheoryStep.congEq o idx hSrcArgs⟩
        | eqFwd hR σ hPrems =>
            cases hGEq
            subst hHEq
            rename_i e
            have he : e ∈ T.equations := eqFwd_mem_compile_iff.mp hR
            obtain ⟨body, hLhs, rfl⟩ :=
              (instEnvClosed_match_iff e.lhs e.lhsMiller e.lhsAllMetas σ t₁).mp hU1.symm
            subst hLhs
            refine ⟨instClosed body e.rhs, instEnvClosed_packAssign body e.rhs,
              TheoryStep.eqFwd he body fun p hp =>
                (premiseEval_iff_env hEquivM body (Ξ := []) H p).mp (hPrems p hp)⟩
        | eqRev hR σ hPrems =>
            cases hGEq
            subst hHEq
            rename_i e
            have he : e ∈ T.equations := eqRev_mem_compile_iff.mp hR
            obtain ⟨body, hRhs, rfl⟩ :=
              (instEnvClosed_match_iff e.rhs e.rhsMiller e.rhsAllMetas σ t₁).mp hU1.symm
            subst hRhs
            refine ⟨instClosed body e.lhs, instEnvClosed_packAssign body e.lhs,
              TheoryStep.eqRev he body fun p hp =>
                (premiseEval_iff_env hEquivM body (Ξ := []) H p).mp (hPrems p hp)⟩
        | _ => cases hGEq
      · -- eq soundness
        intro Γ H s t₁ u₂ hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t₁ = u₁ at hStep
        generalize hGEq : EnvGoal.eq s u₁ u₂ = G at hStep
        cases hStep with
        | exchangeStay u _ =>
            cases hGEq
            exact ⟨t₁, hU1.symm, TheoryStep.eqRefl t₁⟩
        | exchangeStep _ h1 h2 =>
            cases hGEq
            subst hHEq; subst hU1
            obtain ⟨t₂, rfl, hD1⟩ := ih.1.1 H t₁ _ h1
            obtain ⟨t₃, rfl, hD2⟩ := ih.1.2.1 H t₂ u₂ h2
            exact ⟨t₃, rfl, TheoryStep.eqTrans hD1 hD2⟩
        | _ => cases hGEq
      · -- rwStep soundness
        intro Γ H s t₁ u₂ hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t₁ = u₁ at hStep
        generalize hGEq : EnvGoal.rwStep s u₁ u₂ = G at hStep
        cases hStep with
        | congRw o idx _ _ hEnvArgs =>
            cases hGEq
            subst hHEq
            obtain ⟨targs, rfl, hArgsEq⟩ := packTerm_eq_obj t₁ o _ hU1
            subst hArgsEq
            obtain ⟨targs', rfl, hSrcArgs⟩ := envArgsStepAt_to_src
              (fun bs r u v h => by
                rw [liftEnvHyps_packHyps] at h
                exact ih.1.2.2.1 (weakenHyps bs H) u v h) targs hEnvArgs
            exact ⟨.op o targs', rfl, TheoryStep.congRw o idx hSrcArgs⟩
        | rwRule hR σ hPrems =>
            cases hGEq
            subst hHEq
            rename_i r
            have hr : r ∈ T.rewrites := rwRule_mem_compile_iff.mp hR
            obtain ⟨body, hLhs, rfl⟩ :=
              (instEnvClosed_match_iff r.lhs r.lhsMiller r.lhsAllMetas σ t₁).mp hU1.symm
            subst hLhs
            refine ⟨instClosed body r.rhs, instEnvClosed_packAssign body r.rhs,
              TheoryStep.rwRule hr body fun p hp =>
                (premiseEval_iff_env hEquivM body (Ξ := []) H p).mp (hPrems p hp)⟩
        | _ => cases hGEq
      · -- step soundness
        intro Γ H s t₁ u₂ hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t₁ = u₁ at hStep
        generalize hGEq : EnvGoal.step s u₁ u₂ = G at hStep
        cases hStep with
        | stepMod _ h1 h2 h3 =>
            cases hGEq
            subst hHEq; subst hU1
            obtain ⟨m₁, rfl, hD1⟩ := ih.1.2.1 H t₁ _ h1
            obtain ⟨m₂, rfl, hD2⟩ := ih.1.2.2.1 H m₁ _ h2
            obtain ⟨t₂, rfl, hD3⟩ := ih.1.2.1 H m₂ u₂ h3
            exact ⟨t₂, rfl, TheoryStep.stepMod hD1 hD2 hD3⟩
        | _ => cases hGEq
      · -- judg soundness
        intro Γ H j s t hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t = u₁ at hStep
        generalize hGEq : EnvGoal.judg j s u₁ = G at hStep
        cases hStep with
        | hypStart _ hLk =>
            cases hGEq
            subst hHEq; subst hU1
            exact TheoryStep.hypStart (ih.1.2.2.2.2.2.1 H j t hLk)
        | infRule hR hRk σ hPrems =>
            cases hGEq
            subst hHEq
            rename_i inf rk
            obtain ⟨hinf, rfl⟩ := infRule_mem_compile_iff.mp hR
            obtain ⟨body, hLhs, rfl⟩ :=
              (instEnvClosed_match_iff inf.lhs inf.lhsMiller inf.lhsAllMetas σ t).mp hU1.symm
            subst hLhs
            exact TheoryStep.infRule hinf hRk body
              (fun p hp => (premiseEval_iff_env hEquivM body (Ξ := []) H p).mp (hPrems p hp))
        | _ => cases hGEq
      · -- hypLookup soundness
        intro Γ H j s t hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t = u₁ at hStep
        generalize hGEq : EnvGoal.hypLookup j s u₁ = G at hStep
        cases hStep with
        | hypHit _ =>
            cases hGEq
            cases H with
            | nil => simp [packHyps] at hHEq
            | cons hd tl =>
                rcases hd with ⟨j', s', t'⟩
                simp only [packHyps, List.map_cons, List.cons.injEq] at hHEq
                obtain ⟨hHead, _⟩ := hHEq
                have hJ : j' = j := congrArg Sigma.fst hHead
                subst hJ
                have hHead2 := eq_of_heq (Sigma.mk.inj hHead).2
                have hS : s' = s := congrArg Sigma.fst hHead2
                subst hS
                have hT : packTerm t' = u₁ := eq_of_heq (Sigma.mk.inj hHead2).2
                have hTeq : t' = t := packTerm_injective (hT.trans hU1.symm)
                subst hTeq
                exact TheoryStep.hypHit
        | hypSkip _ hTail =>
            cases hGEq
            subst hU1
            cases H with
            | nil => simp [packHyps] at hHEq
            | cons hd tl =>
                simp only [packHyps, List.map_cons, List.cons.injEq] at hHEq
                rw [← hHEq.2] at hTail
                exact TheoryStep.hypSkip (ih.1.2.2.2.2.2.1 tl j t hTail)
        | _ => cases hGEq
      · -- absent soundness
        intro Γ H j s t hStep
        generalize hHEq : packHyps H = HE at hStep
        generalize hU1 : packTerm t = u₁ at hStep
        generalize hGEq : EnvGoal.absent j s u₁ = G at hStep
        cases hStep with
        | absentH _ hPEq hRk hNot =>
            cases hGEq
            subst hHEq; subst hU1
            cases prevSrc with
            | none => rw [hPEq] at hPrev; exact False.elim hPrev
            | some DS =>
                rw [hPEq] at hPrev
                exact TheoryStep.absentRule rfl hRk (fun hS => hNot ((hPrev Γ H (.judg j s t)).mpr hS))
        | _ => cases hGEq
      · -- completeness (TheoryDerivesAtN → FHOProgramDerivesAtN)
        intro Γ H g hStep
        cases hStep with
        | hypStart h1 => exact FHOProgramStep.hypStart hRules.2.2.2.1 (ih.2 _ _ h1)
        | hypHit => exact FHOProgramStep.hypHit hRules.2.2.2.2.1
        | hypSkip h1 => exact FHOProgramStep.hypSkip hRules.2.2.2.2.2.1 (ih.2 _ _ h1)
        | eqRefl t => exact FHOProgramStep.exchangeStay (packTerm t) hRules.1
        | eqTrans h1 h2 => exact FHOProgramStep.exchangeStep hRules.2.1 (ih.2 _ _ h1) (ih.2 _ _ h2)
        | stepMod h1 h2 h3 =>
            exact FHOProgramStep.stepMod hRules.2.2.1 (ih.2 _ _ h1) (ih.2 _ _ h2) (ih.2 _ _ h3)
        | congEq o idx hArgs =>
            have hCong := hRules.2.2.2.2.2.2.2.2.2.1 o idx
            exact FHOProgramStep.congEq o idx hCong.1 hCong.2.1
              (argsStepAt_to_env (fun bs r u u' h => by
                rw [liftEnvHyps_packHyps]
                exact ih.2 (weakenHyps bs H) (.eqStep r u u') h) hArgs)
        | congRw o idx hArgs =>
            have hCong := hRules.2.2.2.2.2.2.2.2.2.1 o idx
            exact FHOProgramStep.congRw o idx hCong.2.2.1 hCong.2.2.2
              (argsStepAt_to_env (fun bs r u u' h => by
                rw [liftEnvHyps_packHyps]
                exact ih.2 (weakenHyps bs H) (.rwStep r u u') h) hArgs)
        | eqFwd he body hPrems =>
            have hR := (hRules.2.2.2.2.2.2.2.2.2.2.1 _ he).1
            change FHOProgramStep _ _ _ _ _ _ _
            simpa only [packGoal, ← instEnvClosed_packAssign] using
              FHOProgramStep.eqFwd (P := compileFiniteHO T) (k := k) (rank := T.rank)
                (prevD := prevEnv) (D := FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv m)
                hR (packAssign body)
                (fun p hp => (premiseEval_iff_env hEquivM body (Ξ := []) H p).mpr (hPrems p hp))
        | eqRev he body hPrems =>
            have hR := (hRules.2.2.2.2.2.2.2.2.2.2.1 _ he).2
            change FHOProgramStep _ _ _ _ _ _ _
            simpa only [packGoal, ← instEnvClosed_packAssign] using
              FHOProgramStep.eqRev (P := compileFiniteHO T) (k := k) (rank := T.rank)
                (prevD := prevEnv) (D := FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv m)
                hR (packAssign body)
                (fun p hp => (premiseEval_iff_env hEquivM body (Ξ := []) H p).mpr (hPrems p hp))
        | rwRule hr body hPrems =>
            have hR := hRules.2.2.2.2.2.2.2.2.2.2.2.1 _ hr
            change FHOProgramStep _ _ _ _ _ _ _
            simpa only [packGoal, ← instEnvClosed_packAssign] using
              FHOProgramStep.rwRule (P := compileFiniteHO T) (k := k) (rank := T.rank)
                (prevD := prevEnv) (D := FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv m)
                hR (packAssign body)
                (fun p hp => (premiseEval_iff_env hEquivM body (Ξ := []) H p).mpr (hPrems p hp))
        | infRule hinf hRk body hPrems =>
            have hR := hRules.2.2.2.2.2.2.2.2.2.2.2.2 _ hinf
            change FHOProgramStep _ _ _ _ _ _ _
            simpa only [packGoal, ← instEnvClosed_packAssign] using
              FHOProgramStep.infRule (P := compileFiniteHO T) (k := k) (rank := T.rank)
                (prevD := prevEnv) (D := FHOProgramDerivesAtN (compileFiniteHO T) k T.rank prevEnv m)
                hR hRk (packAssign body)
                (fun p hp => (premiseEval_iff_env hEquivM body (Ξ := []) H p).mpr (hPrems p hp))
        | absentRule hPEq hRk hNot =>
            cases prevEnv with
            | none => rw [hPEq] at hPrev; exact False.elim hPrev
            | some DE =>
                rw [hPEq] at hPrev
                exact FHOProgramStep.absentH (hRules.2.2.2.2.2.2.2.2.1 _) rfl hRk
                  (fun hE => hNot ((hPrev Γ H (.judg _ _ _)).mp hE))

/-- **Main Adequacy Theorem of Section 2 (`compileFiniteHO_adequate`)**:
For ANY `FiniteHOTheory T` over ANY finite many-sorted binding signature `S` (WITH arbitrary
binders!), ANY stratum `k : ℕ`, ANY ambient binder depth `d = Γ.length` (`Γ : Ctx S` —
unbounded!), ANY scoped hypothesis list `H`, and ANY goal `g`:
the **SINGLE fixed strictly finite closed-context program** `compileFiniteHO T` derives
`packGoal g` under `packHyps H` **if and only if** `T` derives `g` under `H`! -/
theorem compileFiniteHO_adequate (T : FiniteHOTheory S Judg) :
    ∀ (k : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
      FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g) ↔
        TheoryDerives T k H g
  | 0, _, H, g => by
      have hH := compileFiniteHO_height_adequate T 0 none none trivial
      exact ⟨fun ⟨n, hn⟩ => ⟨n, heightSoundInv_to_sound (hH n).1 H g hn⟩,
             fun ⟨n, hn⟩ => ⟨n, (hH n).2 H g hn⟩⟩
  | k + 1, _, H, g => by
      have hH := compileFiniteHO_height_adequate T (k + 1)
        (some (fun Δ H' g' => TheoryDerives T k (Γ := Δ) H' g'))
        (some (FHOProgramDerives (compileFiniteHO T) T.rank k))
        (fun Δ H' g' => compileFiniteHO_adequate T k (Γ := Δ) H' g')
      exact ⟨fun ⟨n, hn⟩ => ⟨n, heightSoundInv_to_sound (hH n).1 H g hn⟩,
             fun ⟨n, hn⟩ => ⟨n, (hH n).2 H g hn⟩⟩

end AdequacyProof

end FiniteHOCompilationCore

end FrameBetaNorm

end EnvPackaging

/-! ### Part 2C: Exact Finiteness Separation vs Depth-Indexed Second-Order Programs -/

namespace FinitenessSeparation

open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations)
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment instantiateObservation
  instantiateObservation_comp)
open MeTTaCalculus.OccurrenceCommits (Enabled)
open GSLTCompilation.GuardedBridge (ScopedAtom ScopedCarriesBag scopedLabel)
open GSLTCompilation.Compilation (compileHOGSLT)
open GSLTCompilation.SiteFinitenessAudit (compileHOGSLT_depth_infinite_when_binders)

/-- Maximum ambient binder-context depth mentioned across a rule's `take` and `read` patterns. -/
def ruleMaxObsDepth {S : Signature} (r : RuleSyntax.Rule (Terms S)) : ℕ :=
  ((r.body.take ++ r.body.read).map fun obs => obs.1.length).foldr max 0

private theorem le_foldr_max : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0
  | [], _, h => nomatch h
  | a :: rest, x, h => by
      rcases List.mem_cons.mp h with rfl | hIn
      · exact Nat.le_max_left x _
      · exact Nat.le_trans (le_foldr_max rest x hIn) (Nat.le_max_right a _)

private theorem obs_depth_le_ruleMaxObsDepth {S : Signature} (r : RuleSyntax.Rule (Terms S))
    {obs : Terms S r.locals} (hMem : obs ∈ r.body.take ++ r.body.read) :
    obs.1.length ≤ ruleMaxObsDepth r :=
  le_foldr_max _ obs.1.length (List.mem_map.mpr ⟨obs, hMem, rfl⟩)

/-- **Depth Ceiling of Any Finite-Site Context-Indexed Second-Order Program
(`finite_ctx_indexed_program_misses_depth_succ`)**:
For ANY binding signature `S` and ANY finite-site `RuleSyntax.Program (Terms S)` whose
rules each consume or read at least one context-indexed observation, there exists a finite
maximum depth `D : ℕ` such that NO `RuleSyntax.Transition` can fire from ANY grounded state
whose present atoms all sit at binder depth strictly exceeding `D` (in particular at depth `D + 1`)! -/
theorem finite_ctx_indexed_program_misses_depth_succ {S : Signature} {O : Type} [DecidableEq O]
    {atomSort : S.Srt} (P : RuleSyntax.Program (Terms S)) [Finite P.Site]
    (hHasObs : ∀ i : P.Site, (P.rule i).body.take ≠ [] ∨ (P.rule i).body.read ≠ []) :
    ∃ D : ℕ, ∀ (w w' : RuleSyntax.State (Terms S) O) (M : Multiset (ScopedAtom S atomSort)),
      ScopedCarriesBag w M →
      (∀ a ∈ M, D < a.1.length) →
      ¬ RuleSyntax.Transition (contextual S) O (declarations S) P w w' := by
  classical
  let _ : Fintype P.Site := Fintype.ofFinite P.Site
  refine ⟨Finset.univ.sup (fun i : P.Site => ruleMaxObsDepth (P.rule i)), ?_⟩
  intro w w' M hCarry hDeep hTrans
  obtain ⟨f, hAdmits, _⟩ := hTrans
  obtain ⟨hShapes, hEnab, ⟨b, σ, hSol⟩, _⟩ := hAdmits
  obtain ⟨_, term, hTerm, hBag⟩ := hCarry
  let i : P.Site := f.site
  have hRuleEq : P.rule i = f.rule := f.occurrence.2
  have hObsLe : ∀ obs ∈ f.rule.body.take ++ f.rule.body.read,
      obs.1.length ≤ Finset.univ.sup (fun j : P.Site => ruleMaxObsDepth (P.rule j)) := by
    intro obs hMem
    have h1 := obs_depth_le_ruleMaxObsDepth f.rule hMem
    have hDepthEq : ruleMaxObsDepth f.rule = ruleMaxObsDepth (P.rule i) :=
      congrArg ruleMaxObsDepth hRuleEq.symm
    rw [hDepthEq] at h1
    exact Nat.le_trans h1 (Finset.le_sup (f := fun j : P.Site => ruleMaxObsDepth (P.rule j))
      (Finset.mem_univ i))
  have hKnow := f.knowledge_solved (X := contextual S) (s := w) hSol
  rcases hHasObs i with hTakeNe | hReadNe
  · rw [hRuleEq] at hTakeNe
    cases hTk : f.rule.body.take with
    | nil => exact hTakeNe hTk
    | cons p ps =>
        cases hSel : f.selection.taken with
        | nil =>
            have hLen := hShapes.2.2.2.1
            rw [hTk, hSel] at hLen
            cases hLen
        | cons o os =>
            have hoMem : o ∈ f.selection.taken := by rw [hSel]; exact List.mem_cons_self
            have hoPres : o ∈ w.present := hEnab.taken_subset (by simp [Selection.commit, hoMem])
            have hZipMem : (instantiateObservation f.opening p, o) ∈
                (f.opened (contextual S)).take.zip f.selection.taken := by
              rw [RuleSyntax.Firing.opened, RuleInstance.map, hTk, hSel]
              exact List.mem_cons_self
            have hEq := f.take_solved (X := contextual S) (s := w) hSol hZipMem
            change instantiateObservation σ (instantiateObservation f.opening p) =
              instantiateObservation σ (instantiateObservation ((declarations S).weaken f.ext) (w.label o)) at hEq
            rw [instantiateObservation_comp, instantiateObservation_comp] at hEq
            have hRHS := hTerm o hoPres b (Assignment.compose σ ((declarations S).weaken f.ext)) hKnow
            rw [hRHS] at hEq
            have hCtxEq : p.1 = (term o).1 := by
              have hFst := congrArg Sigma.fst hEq
              exact hFst
            have hLeD : (term o).1.length ≤
                Finset.univ.sup (fun j : P.Site => ruleMaxObsDepth (P.rule j)) := by
              rw [← hCtxEq]
              exact hObsLe p (List.mem_append_left _ (by rw [hTk]; exact List.mem_cons_self))
            have hGtD : Finset.univ.sup (fun j : P.Site => ruleMaxObsDepth (P.rule j)) <
                (term o).1.length :=
              hDeep (term o) (hBag ▸ Multiset.mem_map_of_mem term hoPres)
            omega
  · rw [hRuleEq] at hReadNe
    cases hRd : f.rule.body.read with
    | nil => exact hReadNe hRd
    | cons p ps =>
        cases hSel : f.selection.read with
        | nil =>
            have hLen := hShapes.2.2.2.2.1
            rw [hRd, hSel] at hLen
            cases hLen
        | cons o os =>
            have hoMem : o ∈ f.selection.read := by rw [hSel]; exact List.mem_cons_self
            have hoPres : o ∈ w.present := hEnab.kept_subset (by simp [Selection.commit, hoMem])
            have hZipMem : (instantiateObservation f.opening p, o) ∈
                (f.opened (contextual S)).read.zip f.selection.read := by
              rw [RuleSyntax.Firing.opened, RuleInstance.map, hRd, hSel]
              exact List.mem_cons_self
            have hEq := f.read_solved (X := contextual S) (s := w) hSol hZipMem
            change instantiateObservation σ (instantiateObservation f.opening p) =
              instantiateObservation σ (instantiateObservation ((declarations S).weaken f.ext) (w.label o)) at hEq
            rw [instantiateObservation_comp, instantiateObservation_comp] at hEq
            have hRHS := hTerm o hoPres b (Assignment.compose σ ((declarations S).weaken f.ext)) hKnow
            rw [hRHS] at hEq
            have hCtxEq : p.1 = (term o).1 := congrArg Sigma.fst hEq
            have hLeD : (term o).1.length ≤
                Finset.univ.sup (fun j : P.Site => ruleMaxObsDepth (P.rule j)) := by
              rw [← hCtxEq]
              exact hObsLe p (List.mem_append_right _ (by rw [hRd]; exact List.mem_cons_self))
            have hGtD : Finset.univ.sup (fun j : P.Site => ruleMaxObsDepth (P.rule j)) <
                (term o).1.length :=
              hDeep (term o) (hBag ▸ Multiset.mem_map_of_mem term hoPres)
            omega

/-- **Exact Finiteness Separation Theorem (`depth_indexed_second_order_infinite_vs_finite_ho`)**:
Contrasts directly:
1. Context-indexed second-order `compileHOGSLT` over any signature with a binder has
   infinitely many sites (`ℕ ↪ Site`), and ANY finite-site context-indexed `RuleSyntax.Program`
   has a finite ceiling `D : ℕ` above which it CANNOT match any atom at depth `D + 1`;
2. Higher-order Church-frame compilation `compileFiniteHO T` over ANY finite binding
   signature (WITH arbitrary binders!) produces a **strictly finite** closed-context rule
   list whose cardinality is independent of depth AND is sound & complete at EVERY binder
   depth `d : ℕ`! -/
theorem depth_indexed_second_order_infinite_vs_finite_ho
    {Sg : GSLTCompilation.HOSig} {Judg₂ : Type} [Nonempty Sg.Binder]
    (T₂ : GSLTCompilation.HOGSLT.Theory Sg Judg₂)
    (mask : GSLTCompilation.HOGSLT.DepNode Judg₂ → Prop)
    {S : Signature} [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
    {Judg : Type} [Fintype Judg] (T : FiniteHOTheory S Judg) :
    (∃ f : ℕ → (compileHOGSLT T₂ mask).Site, Function.Injective f) ∧
    (∀ {O : Type} [DecidableEq O] {atomSort : S.Srt}
      (P : RuleSyntax.Program (Terms S)) [Finite P.Site],
      (∀ i : P.Site, (P.rule i).body.take ≠ [] ∨ (P.rule i).body.read ≠ []) →
      ∃ D : ℕ, ∀ (w w' : RuleSyntax.State (Terms S) O) (M : Multiset (ScopedAtom S atomSort)),
        ScopedCarriesBag w M → (∀ a ∈ M, D < a.1.length) →
        ¬ RuleSyntax.Transition (contextual S) O (declarations S) P w w') ∧
    ((compileFiniteHO T).rules.length =
      8 + Fintype.card Judg + 4 * argPositions S +
      2 * T.equations.length + T.rewrites.length + T.inferences.length ∧
     ∀ (k : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (g : TheoryGoal S Judg Γ),
       FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal g) ↔
         TheoryDerives T k H g) :=
  ⟨compileHOGSLT_depth_infinite_when_binders T₂ mask,
   fun P _ hHasObs => finite_ctx_indexed_program_misses_depth_succ P hHasObs,
   ⟨(compileFiniteHO_finite T).1, fun k {_} H g => compileFiniteHO_adequate T k H g⟩⟩

end FinitenessSeparation

end ChurchFrameFiniteHO

/-! ## Section 3: Equations, Hypothetical Scopes & Stratified Negation Under Binders -/

namespace EquationsAndScopes

open MillerSpines
open ChurchFrameFiniteHO

/-! ### Part 3A: Delayed Non-Miller Input Comparison & Equational Matching Boundary -/

section DelayedInputComparison

/-- The fresh 0-ary Miller slot head pattern `$slot` at index `0` in `([], s) :: M`. -/
def freshSlotHead (S : Signature) (M : List (MetaArity S)) (s : S.Srt) :
    Term (withMetas S (([], s) :: M)) [] s :=
  Term.op (S := withMetas S (([], s) :: M))
    (.inr (MetaOp.mk (M := ([], s) :: M) ⟨0, Nat.zero_lt_succ M.length⟩)) .nil

/-- `freshSlotHead` is ALWAYS a left-linear Miller pattern (even when replacing a non-Miller
computed input pattern!). -/
theorem freshSlotHead_isMiller_linear (S : Signature) [DecidableEq S.Srt]
    (M : List (MetaArity S)) (s : S.Srt) :
    IsMillerPattern (freshSlotHead S M s) ∧ IsLinearTerm (freshSlotHead S M s) := by
  refine ⟨⟨RenInj.empty [], fun _ v => nomatch v⟩, ?_⟩
  intro i
  simp only [freshSlotHead, metaCount, metaCountArgs, Nat.add_zero]
  split <;> omega

/-- **Exact Delayed Input Comparison Equivalence (`delayed_input_comparison_iff`)**:
Replacing ANY arbitrary (possibly non-Miller!) clause head input pattern `pat` with a
fresh 0-ary Miller variable slot `freshSlotHead S M s` plus an explicit delayed equality
check `EqRel $slot (instClosed body pat)` preserves the EXACT set of matching solutions
for ANY equivalence relation `EqRel` (including both syntactic `Eq` and equational
conversion `TheoryDerives T k H (.eq s · ·)`!). -/
theorem delayed_input_comparison_iff {S : Signature} {M : List (MetaArity S)} {Γ : Ctx S}
    {s : S.Srt} (pat : Term (withMetas S M) [] s)
    (Prem : ContextualAssignment S M Γ → Prop)
    (EqRel : Term S Γ s → Term S Γ s → Prop)
    (t : Term S Γ s) :
    (∃ body : ContextualAssignment S M Γ, EqRel t (instClosed body pat) ∧ Prem body) ↔
    (∃ body' : ContextualAssignment S (([], s) :: M) Γ,
      instClosed body' (freshSlotHead S M s) = t ∧
      EqRel (body' ⟨0, Nat.zero_lt_succ _⟩) (instClosed (fun i => body' i.succ) pat) ∧
      Prem (fun i => body' i.succ)) := by
  have hSlotVal : ∀ (body' : ContextualAssignment S (([], s) :: M) Γ),
      instClosed body' (freshSlotHead S M s) = body' ⟨0, Nat.zero_lt_succ _⟩ := by
    intro body'
    simp only [instClosed, freshSlotHead, ContextualAssignment.instantiate,
      ContextualAssignment.apply, ContextualAssignment.instantiateArgs]
    have hSub : ContextualAssignment.joinSub (argsToSub (S := S) (bs := []) (Γ := Γ) .nil)
        (fun s' (v' : Var Γ s') => Term.var v') = fun s' (v' : Var Γ s') => Term.var v' := by
      funext r v; rfl
    rw [hSub]
    exact (bind_var_eq_rename (fun _ v => v) (body' ⟨0, Nat.zero_lt_succ _⟩)).trans (rename_id _)
  constructor
  · rintro ⟨body, hEq, hPrem⟩
    let body' : ContextualAssignment S (([], s) :: M) Γ := fun i =>
      Fin.cases (motive := fun j => Term S (((([], s) :: M).get j).1 ++ Γ) ((([], s) :: M).get j).2)
        t (fun j => body j) i
    refine ⟨body', ?_, ?_, ?_⟩
    · rw [hSlotVal]; rfl
    · exact hEq
    · exact hPrem
  · rintro ⟨body', hHead, hEq, hPrem⟩
    rw [hSlotVal] at hHead
    rw [hHead] at hEq
    exact ⟨fun i => body' i.succ, hEq, hPrem⟩

/-- Corollary for syntactic matching (`EqRel = Eq`): even on a non-Miller pattern like `M[a]`,
delayed input comparison replaces non-Miller matching by unitary Miller slot matching plus
an explicit equality guard with 100% solution equivalence. -/
theorem delayed_input_comparison_eq_iff {S : Signature} {M : List (MetaArity S)} {Γ : Ctx S}
    {s : S.Srt} (pat : Term (withMetas S M) [] s)
    (Prem : ContextualAssignment S M Γ → Prop) (t : Term S Γ s) :
    (∃ body : ContextualAssignment S M Γ, instClosed body pat = t ∧ Prem body) ↔
    (∃ body' : ContextualAssignment S (([], s) :: M) Γ,
      instClosed body' (freshSlotHead S M s) = t ∧
      body' ⟨0, Nat.zero_lt_succ _⟩ = instClosed (fun i => body' i.succ) pat ∧
      Prem (fun i => body' i.succ)) := by
  simpa [eq_comm] using delayed_input_comparison_iff pat Prem Eq t

/-- **Orthogonal Forward `PairJoinable` Bridge (`orthogonal_exchange_iff_pairJoinable`)**:
Whenever a one-step oriented equational reduction `StepE` is confluent (`Confluent StepE`)
and generates the equational relation of `T` at `(k, H)`, compiled `compileFiniteHO T`
equational reachability coincides with two-sided forward `PairJoinable StepE`! -/
theorem orthogonal_exchange_iff_pairJoinable
    {S : Signature} [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
    {Judg : Type} [Fintype Judg] (T : FiniteHOTheory S Judg)
    (k : ℕ) {Γ : Ctx S} (H : TheoryHyps S Judg Γ) {s : S.Srt}
    (StepE : Term S Γ s → Term S Γ s → Prop)
    (hConf : Mettapedia.Logic.Relation.Confluent StepE)
    (hGen : ∀ t₁ t₂ : Term S Γ s, TheoryDerives T k H (.eq s t₁ t₂) ↔ EqvGen StepE t₁ t₂)
    (t₁ t₂ : Term S Γ s) :
    FHOProgramDerives (compileFiniteHO T) T.rank k (packHyps H) (packGoal (.eq s t₁ t₂)) ↔
      PairJoinable StepE t₁ t₂ :=
  (compileFiniteHO_adequate T k H (.eq s t₁ t₂)).trans
    ((hGen t₁ t₂).trans (pairJoinable_iff_eqvGen_of_confluent hConf).symm)

/-! #### Negative Separating Control: Dropping `exchange` Misses `comm` -/

namespace CommBoundary

inductive CommOp : Type where
  | a | b | ok | add
  deriving DecidableEq

instance : Fintype CommOp where
  elems := {.a, .b, .ok, .add}
  complete x := by cases x <;> simp

abbrev commSig : Signature where
  Srt := Unit
  Op _ := CommOp
  arity
    | .a => []
    | .b => []
    | .ok => []
    | .add => [([], ()), ([], ())]

abbrev commA {Γ : Ctx commSig} : Term commSig Γ () := .op .a .nil
abbrev commB {Γ : Ctx commSig} : Term commSig Γ () := .op .b .nil
abbrev commOk {Γ : Ctx commSig} : Term commSig Γ () := .op .ok .nil
abbrev commAdd {Γ : Ctx commSig} (x y : Term commSig Γ ()) : Term commSig Γ () :=
  .op .add (.cons x (.cons y .nil))

abbrev commMetas : List (MetaArity commSig) := [([], ()), ([], ())]

def commLHS : Term (withMetas commSig commMetas) [] () :=
  .op (.inl .add) (.cons (.op (.inr (.mk ⟨0, by decide⟩)) .nil)
    (.cons (.op (.inr (.mk ⟨1, by decide⟩)) .nil) .nil))

def commRHS : Term (withMetas commSig commMetas) [] () :=
  .op (.inl .add) (.cons (.op (.inr (.mk ⟨1, by decide⟩)) .nil)
    (.cons (.op (.inr (.mk ⟨0, by decide⟩)) .nil) .nil))

def commEq : HOEquation commSig Empty where
  metas := commMetas
  sort := ()
  lhs := commLHS
  rhs := commRHS
  premises := []
  lhsMiller := ⟨⟨RenInj.empty [], fun _ v => nomatch v⟩, ⟨RenInj.empty [], fun _ v => nomatch v⟩, trivial⟩
  lhsLinear := fun i => by fin_cases i <;> decide
  lhsAllMetas := fun i => by fin_cases i <;> decide
  rhsMiller := ⟨⟨RenInj.empty [], fun _ v => nomatch v⟩, ⟨RenInj.empty [], fun _ v => nomatch v⟩, trivial⟩
  rhsLinear := fun i => by fin_cases i <;> decide
  rhsAllMetas := fun i => by fin_cases i <;> decide

def rwAB : HORewriteRule commSig Empty where
  metas := []
  sort := ()
  lhs := .op (.inl .add) (.cons (.op (.inl .a) .nil) (.cons (.op (.inl .b) .nil) .nil))
  rhs := .op (.inl .ok) .nil
  premises := []
  lhsMiller := ⟨trivial, trivial, trivial⟩
  lhsLinear := fun i => Fin.elim0 i
  lhsAllMetas := fun i => Fin.elim0 i

def commTheory : FiniteHOTheory commSig Empty where
  rank := Empty.elim
  equations := [commEq]
  rewrites := [rwAB]
  inferences := []
  eqStratified := fun e he p hp => by simp only [List.mem_singleton] at he; subst he; cases hp
  rwStratified := fun r hr p hp => by simp only [List.mem_singleton] at hr; subst hr; cases hp
  infStratified := fun _ h => nomatch h

/-- Drop the nondeterministic `exchangeStep` rule from any compiled `FiniteHOProgram`. -/
def dropExchange {S : Signature} {Judg : Type} (P : FiniteHOProgram S Judg) :
    FiniteHOProgram S Judg where
  rules := P.rules.filter fun
    | .exchangeStep => false
    | _ => true

/-- **Positive side**: WITH `exchange`, `add(b, a) ~> ok` IS derivable in both `commTheory`
and `compileFiniteHO commTheory`! -/
theorem with_exchange_derives_comm :
    TheoryDerives commTheory 0 (Γ := []) [] (.step () (commAdd commB commA) commOk) ∧
    FHOProgramDerives (compileFiniteHO commTheory) commTheory.rank 0 []
      (packGoal (Γ := []) (.step () (commAdd commB commA) commOk)) := by
  have hSrc : TheoryDerives commTheory 0 (Γ := []) [] (.step () (commAdd commB commA) commOk) := by
    let bodyComm : ContextualAssignment commSig commMetas [] := fun i =>
      Fin.cases (motive := fun j => Term commSig ((commMetas.get j).1 ++ []) (commMetas.get j).2)
        commB (fun j => Fin.cases (motive := fun k => Term commSig ((commMetas.get k.succ).1 ++ []) (commMetas.get k.succ).2)
          commA (fun k => Fin.elim0 k) j) i
    have hEqStep : TheoryDerivesAtN commTheory 0 none 1 (Γ := []) []
        (.eqStep () (commAdd commB commA) (commAdd commA commB)) :=
      TheoryStep.eqFwd (T := commTheory) (k := 0) (prevD := none)
        (D := TheoryDerivesAtN commTheory 0 none 0) (H := []) (e := commEq)
        List.mem_cons_self bodyComm (fun _ h => nomatch h)
    have hEq : TheoryDerivesAtN commTheory 0 none 2 (Γ := []) []
        (.eq () (commAdd commB commA) (commAdd commA commB)) :=
      TheoryStep.eqTrans hEqStep (TheoryStep.eqRefl _)
    have hRw : TheoryDerivesAtN commTheory 0 none 1 (Γ := []) []
        (.rwStep () (commAdd commA commB) commOk) :=
      TheoryStep.rwRule (T := commTheory) (k := 0) (prevD := none)
        (D := TheoryDerivesAtN commTheory 0 none 0) (H := []) (r := rwAB)
        List.mem_cons_self (fun i => Fin.elim0 i) (fun _ h => nomatch h)
    exact ⟨3, TheoryStep.stepMod hEq
      (theoryDerivesAtN_mono (n := 1) (m := 2) (by omega) hRw)
      (theoryDerivesAtN_mono (n := 1) (m := 2) (by omega) (TheoryStep.eqRefl (commOk (Γ := []))))⟩
  exact ⟨hSrc, (compileFiniteHO_adequate commTheory 0 (Γ := []) [] _).mpr hSrc⟩

/-- **Negative Boundary (`without_exchange_misses_comm`)**:
Dropping `exchangeStep` from `compileFiniteHO commTheory` makes `add(b, a) ~> ok`
**unprovable**, proving why explicit equational `exchange` (or orthogonal forward join)
is mathematically mandatory under unoriented equations like `comm`! -/
theorem without_exchange_misses_comm :
    ¬ FHOProgramDerives (dropExchange (compileFiniteHO commTheory)) commTheory.rank 0 []
      (packGoal (Γ := []) (.step () (commAdd commB commA) commOk)) := by
  have hNoEx : FiniteHORule.exchangeStep ∉ (dropExchange (compileFiniteHO commTheory)).rules := by
    simp [dropExchange]
  have hEqOnlyRefl : ∀ n (u v : EnvTerm commSig ()),
      FHOProgramDerivesAtN (dropExchange (compileFiniteHO commTheory)) 0 commTheory.rank none n []
        (.eq () u v) → u = v := by
    intro n
    cases n with
    | zero => intro _ _ h; exact False.elim h
    | succ m =>
        intro u v h
        generalize hG : EnvGoal.eq (S := commSig) (Judg := Empty) () u v = G at h
        cases h with
        | exchangeStay _ _ => cases hG; rfl
        | exchangeStep hIn _ _ => exact absurd hIn hNoEx
        | _ => cases hG
  have hNoRwBA : ∀ n,
      ¬ FHOProgramDerivesAtN (dropExchange (compileFiniteHO commTheory)) 0 commTheory.rank none n []
        (.rwStep () (packTerm (commAdd (Γ := []) commB commA)) (packTerm (commOk (Γ := [])))) := by
    intro n
    cases n with
    | zero => intro h; exact False.elim h
    | succ m =>
        intro h
        generalize hU1 : packTerm (commAdd (Γ := []) commB commA) = u₁ at h
        generalize hU2 : packTerm (commOk (Γ := [])) = u₂ at h
        generalize hG : EnvGoal.rwStep (S := commSig) (Judg := Empty) () u₁ u₂ = G at h
        cases h with
        | congRw o idx _ _ hArgs =>
            cases hG
            have hOk : o = .ok := EnvOp.obj.inj (Term.op.inj hU2).1.symm
            have hAdd : o = .add := EnvOp.obj.inj (Term.op.inj hU1).1.symm
            rw [hOk] at hAdd; cases hAdd
        | @rwRule _ r hIn σ _ =>
            cases hG
            have hInOrig : FiniteHORule.rwRule r ∈ (compileFiniteHO commTheory).rules :=
              (List.mem_filter.mp hIn).1
            have hMem : r ∈ commTheory.rewrites := by
              simpa [compileFiniteHO] using hInOrig
            simp only [commTheory, List.mem_singleton] at hMem
            subst hMem
            obtain ⟨body, hEqAB, _⟩ :=
              (instEnvClosed_match_iff rwAB.lhs rwAB.lhsMiller rwAB.lhsAllMetas σ
                (commAdd (Γ := []) commB commA)).mp hU1.symm
            cases hEqAB
        | _ => cases hG
  rintro ⟨n, hn⟩
  cases n with
  | zero => exact False.elim hn
  | succ m =>
      generalize hG : EnvGoal.step (S := commSig) (Judg := Empty) ()
        (packTerm (commAdd (Γ := []) commB commA)) (packTerm (commOk (Γ := []))) = G at hn
      cases hn with
      | stepMod _ h1 h2 h3 =>
          cases hG
          have hm1 := hEqOnlyRefl m _ _ h1
          have hm2 := hEqOnlyRefl m _ _ h3
          subst hm1; subst hm2
          exact hNoRwBA m h2

end CommBoundary

end DelayedInputComparison

/-! ### Part 3B: Church-Frame Hypothetical Scopes & Scoped `absent` Boundary -/

section HypotheticalScopesAndAbsent

/-- **Exact Church-Frame Scoped Hypothesis Adequacy (`scoped_hyp_adequate`)**:
At ANY ambient binder depth `Γ.length`, entering `fresh x : b in { with jh(hyp(x)) in { pBody(x) } }`
via `compileFiniteHO T` (`freshWithEnter`, `liftEnvHyps [b]`, `enterSub [b]`, `freshWithExit`)
is sound and complete with respect to source `PremiseEval (TheoryDerives T k)`. -/
theorem scoped_hyp_adequate
    {S : Signature} [DecidableEq S.Srt] [Fintype S.Srt] [∀ s, Fintype (S.Op s)]
    {Judg : Type} [Fintype Judg] (T : FiniteHOTheory S Judg)
    (k : ℕ) {M : List (MetaArity S)} {Γ : Ctx S}
    (body : ContextualAssignment S M Γ) (H : TheoryHyps S Judg Γ)
    (b : S.Srt) (jh : Judg) (sh : S.Srt)
    (hyp : Term (withMetas S M) [b] sh) (pBody : HOPremise S Judg M [b]) :
    EnvPremiseEval (compileFiniteHO T) (FHOProgramDerives (compileFiniteHO T) T.rank k)
        (packAssign body) (packHyps H) (.freshWith b jh sh hyp pBody) ↔
      PremiseEval (TheoryDerives T k) body (Ξ := []) H (.freshWith b jh sh hyp pBody) := by
  have hRules : FiniteHORule.freshWithEnter ∈ (compileFiniteHO T).rules ∧
      FiniteHORule.freshWithExit ∈ (compileFiniteHO T).rules :=
    ⟨by simp [compileFiniteHO], by simp [compileFiniteHO]⟩
  have hGen : ∀ {Ξ : Ctx S} (H' : TheoryHyps S Judg (Ξ ++ Γ)) (p : HOPremise S Judg M Ξ),
      EnvPremiseEval (compileFiniteHO T) (FHOProgramDerives (compileFiniteHO T) T.rank k)
          (packAssign body) (packHyps H') p ↔
        PremiseEval (TheoryDerives T k) body H' p := by
    intro Ξ H' p
    induction p with
    | eq s t₁ t₂ =>
        simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
        exact compileFiniteHO_adequate T k H' (.eq s (instAt body t₁) (instAt body t₂))
    | step s t₁ t₂ =>
        simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
        exact compileFiniteHO_adequate T k H' (.step s (instAt body t₁) (instAt body t₂))
    | judg j s t =>
        simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
        exact compileFiniteHO_adequate T k H' (.judg j s (instAt body t))
    | absent j s t =>
        simp only [EnvPremiseEval, PremiseEval, instEnvUnder_packAssign, bind_enterSub_packTerm]
        exact compileFiniteHO_adequate T k H' (.absent j s (instAt body t))
    | freshWith b' jh' sh' hyp' pBody' ih =>
        simp only [EnvPremiseEval, PremiseEval, hRules.1, hRules.2, true_and,
          instEnvUnder_packAssign, bind_enterSub_packTerm, liftEnvHyps_packHyps]
        exact ih (⟨jh', sh', instAt body hyp'⟩ :: weakenHyps [b'] H')
  exact hGen (Ξ := []) H (.freshWith b jh sh hyp pBody)

namespace ScopeBoundaries

inductive ScopeOp : Type where
  | c
  deriving DecidableEq

instance : Fintype ScopeOp where
  elems := {.c}
  complete x := by cases x; simp

abbrev scopeSig : Signature where
  Srt := Unit
  Op _ := ScopeOp
  arity | .c => []

abbrev scopeC {Γ : Ctx scopeSig} : Term scopeSig Γ () := .op .c .nil

inductive ScopeJudg : Type where
  | jH | jOut
  deriving DecidableEq

instance : Fintype ScopeJudg where
  elems := {.jH, .jOut}
  complete x := by cases x <;> simp

/-- `jOut(X) ← fresh x in { with jH(x) in { jH(x) } }`. -/
def scopeOutRule : HOInferenceRule scopeSig ScopeJudg where
  head := .jOut
  metas := [([], ())]
  sort := ()
  lhs := freshSlotHead scopeSig [] ()
  premises := [.freshWith () .jH () (.var .zero) (.judg .jH () (.var .zero))]
  lhsMiller := (freshSlotHead_isMiller_linear scopeSig [] ()).1
  lhsLinear := (freshSlotHead_isMiller_linear scopeSig [] ()).2
  lhsAllMetas := fun i => by fin_cases i; decide

def scopeLeakTheory : FiniteHOTheory scopeSig ScopeJudg where
  rank _ := 0
  equations := []
  rewrites := []
  inferences := [scopeOutRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_singleton] at hinf; subst hinf
    cases hp with
    | head => simp [PremiseStratified]
    | tail _ h => cases h

/-- **Zero Hypothesis Leakage After Scope Exit (`no_hyp_leakage_after_exit`)**:
`jOut(c)` is derivable (both in `scopeLeakTheory` and in `compileFiniteHO scopeLeakTheory`)
by entering `fresh x in { with jH(x) in { jH(x) } }`, yet upon exit the local assumption
`jH` is completely dropped — `jH(c)` and `jH(x)` are BOTH unprovable at empty hypotheses! -/
theorem no_hyp_leakage_after_exit :
    TheoryDerives scopeLeakTheory 0 (Γ := []) [] (.judg .jOut () scopeC) ∧
    FHOProgramDerives (compileFiniteHO scopeLeakTheory) scopeLeakTheory.rank 0 []
      (packGoal (Γ := []) (.judg .jOut () scopeC)) ∧
    ¬ TheoryDerives scopeLeakTheory 0 (Γ := []) [] (.judg .jH () scopeC) ∧
    ¬ FHOProgramDerives (compileFiniteHO scopeLeakTheory) scopeLeakTheory.rank 0 []
      (packGoal (Γ := []) (.judg .jH () scopeC)) ∧
    ¬ TheoryDerives scopeLeakTheory 0 (Γ := [()]) [] (.judg .jH () (.var .zero)) := by
  have hOut : TheoryDerives scopeLeakTheory 0 (Γ := []) [] (.judg .jOut () scopeC) := by
    let body : ContextualAssignment scopeSig [([], ())] [] := fun i =>
      Fin.cases (motive := fun j => Term scopeSig (([([], ())].get j).1 ++ []) (([([], ())].get j).2))
        scopeC (fun j => Fin.elim0 j) i
    have hRule : TheoryDerivesAtN scopeLeakTheory 0 none 3 (Γ := []) [] (.judg .jOut () scopeC) :=
      TheoryStep.infRule (T := scopeLeakTheory) (k := 0) (prevD := none)
        (D := TheoryDerivesAtN scopeLeakTheory 0 none 2) (H := []) (inf := scopeOutRule)
        List.mem_cons_self (Nat.le_refl 0) body (fun p hp => by
          cases hp with
          | head =>
              change TheoryDerivesAtN scopeLeakTheory 0 none 2 [⟨.jH, (), .var .zero⟩] (.judg .jH () (.var .zero))
              exact TheoryStep.hypStart TheoryStep.hypHit
          | tail _ h => cases h)
    exact ⟨3, hRule⟩
  have hNoHypEmpty : ∀ {Γ : Ctx scopeSig} (n : ℕ) (j : ScopeJudg) (t : Term scopeSig Γ ()),
      ¬ TheoryDerivesAtN scopeLeakTheory 0 none n [] (.hypLookup j () t) := by
    intro Γ n j t h
    cases n with
    | zero => exact False.elim h
    | succ m =>
        generalize hH : ([] : TheoryHyps scopeSig ScopeJudg Γ) = H at h
        generalize hG : TheoryGoal.hypLookup (S := scopeSig) j () t = G at h
        cases h with
        | hypHit => cases hH
        | hypSkip _ => cases hH
        | _ => cases hG
  have hNoJH : ∀ {Γ : Ctx scopeSig} (t : Term scopeSig Γ ()),
      ¬ TheoryDerives scopeLeakTheory 0 [] (.judg .jH () t) := by
    intro Γ t ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps scopeSig ScopeJudg Γ) = H at hn
        generalize hG : TheoryGoal.judg (S := scopeSig) ScopeJudg.jH () t = G at hn
        cases hn with
        | hypStart hLk => cases hG; subst hH; exact hNoHypEmpty m .jH t hLk
        | infRule hinf _ _ _ =>
            simp only [scopeLeakTheory, List.mem_singleton] at hinf
            subst hinf
            simp only [scopeOutRule] at hG
            cases hG
        | _ => cases hG
  exact ⟨hOut,
    (compileFiniteHO_adequate scopeLeakTheory 0 (Γ := []) [] _).mpr hOut,
    hNoJH (Γ := []) scopeC,
    fun h => hNoJH (Γ := []) scopeC ((compileFiniteHO_adequate scopeLeakTheory 0 (Γ := []) [] _).mp h),
    hNoJH (Γ := [()]) (.var .zero)⟩

/-! #### Separating Negative Control: Context-Free `absent` Is Unsound Under `with` -/

inductive AbsentJudg : Type where
  | jP | jQ
  deriving DecidableEq

instance : Fintype AbsentJudg where
  elems := {.jP, .jQ}
  complete x := by cases x <;> simp

/-- `jQ(X) ← absent(jP(X))` (`rank jP = 0 < 1 = rank jQ`). -/
def absentQRule : HOInferenceRule scopeSig AbsentJudg where
  head := .jQ
  metas := [([], ())]
  sort := ()
  lhs := freshSlotHead scopeSig [] ()
  premises := [.absent .jP () (freshSlotHead scopeSig [] ())]
  lhsMiller := (freshSlotHead_isMiller_linear scopeSig [] ()).1
  lhsLinear := (freshSlotHead_isMiller_linear scopeSig [] ()).2
  lhsAllMetas := fun i => by fin_cases i; decide

def absentScopeTheory : FiniteHOTheory scopeSig AbsentJudg where
  rank | .jP => 0 | .jQ => 1
  equations := []
  rewrites := []
  inferences := [absentQRule]
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    simp only [List.mem_singleton] at hinf; subst hinf
    cases hp with
    | head => simp [PremiseStratified, absentQRule]
    | tail _ h => cases h

/-- Naive (buggy) stratum-1 rule that evaluates `absent j s t` against the **empty**
context-free hypothesis list `[]` instead of the current scoped hypothesis list `H`. -/
def NaiveContextFreeAbsentStep {S : Signature} {Judg : Type} (T : FiniteHOTheory S Judg)
    (H : TheoryHyps S Judg []) (j : Judg) (s : S.Srt) (t : Term S [] s) : Prop :=
  ∃ inf ∈ T.inferences, inf.head = j ∧
    ∃ (hS : inf.sort = s) (body : ContextualAssignment S inf.metas []),
      hS ▸ instClosed body inf.lhs = t ∧
      ∀ p ∈ inf.premises, match p with
        | .absent ja sa ta => T.rank ja < 1 ∧ ¬ TheoryDerives T 0 (Γ := []) [] (.judg ja sa (instClosed body ta))
        | _ => PremiseEval (TheoryDerives T 1) body (Ξ := []) H p

/-- **Separating Negative Control (`context_free_absent_unsound_under_with`)**:
Inside `with jP(c)` (`H = [⟨jP, (), c⟩]`):
1. At empty hypotheses `[]`, `jP(c)` is unprovable and `jQ(c)` IS genuinely derivable;
2. Inside `with jP(c)` (`H`), true scoped `TheoryDerives` AND compiled `compileFiniteHO`
   both **refute** `jQ(c)` (because `jP(c)` is locally assumed!);
3. Reusing the context-free negative verdict `¬ TheoryDerives T 0 [] (jP c)` inside `with jP(c)`
   **unsoundly derives `jQ(c)`**, proving why scoped `absentH` on `hypLive` predicates is
   mathematically mandatory! -/
theorem context_free_absent_unsound_under_with :
    let H : TheoryHyps scopeSig AbsentJudg [] := [⟨.jP, (), scopeC⟩]
    (¬ TheoryDerives absentScopeTheory 0 (Γ := []) [] (.judg .jP () scopeC)) ∧
    TheoryDerives absentScopeTheory 1 (Γ := []) [] (.judg .jQ () scopeC) ∧
    (¬ TheoryDerives absentScopeTheory 1 (Γ := []) H (.judg .jQ () scopeC)) ∧
    (¬ FHOProgramDerives (compileFiniteHO absentScopeTheory) absentScopeTheory.rank 1
        (packHyps H) (packGoal (Γ := []) (.judg .jQ () scopeC))) ∧
    NaiveContextFreeAbsentStep absentScopeTheory H .jQ () scopeC := by
  intro H
  have hNoHypEmpty : ∀ (k : ℕ)
      (prevD : Option (∀ Δ : Ctx scopeSig, TheoryHyps scopeSig AbsentJudg Δ → TheoryGoal scopeSig AbsentJudg Δ → Prop))
      (n : ℕ) (j : AbsentJudg) (t : Term scopeSig [] ()),
      ¬ TheoryDerivesAtN absentScopeTheory k prevD n [] (.hypLookup j () t) := by
    intro k prevD n j t h
    cases n with
    | zero => exact False.elim h
    | succ m =>
        generalize hH : ([] : TheoryHyps scopeSig AbsentJudg []) = H0 at h
        generalize hG : TheoryGoal.hypLookup (S := scopeSig) j () t = G at h
        cases h with
        | hypHit => cases hH
        | hypSkip _ => cases hH
        | _ => cases hG
  have hNoP0 : ¬ TheoryDerives absentScopeTheory 0 (Γ := []) [] (.judg .jP () scopeC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hH : ([] : TheoryHyps scopeSig AbsentJudg []) = H0 at hn
        generalize hG : TheoryGoal.judg (S := scopeSig) AbsentJudg.jP () (scopeC (Γ := [])) = G at hn
        cases hn with
        | hypStart hLk => cases hG; subst hH; exact hNoHypEmpty 0 none m .jP scopeC hLk
        | infRule hinf _ _ _ =>
            simp only [absentScopeTheory, List.mem_singleton] at hinf; subst hinf
            simp only [absentQRule] at hG; cases hG
        | _ => cases hG
  let bodyC : ContextualAssignment scopeSig [([], ())] [] := fun i =>
    Fin.cases (motive := fun j => Term scopeSig (([([], ())].get j).1 ++ []) (([([], ())].get j).2))
      scopeC (fun j => Fin.elim0 j) i
  have hBodyC : instClosed bodyC (freshSlotHead scopeSig [] ()) = scopeC := rfl
  have hQEmpty : TheoryDerives absentScopeTheory 1 (Γ := []) [] (.judg .jQ () scopeC) := by
    have hRule : TheoryDerivesAtN absentScopeTheory 1
        (some (fun Δ H' g' => TheoryDerives absentScopeTheory 0 (Γ := Δ) H' g')) 2 (Γ := []) []
        (.judg .jQ () scopeC) :=
      TheoryStep.infRule (T := absentScopeTheory) (k := 1)
        (prevD := some (fun Δ H' g' => TheoryDerives absentScopeTheory 0 (Γ := Δ) H' g'))
        (D := TheoryDerivesAtN absentScopeTheory 1
          (some (fun Δ H' g' => TheoryDerives absentScopeTheory 0 (Γ := Δ) H' g')) 1)
        (H := []) (inf := absentQRule) List.mem_cons_self (Nat.le_refl 1) bodyC (fun p hp => by
          cases hp with
          | head => exact TheoryStep.absentRule rfl (by decide) hNoP0
          | tail _ h => cases h)
    exact ⟨2, hRule⟩
  have hPH : TheoryDerives absentScopeTheory 0 (Γ := []) H (.judg .jP () scopeC) :=
    ⟨2, TheoryStep.hypStart TheoryStep.hypHit⟩
  have hNoQH : ¬ TheoryDerives absentScopeTheory 1 (Γ := []) H (.judg .jQ () scopeC) := by
    rintro ⟨n, hn⟩
    cases n with
    | zero => exact False.elim hn
    | succ m =>
        generalize hHE : H = H0 at hn
        generalize hTE : scopeC (Γ := []) = t0 at hn
        generalize hGE : TheoryGoal.judg (S := scopeSig) AbsentJudg.jQ () t0 = G at hn
        cases hn with
        | hypStart hLk =>
            cases hGE; subst hHE; subst hTE
            cases m with
            | zero => exact False.elim hLk
            | succ m' =>
                generalize hHE2 : H = H1 at hLk
                generalize hGE2 : TheoryGoal.hypLookup (S := scopeSig) AbsentJudg.jQ () (scopeC (Γ := [])) = G1 at hLk
                cases hLk with
                | hypHit => cases hGE2; simp [H] at hHE2
                | hypSkip hTail =>
                    cases hGE2
                    simp only [H, List.cons.injEq] at hHE2
                    obtain ⟨_, rfl⟩ := hHE2
                    exact hNoHypEmpty 1 _ m' .jQ scopeC hTail
                | _ => cases hGE2
        | infRule hinf _ body hPrems =>
            simp only [absentScopeTheory, List.mem_singleton] at hinf; subst hinf
            cases hGE; subst hHE
            have hPrem := hPrems (.absent .jP () (freshSlotHead scopeSig [] ())) List.mem_cons_self
            simp only [PremiseEval] at hPrem
            change TheoryDerivesAtN absentScopeTheory 1 _ m H
              (.absent .jP () (instClosed body absentQRule.lhs)) at hPrem
            rw [← hTE] at hPrem
            cases m with
            | zero => exact False.elim hPrem
            | succ m' =>
                generalize hHE3 : H = H2 at hPrem
                generalize hGE2 : TheoryGoal.absent (S := scopeSig) AbsentJudg.jP () (scopeC (Γ := [])) = G1 at hPrem
                cases hPrem with
                | absentRule hPEq _ hNot =>
                    cases hGE2; subst hHE3
                    cases hPEq
                    exact hNot hPH
                | _ => cases hGE2
        | _ => cases hGE
  have hNaive : NaiveContextFreeAbsentStep absentScopeTheory H .jQ () scopeC := by
    refine ⟨absentQRule, List.mem_cons_self, rfl, rfl, bodyC, hBodyC, fun p hp => ?_⟩
    cases hp with
    | head => exact ⟨by decide, hNoP0⟩
    | tail _ h => cases h
  exact ⟨hNoP0, hQEmpty, hNoQH,
    fun h => hNoQH ((compileFiniteHO_adequate absentScopeTheory 1 (Γ := []) H _).mp h), hNaive⟩

end ScopeBoundaries

end HypotheticalScopesAndAbsent

end EquationsAndScopes

/-! ## Section 4: Indexed / Dependent Sorts (`S(i)`) & The Conversion-Coupled Matching Boundary -/

namespace IndexedSorts

open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.OSLF.Syntax.OrthogonalHOConfluence (PairJoinable pairJoinable_iff_eqvGen_of_confluent)

/-- First-order algebraic signature for sort indices `i` (e.g. Peano `zero`, `succ`, `plus`). -/
structure IdxSig where
  Op : Type
  arity : Op → ℕ

/-- Index terms with `n` schematic index variables. -/
inductive IdxTerm (I : IdxSig) (n : ℕ) : Type where
  | ivar (v : Fin n) : IdxTerm I n
  | iop (o : I.Op) (args : Fin (I.arity o) → IdxTerm I n) : IdxTerm I n

/-- Closed (ground) index term. -/
abbrev ClosedIdx (I : IdxSig) : Type := IdxTerm I 0

/-- Parallel substitution on index terms. -/
def idxSub {I : IdxSig} {n m : ℕ} (σ : Fin n → IdxTerm I m) : IdxTerm I n → IdxTerm I m
  | .ivar v => σ v
  | .iop o args => .iop o (fun k => idxSub σ (args k))

/-- An equational law `lhs == rhs` over index terms. -/
structure IdxEquation (I : IdxSig) where
  vars : ℕ
  lhs : IdxTerm I vars
  rhs : IdxTerm I vars

/-- One-step equational conversion on closed index terms under a list of equations `E`. -/
inductive IdxConvStep (I : IdxSig) (E : List (IdxEquation I)) :
    ClosedIdx I → ClosedIdx I → Prop where
  | fwd {e : IdxEquation I} (he : e ∈ E) (σ : Fin e.vars → ClosedIdx I) :
      IdxConvStep I E (idxSub σ e.lhs) (idxSub σ e.rhs)
  | rev {e : IdxEquation I} (he : e ∈ E) (σ : Fin e.vars → ClosedIdx I) :
      IdxConvStep I E (idxSub σ e.rhs) (idxSub σ e.lhs)
  | cong (o : I.Op) (k : Fin (I.arity o)) (args args' : Fin (I.arity o) → ClosedIdx I) :
      (∀ j : Fin (I.arity o), j ≠ k → args j = args' j) →
      IdxConvStep I E (args k) (args' k) →
      IdxConvStep I E (.iop o args) (.iop o args')

/-- Reflexive-transitive closure of `IdxConvStep` (symmetric because `IdxConvStep` includes `rev`). -/
def IdxEqClosure (I : IdxSig) (E : List (IdxEquation I)) : ClosedIdx I → ClosedIdx I → Prop :=
  ReflTransGen (IdxConvStep I E)

theorem idxConvStep_symm {I : IdxSig} {E : List (IdxEquation I)} {a b : ClosedIdx I} :
    IdxConvStep I E a b → IdxConvStep I E b a := by
  intro h
  induction h with
  | fwd he σ => exact .rev he σ
  | rev he σ => exact .fwd he σ
  | cong o k args args' hOther _ ih =>
      exact .cong o k args' args (fun j hj => (hOther j hj).symm) ih

theorem idxEqClosure_refl {I : IdxSig} {E : List (IdxEquation I)} (x : ClosedIdx I) :
    IdxEqClosure I E x x := .refl

theorem idxEqClosure_symm {I : IdxSig} {E : List (IdxEquation I)} {a b : ClosedIdx I}
    (h : IdxEqClosure I E a b) : IdxEqClosure I E b a := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih => exact ReflTransGen.trans (ReflTransGen.single (idxConvStep_symm hStep)) ih

theorem idxEqClosure_trans {I : IdxSig} {E : List (IdxEquation I)} {a b c : ClosedIdx I}
    (h1 : IdxEqClosure I E a b) (h2 : IdxEqClosure I E b c) : IdxEqClosure I E a c :=
  ReflTransGen.trans h1 h2

/-- An indexed-sort inference rule `headFam(headIdx, headTm) ← premises`. -/
structure IndexedRule (I : IdxSig) (Fam TermDom : Type) where
  idxVars : ℕ
  tmVars : ℕ
  headFam : Fam
  headIdx : IdxTerm I idxVars
  headTm : (Fin tmVars → TermDom) → TermDom
  premises : List (Fam × IdxTerm I idxVars × ((Fin tmVars → TermDom) → TermDom))

/-- An indexed-sort theory carrying a sort-family `Fam`, index conversion `idxConv`, and
a finite list of indexed rules. -/
structure IndexedTheory (I : IdxSig) (Fam TermDom : Type) where
  idxConv : ClosedIdx I → ClosedIdx I → Prop
  idxConv_refl : ∀ x, idxConv x x
  idxConv_symm : ∀ {x y}, idxConv x y → idxConv y x
  idxConv_trans : ∀ {x y z}, idxConv x y → idxConv y z → idxConv x z
  rules : List (IndexedRule I Fam TermDom)

/-- Ground indexed atom `J(i, t)`. -/
abbrev IdxAtom (I : IdxSig) (Fam TermDom : Type) : Type := Fam × ClosedIdx I × TermDom

/-- Scoped indexed hypothesis list. -/
abbrev IdxHyps (I : IdxSig) (Fam TermDom : Type) : Type := List (IdxAtom I Fam TermDom)

/-- **True Semantic Derivability for Indexed Sorts (`IdxDerives`)**:
Both hypothesis lookup and rule conclusions respect sort-index conversion `T.idxConv`. -/
inductive IdxDerives {I : IdxSig} {Fam TermDom : Type} (T : IndexedTheory I Fam TermDom)
    (H : IdxHyps I Fam TermDom) : IdxAtom I Fam TermDom → Prop where
  | hyp {f : Fam} {i' i : ClosedIdx I} {t : TermDom} :
      (f, i', t) ∈ H → T.idxConv i' i → IdxDerives T H (f, i, t)
  | rule {r : IndexedRule I Fam TermDom} (hr : r ∈ T.rules)
      (σI : Fin r.idxVars → ClosedIdx I) (σT : Fin r.tmVars → TermDom) {i : ClosedIdx I} :
      T.idxConv (idxSub σI r.headIdx) i →
      (∀ p ∈ r.premises, IdxDerives T H (p.1, idxSub σI p.2.1, p.2.2 σT)) →
      IdxDerives T H (r.headFam, i, r.headTm σT)

/-- **Index-Oblivious Purely Structural Derivability (`StructIdxDerives`)**:
Matches index positions purely syntactically (`=`), ignoring equational index conversion. -/
inductive StructIdxDerives {I : IdxSig} {Fam TermDom : Type} (T : IndexedTheory I Fam TermDom)
    (H : IdxHyps I Fam TermDom) : IdxAtom I Fam TermDom → Prop where
  | hyp {f : Fam} {i : ClosedIdx I} {t : TermDom} :
      (f, i, t) ∈ H → StructIdxDerives T H (f, i, t)
  | rule {r : IndexedRule I Fam TermDom} (hr : r ∈ T.rules)
      (σI : Fin r.idxVars → ClosedIdx I) (σT : Fin r.tmVars → TermDom) :
      (∀ p ∈ r.premises, StructIdxDerives T H (p.1, idxSub σI p.2.1, p.2.2 σT)) →
      StructIdxDerives T H (r.headFam, idxSub σI r.headIdx, r.headTm σT)

/-- Compiled rigid-index rule set (explicit finite list). -/
inductive RigidIdxRule (I : IdxSig) (Fam TermDom : Type) : Type where
  | hypStruct : RigidIdxRule I Fam TermDom
  | ruleStruct (r : IndexedRule I Fam TermDom) : RigidIdxRule I Fam TermDom

/-- Compiled conversion-guarded rule set replacing rigid head/hypothesis index equality
by a fresh index slot `j'` + explicit index-conversion guard `idxConv j' j`. -/
inductive ConvGuardedIdxRule (I : IdxSig) (Fam TermDom : Type) : Type where
  | hypConv : ConvGuardedIdxRule I Fam TermDom
  | ruleConv (r : IndexedRule I Fam TermDom) : ConvGuardedIdxRule I Fam TermDom

def compileRigidIndexed {I : IdxSig} {Fam TermDom : Type}
    (T : IndexedTheory I Fam TermDom) : List (RigidIdxRule I Fam TermDom) :=
  .hypStruct :: T.rules.map RigidIdxRule.ruleStruct

def compileConvGuardedIndexed {I : IdxSig} {Fam TermDom : Type}
    (T : IndexedTheory I Fam TermDom) : List (ConvGuardedIdxRule I Fam TermDom) :=
  .hypConv :: T.rules.map ConvGuardedIdxRule.ruleConv

/-- Operational execution of a compiled rigid-index program `P : List (RigidIdxRule ...)`
citing explicit rules in `P` with purely syntactic index matching (`=`). -/
inductive RigidIdxDerives {I : IdxSig} {Fam TermDom : Type}
    (P : List (RigidIdxRule I Fam TermDom))
    (H : IdxHyps I Fam TermDom) : IdxAtom I Fam TermDom → Prop where
  | hypStruct {f : Fam} {i : ClosedIdx I} {t : TermDom} :
      RigidIdxRule.hypStruct ∈ P →
      (f, i, t) ∈ H →
      RigidIdxDerives P H (f, i, t)
  | ruleStruct {r : IndexedRule I Fam TermDom}
      (hIn : RigidIdxRule.ruleStruct r ∈ P)
      (σI : Fin r.idxVars → ClosedIdx I) (σT : Fin r.tmVars → TermDom) :
      (∀ p ∈ r.premises, RigidIdxDerives P H (p.1, idxSub σI p.2.1, p.2.2 σT)) →
      RigidIdxDerives P H (r.headFam, idxSub σI r.headIdx, r.headTm σT)

/-- Execution of a compiled conversion-guarded indexed program parameterized by any index
conversion relation `Conv`. -/
inductive ConvGuardedDerives {I : IdxSig} {Fam TermDom : Type}
    (P : List (ConvGuardedIdxRule I Fam TermDom)) (Conv : ClosedIdx I → ClosedIdx I → Prop)
    (H : IdxHyps I Fam TermDom) : IdxAtom I Fam TermDom → Prop where
  | hypConv {f : Fam} {i' j' : ClosedIdx I} {t : TermDom} :
      ConvGuardedIdxRule.hypConv ∈ P →
      (f, i', t) ∈ H → Conv i' j' →
      ConvGuardedDerives P Conv H (f, j', t)
  | ruleConv {r : IndexedRule I Fam TermDom}
      (hIn : ConvGuardedIdxRule.ruleConv r ∈ P)
      (σI : Fin r.idxVars → ClosedIdx I) (σT : Fin r.tmVars → TermDom) {j' : ClosedIdx I} :
      Conv (idxSub σI r.headIdx) j' →
      (∀ p ∈ r.premises, ConvGuardedDerives P Conv H (p.1, idxSub σI p.2.1, p.2.2 σT)) →
      ConvGuardedDerives P Conv H (r.headFam, j', r.headTm σT)

/-! ### Positive Theorem 1: Rigid / Free-Index Fragment Compiles Finitely -/

/-- Exact operational equivalence between `RigidIdxDerives (compileRigidIndexed T)` and
`StructIdxDerives T`. -/
theorem rigidIdxDerives_iff_struct {I : IdxSig} {Fam TermDom : Type}
    (T : IndexedTheory I Fam TermDom)
    (H : IdxHyps I Fam TermDom) (g : IdxAtom I Fam TermDom) :
    RigidIdxDerives (compileRigidIndexed T) H g ↔ StructIdxDerives T H g := by
  constructor
  · intro hR
    induction hR with
    | hypStruct _ hMem => exact .hyp hMem
    | @ruleStruct r hIn σI σT _ ih =>
        have hr : r ∈ T.rules := by simpa [compileRigidIndexed] using hIn
        exact .rule hr σI σT ih
  · intro hS
    induction hS with
    | hyp hMem => exact .hypStruct (by simp [compileRigidIndexed]) hMem
    | rule hr σI σT _ ih =>
        exact .ruleStruct (by simp [compileRigidIndexed, hr]) σI σT ih

/-- **Rigid/Free-Index Adequacy (`rigid_indexed_sorts_compile_finitely`)**:
Whenever index conversion is syntactic identity (`T.idxConv = Eq`, e.g., Peano `Vec(n)`
with free constructors `zero`, `succ`), `compileRigidIndexed T` is strictly finite
(`length = 1 + T.rules.length`), its operational execution `RigidIdxDerives` coincides
with `StructIdxDerives`, and both are **sound and complete** with respect to `IdxDerives T`! -/
theorem rigid_indexed_sorts_compile_finitely {I : IdxSig} {Fam TermDom : Type}
    (T : IndexedTheory I Fam TermDom) (hRigid : ∀ i₁ i₂, T.idxConv i₁ i₂ ↔ i₁ = i₂) :
    (compileRigidIndexed T).length = 1 + T.rules.length ∧
    ∀ (H : IdxHyps I Fam TermDom) (g : IdxAtom I Fam TermDom),
      (RigidIdxDerives (compileRigidIndexed T) H g ↔ IdxDerives T H g) ∧
      (StructIdxDerives T H g ↔ IdxDerives T H g) := by
  refine ⟨by simp [compileRigidIndexed, Nat.add_comm], fun H g => ?_⟩
  have hSI : StructIdxDerives T H g ↔ IdxDerives T H g := by
    constructor
    · intro hS
      induction hS with
      | hyp hMem => exact .hyp hMem (T.idxConv_refl _)
      | rule hr σI σT _ ih => exact .rule hr σI σT (T.idxConv_refl _) ih
    · intro hI
      induction hI with
      | hyp hMem hConv =>
          have hEq := (hRigid _ _).mp hConv
          subst hEq
          exact .hyp hMem
      | rule hr σI σT hConv _ ih =>
          have hEq := (hRigid _ _).mp hConv
          subst hEq
          exact .rule hr σI σT ih
  exact ⟨(rigidIdxDerives_iff_struct T H g).trans hSI, hSI⟩

/-! ### Concrete Peano `Vec(n)` Example + Equational-Index Negative Boundary -/

namespace EquationalVecBoundary

inductive NatIdxOp : Type where
  | zero | succ | plus
  deriving DecidableEq

abbrev natIdxSig : IdxSig where
  Op := NatIdxOp
  arity
    | .zero => 0
    | .succ => 1
    | .plus => 2

abbrev idxZero {n : ℕ} : IdxTerm natIdxSig n := .iop .zero Fin.elim0
abbrev idxSucc {n : ℕ} (k : IdxTerm natIdxSig n) : IdxTerm natIdxSig n := .iop .succ (fun _ => k)
abbrev idxPlus {n : ℕ} (a b : IdxTerm natIdxSig n) : IdxTerm natIdxSig n :=
  .iop .plus (fun k => if k.1 = 0 then a else b)

/-- Simple vector terms `vNil` and `vCons a xs` over `ℕ` elements. -/
inductive VecTm : Type where
  | vNil : VecTm
  | vCons (hd : ℕ) (tl : VecTm) : VecTm
  deriving DecidableEq

/-- `vNil : Vec(zero)`. -/
def vNilRule : IndexedRule natIdxSig Unit VecTm where
  idxVars := 0
  tmVars := 0
  headFam := ()
  headIdx := idxZero
  headTm _ := .vNil
  premises := []

/-- `vCons(a, xs) : Vec(succ n) ← xs : Vec(n)`. -/
def vConsRule (a : ℕ) : IndexedRule natIdxSig Unit VecTm where
  idxVars := 1
  tmVars := 1
  headFam := ()
  headIdx := idxSucc (.ivar ⟨0, by decide⟩)
  headTm σ := .vCons a (σ ⟨0, by decide⟩)
  premises := [((), .ivar ⟨0, by decide⟩, fun σ => σ ⟨0, by decide⟩)]

/-- Rigid (free-index) Peano `Vec(n)` theory (`idxConv = Eq`). -/
def rigidVecTheory : IndexedTheory natIdxSig Unit VecTm where
  idxConv := Eq
  idxConv_refl _ := rfl
  idxConv_symm h := h.symm
  idxConv_trans h1 h2 := h1.trans h2
  rules := [vNilRule, vConsRule 1, vConsRule 2]

/-- Concrete positive verification of rigid `Vec(n)`: `vCons 1 (vCons 2 vNil) : Vec (succ (succ zero))`. -/
theorem rigid_vec_derives_len2 :
    StructIdxDerives rigidVecTheory [] ((), idxSucc (idxSucc idxZero), .vCons 1 (.vCons 2 .vNil)) ∧
    IdxDerives rigidVecTheory [] ((), idxSucc (idxSucc idxZero), .vCons 1 (.vCons 2 .vNil)) := by
  have h0 : StructIdxDerives rigidVecTheory [] ((), idxZero, .vNil) := by
    have hZ : idxSub (m := 0) Fin.elim0 vNilRule.headIdx = idxZero (n := 0) := by
      simp only [vNilRule, idxZero, idxSub]
      congr 1; funext k; exact Fin.elim0 k
    rw [← hZ]
    exact StructIdxDerives.rule (r := vNilRule) List.mem_cons_self Fin.elim0 Fin.elim0 (fun _ h => nomatch h)
  have h1 : StructIdxDerives rigidVecTheory [] ((), idxSucc idxZero, .vCons 2 .vNil) := by
    refine StructIdxDerives.rule (r := vConsRule 2)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ => idxZero) (fun _ => .vNil) (fun p hp => ?_)
    cases hp with
    | head => exact h0
    | tail _ h => cases h
  have h2 : StructIdxDerives rigidVecTheory []
      ((), idxSucc (idxSucc idxZero), .vCons 1 (.vCons 2 .vNil)) := by
    refine StructIdxDerives.rule (r := vConsRule 1)
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ => idxSucc idxZero) (fun _ => .vCons 2 .vNil) (fun p hp => ?_)
    cases hp with
    | head => exact h1
    | tail _ h => cases h
  exact ⟨h2, ((rigid_indexed_sorts_compile_finitely rigidVecTheory (fun _ _ => Iff.rfl)).2 _ _).2.mp h2⟩

/-- Equational law `plus zero n == n`. -/
def eqPlusZero : IdxEquation natIdxSig where
  vars := 1
  lhs := idxPlus idxZero (.ivar ⟨0, by decide⟩)
  rhs := .ivar ⟨0, by decide⟩

/-- Equational indexed `Vec` theory with index law `plus zero n == n`. -/
def eqVecTheory : IndexedTheory natIdxSig Unit VecTm where
  idxConv := IdxEqClosure natIdxSig [eqPlusZero]
  idxConv_refl := idxEqClosure_refl
  idxConv_symm := idxEqClosure_symm
  idxConv_trans := idxEqClosure_trans
  rules := [vNilRule, vConsRule 1]

/-- **Negative Separating Control (`structural_index_matching_incomplete`)**:
Under the single equational index law `plus zero n == n`, hypothesis
`h : Vec(plus zero (succ zero), vNil)` is **semantically valid** at goal `Vec(succ zero, vNil)`,
yet purely structural index matching `StructIdxDerives` **FAILS** (returns false)! -/
theorem structural_index_matching_incomplete :
    let H : IdxHyps natIdxSig Unit VecTm := [((), idxPlus idxZero (idxSucc idxZero), .vNil)]
    IdxDerives eqVecTheory H ((), idxSucc idxZero, .vNil) ∧
    ¬ StructIdxDerives eqVecTheory H ((), idxSucc idxZero, .vNil) := by
  intro H
  have hStep : IdxConvStep natIdxSig [eqPlusZero]
      (idxPlus idxZero (idxSucc idxZero)) (idxSucc idxZero) := by
    have hEqL : idxSub (fun _ : Fin 1 => idxSucc (n := 0) idxZero) eqPlusZero.lhs =
        idxPlus idxZero (idxSucc idxZero) := by
      simp only [eqPlusZero, idxPlus, idxZero, idxSucc, idxSub]
      congr 1; funext k
      fin_cases k
      · simp [idxSub]; funext j; exact Fin.elim0 j
      · rfl
    rw [← hEqL]
    exact IdxConvStep.fwd (I := natIdxSig) (E := [eqPlusZero]) (e := eqPlusZero)
      List.mem_cons_self (fun _ => idxSucc idxZero)
  have hSem : IdxDerives eqVecTheory H ((), idxSucc idxZero, .vNil) :=
    IdxDerives.hyp List.mem_cons_self (ReflTransGen.single hStep)
  have hNotStruct : ¬ StructIdxDerives eqVecTheory H ((), idxSucc idxZero, .vNil) := by
    intro hS
    generalize hG : (((), idxSucc idxZero, VecTm.vNil) : IdxAtom natIdxSig Unit VecTm) = g at hS
    cases hS with
    | hyp hMem =>
        rw [← hG] at hMem
        simp only [H, List.mem_singleton, Prod.mk.injEq] at hMem
        cases hMem.2.1
    | rule hr σI σT _ =>
        cases hr with
        | head =>
            simp only [vNilRule, Prod.mk.injEq] at hG
            cases hG.2.1
        | tail _ hr2 =>
            cases hr2 with
            | head =>
                simp only [vConsRule, Prod.mk.injEq] at hG
                cases hG.2.2
            | tail _ hr3 => cases hr3
  exact ⟨hSem, hNotStruct⟩

end EquationalVecBoundary

/-! ### Positive Theorem 2: Conversion-Guarded Index Matching Restores Exact Adequacy -/

/-- **Conversion-Guarded Index Matching Adequacy (`conversion_guarded_index_adequate`)**:
Replacing rigid index equality in every clause head and hypothesis match with a fresh
index slot `j'` + explicit index-conversion guard `T.idxConv _ j'` yields a strictly finite
compiled program (`length = 1 + T.rules.length`) that is **100% sound and complete** for
arbitrary equational / conversion-coupled indexed sorts! -/
theorem conversion_guarded_index_adequate {I : IdxSig} {Fam TermDom : Type}
    (T : IndexedTheory I Fam TermDom) :
    (compileConvGuardedIndexed T).length = 1 + T.rules.length ∧
    ∀ (H : IdxHyps I Fam TermDom) (g : IdxAtom I Fam TermDom),
      ConvGuardedDerives (compileConvGuardedIndexed T) T.idxConv H g ↔ IdxDerives T H g := by
  refine ⟨by simp [compileConvGuardedIndexed, Nat.add_comm], fun H g => ⟨?_, ?_⟩⟩
  · intro hC
    induction hC with
    | hypConv _ hMem hConv => exact .hyp hMem hConv
    | @ruleConv r hIn σI σT _ hConv _ ih =>
        have hr : r ∈ T.rules := by
          simpa [compileConvGuardedIndexed] using hIn
        exact .rule hr σI σT hConv ih
  · intro hI
    induction hI with
    | hyp hMem hConv =>
        exact .hypConv (by simp [compileConvGuardedIndexed]) hMem hConv
    | rule hr σI σT hConv _ ih =>
        exact .ruleConv (by simp [compileConvGuardedIndexed, hr]) σI σT hConv ih

/-- **Orthogonal Forward `PairJoinable` Corollary for Indexed Sorts
(`conversion_guarded_index_pairJoinable_adequate`)**:
When the index conversion `T.idxConv` is generated by a confluent oriented reduction
`StepI`, conversion-guarded index matching compiles directly onto two-sided forward
`PairJoinable StepI` with 100% soundness and completeness! -/
theorem conversion_guarded_index_pairJoinable_adequate {I : IdxSig} {Fam TermDom : Type}
    (T : IndexedTheory I Fam TermDom)
    (StepI : ClosedIdx I → ClosedIdx I → Prop)
    (hConf : Confluent StepI)
    (hGen : ∀ i₁ i₂, T.idxConv i₁ i₂ ↔ EqvGen StepI i₁ i₂)
    (H : IdxHyps I Fam TermDom) (g : IdxAtom I Fam TermDom) :
    ConvGuardedDerives (compileConvGuardedIndexed T) (PairJoinable StepI) H g ↔
      IdxDerives T H g := by
  have hConvEq : ∀ i₁ i₂, PairJoinable StepI i₁ i₂ ↔ T.idxConv i₁ i₂ := fun i₁ i₂ =>
    (pairJoinable_iff_eqvGen_of_confluent hConf).trans (hGen i₁ i₂).symm
  have hSwap : ConvGuardedDerives (compileConvGuardedIndexed T) (PairJoinable StepI) H g ↔
      ConvGuardedDerives (compileConvGuardedIndexed T) T.idxConv H g := by
    constructor
    · intro h
      induction h with
      | hypConv hIn hMem hJ => exact .hypConv hIn hMem ((hConvEq _ _).mp hJ)
      | ruleConv hIn σI σT hJ _ ih => exact .ruleConv hIn σI σT ((hConvEq _ _).mp hJ) ih
    · intro h
      induction h with
      | hypConv hIn hMem hC => exact .hypConv hIn hMem ((hConvEq _ _).mpr hC)
      | ruleConv hIn σI σT hC _ ih => exact .ruleConv hIn σI σT ((hConvEq _ _).mpr hC) ih
  exact hSwap.trans ((conversion_guarded_index_adequate T).2 H g)

/-- Concrete positive verification: equational `Vec(plus zero (succ zero))` IS accepted
at goal `Vec(succ zero)` by `compileConvGuardedIndexed eqVecTheory`! -/
theorem EquationalVecBoundary.equational_vec_accepted_by_conversion_guarded :
    let H : IdxHyps natIdxSig Unit VecTm := [((), idxPlus idxZero (idxSucc idxZero), .vNil)]
    ConvGuardedDerives (compileConvGuardedIndexed eqVecTheory) eqVecTheory.idxConv
      H ((), idxSucc idxZero, .vNil) :=
  ((conversion_guarded_index_adequate eqVecTheory).2 _ _).mpr
    EquationalVecBoundary.structural_index_matching_incomplete.1

/-! ### The Hardest Boundary: Indexed-Sort Matching Inherits Full Index-Conversion Complexity -/

/-- A 0-rule indexed theory over an arbitrary equivalence relation `R` on closed indices. -/
def singleHypTheory {I : IdxSig} (R : ClosedIdx I → ClosedIdx I → Prop)
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z) :
    IndexedTheory I Unit Unit where
  idxConv := R
  idxConv_refl := hRefl
  idxConv_symm := hSymm
  idxConv_trans := hTrans
  rules := []

/-- **Exact Conversion-Complexity Reduction (`indexed_matching_inherits_conversion_complexity`)**:
For ANY index signature `I` and ANY equivalence relation `R` on closed indices `ClosedIdx I`,
single-hypothesis indexed-sort derivability reduces **1-to-1** to `R`:
`IdxDerives (singleHypTheory R) [((), i₁, ())] ((), i₂, ()) ↔ R i₁ i₂`.
Hence indexed-sort matching over full dependent/βι-convertible indices inherits the full
semi-decidability / undecidability of the underlying index conversion relation `R`! -/
theorem indexed_matching_inherits_conversion_complexity {I : IdxSig}
    (R : ClosedIdx I → ClosedIdx I → Prop)
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z)
    (i₁ i₂ : ClosedIdx I) :
    IdxDerives (singleHypTheory R hRefl hSymm hTrans) [((), i₁, ())] ((), i₂, ()) ↔ R i₁ i₂ := by
  constructor
  · intro hD
    generalize hG : (((), i₂, ()) : IdxAtom I Unit Unit) = g at hD
    cases hD with
    | hyp hMem hConv =>
        cases hG
        simp only [List.mem_singleton, Prod.mk.injEq, true_and, and_true] at hMem
        subst hMem
        exact hConv
    | rule hr => cases hr
  · intro hR
    exact .hyp List.mem_cons_self hR

/-- Constructive decidability transport: any decision procedure for indexed-sort matching
yields a decision procedure for the index conversion relation `R` itself. -/
def decidable_indexed_match_implies_decidable_idxConv {I : IdxSig}
    (R : ClosedIdx I → ClosedIdx I → Prop)
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z)
    (hDec : ∀ H g, Decidable (IdxDerives (singleHypTheory R hRefl hSymm hTrans) H g))
    (i₁ i₂ : ClosedIdx I) : Decidable (R i₁ i₂) :=
  decidable_of_iff
    (IdxDerives (singleHypTheory R hRefl hSymm hTrans) [((), i₁, ())] ((), i₂, ()))
    (indexed_matching_inherits_conversion_complexity R hRefl hSymm hTrans i₁ i₂)

/-! ### Part 4B: Direct Higher-Order Indexed-Sort Compilation via `FiniteHOTheory` & `compileFiniteHO` -/

namespace IndexedHOCompilation

open MillerSpines
open ChurchFrameFiniteHO
open EquationsAndScopes

/-- Operators of `taggedSig S idxSrt objSrt`: all original operators of `S` (at sort `some s`,
preserving all binders of `S`) plus a cast-free index-tagging pairing constructor `atIdx`
at sort `none` of arity `[([], some idxSrt), ([], some objSrt)]`. -/
inductive TaggedOp (S : Signature) (idxSrt objSrt : S.Srt) : Option S.Srt → Type where
  | base {s : S.Srt} (o : S.Op s) : TaggedOp S idxSrt objSrt (some s)
  | atIdx : TaggedOp S idxSrt objSrt none

abbrev taggedArity {S : Signature} {idxSrt objSrt : S.Srt} :
    {s : Option S.Srt} → TaggedOp S idxSrt objSrt s →
      List (List (Option S.Srt) × Option S.Srt)
  | some _, .base o => (S.arity o).map fun p => (p.1.map some, some p.2)
  | none, .atIdx => [([], some idxSrt), ([], some objSrt)]

/-- Lift any many-sorted binding signature `S` (with arbitrary binders) by adjoining a
tagged sort `none` carrying `atIdx : idxSrt → objSrt → tagged`. -/
abbrev taggedSig (S : Signature) (idxSrt objSrt : S.Srt) : Signature where
  Srt := Option S.Srt
  Op := TaggedOp S idxSrt objSrt
  arity := taggedArity

instance instFintypeTaggedOp {S : Signature} [∀ s, Fintype (S.Op s)]
    (idxSrt objSrt : S.Srt) : ∀ s : Option S.Srt, Fintype (TaggedOp S idxSrt objSrt s)
  | some r => Fintype.ofEquiv (S.Op r)
      { toFun := TaggedOp.base
        invFun := fun | .base o => o
        left_inv := fun _ => rfl
        right_inv := fun | .base _ => rfl }
  | none =>
      { elems := {.atIdx}
        complete := fun x => by cases x; simp }

/-- Construct an indexed object term `atIdx(i, t)` at ANY binder depth `Γ`. -/
abbrev mkAtIdx {S : Signature} {idxSrt objSrt : S.Srt} {Γ : Ctx (taggedSig S idxSrt objSrt)}
    (i : Term (taggedSig S idxSrt objSrt) Γ (some idxSrt))
    (t : Term (taggedSig S idxSrt objSrt) Γ (some objSrt)) :
    Term (taggedSig S idxSrt objSrt) Γ none :=
  Term.op (S := taggedSig S idxSrt objSrt) .atIdx (.cons i (.cons t .nil))

/-- Construct an indexed pattern `atIdx(iPat, tPat)` over metavariables `M`. -/
abbrev mkAtIdxPat {S : Signature} {idxSrt objSrt : S.Srt} {M : List (MetaArity (taggedSig S idxSrt objSrt))}
    {Ξ : Ctx (taggedSig S idxSrt objSrt)}
    (iPat : Term (withMetas (taggedSig S idxSrt objSrt) M) Ξ (some idxSrt))
    (tPat : Term (withMetas (taggedSig S idxSrt objSrt) M) Ξ (some objSrt)) :
    Term (withMetas (taggedSig S idxSrt objSrt) M) Ξ none :=
  Term.op (S := withMetas (taggedSig S idxSrt objSrt) M) (.inl .atIdx) (.cons iPat (.cons tPat .nil))

section MetaShift

variable {S : Signature}

mutual
/-- Shift every metavariable index `i ↦ i.succ` to prepend a fresh slot `m0` at index `0`. -/
def shiftMetaTerm {M : List (MetaArity S)} (m0 : MetaArity S) :
    {Ξ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Ξ s → Term (withMetas S (m0 :: M)) Ξ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) args => .op (.inl o) (shiftMetaArgs m0 args)
  | _, _, .op (.inr (.mk i)) args =>
      Term.op (S := withMetas S (m0 :: M))
        (.inr (MetaOp.mk (M := m0 :: M) i.succ))
        (shiftMetaArgs m0 args)
termination_by _ _ t => termNodes t
decreasing_by all_goals simp [termNodes]

def shiftMetaArgs {M : List (MetaArity S)} (m0 : MetaArity S) :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} →
    Args (withMetas S M) as Ξ → Args (withMetas S (m0 :: M)) as Ξ
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons (shiftMetaTerm m0 hd) (shiftMetaArgs m0 tl)
termination_by _ _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

private theorem argsToSub_shiftMetaArgs {M : List (MetaArity S)} (m0 : MetaArity S) {Ξ : Ctx S} :
    ∀ {deps : Ctx S} (args : Args (withMetas S M) (deps.map fun b => ([], b)) Ξ)
      (r : S.Srt) (v : Var deps r),
      argsToSub (shiftMetaArgs m0 args) r v = shiftMetaTerm m0 (argsToSub args r v)
  | [], .nil, _, v => nomatch v
  | _ :: _, .cons _ _, _, .zero => by simp only [shiftMetaArgs, argsToSub]
  | _ :: _, .cons _ tl, r, .succ w => by
      simp only [shiftMetaArgs, argsToSub]
      exact argsToSub_shiftMetaArgs m0 tl r w

mutual
theorem shiftMetaTerm_isMiller [DecidableEq S.Srt] {M : List (MetaArity S)} (m0 : MetaArity S) :
    ∀ {Ξ : Ctx S} {s : S.Srt} (t : Term (withMetas S M) Ξ s),
      IsMillerPattern t → IsMillerPattern (shiftMetaTerm m0 t)
  | _, _, .var _, _ => by simp only [shiftMetaTerm, IsMillerPattern]
  | _, _, .op (.inl _) args, h => by
      simp only [shiftMetaTerm, IsMillerPattern]
      exact shiftMetaArgs_isMiller m0 args h
  | _, _, .op (.inr (.mk i)) args, h => by
      simp only [IsMillerPattern] at h
      obtain ⟨p, hp⟩ := h
      simp only [shiftMetaTerm, IsMillerPattern]
      refine ⟨p, fun r v => ?_⟩
      rw [argsToSub_shiftMetaArgs, hp r v]
      simp only [shiftMetaTerm]
termination_by _ _ t _ => termNodes t
decreasing_by simp [termNodes]

theorem shiftMetaArgs_isMiller [DecidableEq S.Srt] {M : List (MetaArity S)} (m0 : MetaArity S) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S} (args : Args (withMetas S M) as Ξ),
      IsMillerPatternArgs args → IsMillerPatternArgs (shiftMetaArgs m0 args)
  | _, _, .nil, _ => by simp only [shiftMetaArgs, IsMillerPatternArgs]
  | _, _, .cons hd tl, h => by
      simp only [IsMillerPatternArgs] at h
      rcases h with ⟨hHd, hTl⟩
      simp only [shiftMetaArgs, IsMillerPatternArgs]
      exact ⟨shiftMetaTerm_isMiller m0 hd hHd, shiftMetaArgs_isMiller m0 tl hTl⟩
termination_by _ _ args _ => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

mutual
theorem metaCount_shiftMetaTerm_zero {M : List (MetaArity S)} (m0 : MetaArity S) :
    ∀ {Ξ : Ctx S} {s : S.Srt} (t : Term (withMetas S M) Ξ s),
      metaCount (M := m0 :: M) ⟨0, Nat.zero_lt_succ M.length⟩ (shiftMetaTerm m0 t) = 0
  | _, _, .var _ => by simp [shiftMetaTerm, metaCount]
  | _, _, .op (.inl _) args => by
      simp only [shiftMetaTerm, metaCount]
      exact metaCountArgs_shiftMetaArgs_zero m0 args
  | _, _, .op (.inr (.mk i)) args => by
      simp only [shiftMetaTerm, metaCount]
      have hNe : i.succ ≠ (⟨0, Nat.zero_lt_succ M.length⟩ : Fin (m0 :: M).length) :=
        Fin.succ_ne_zero i
      simp only [hNe, ↓reduceIte, Nat.zero_add]
      exact metaCountArgs_shiftMetaArgs_zero m0 args
termination_by _ _ t => termNodes t
decreasing_by all_goals simp [termNodes]

theorem metaCountArgs_shiftMetaArgs_zero {M : List (MetaArity S)} (m0 : MetaArity S) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S} (args : Args (withMetas S M) as Ξ),
      metaCountArgs (M := m0 :: M) ⟨0, Nat.zero_lt_succ M.length⟩ (shiftMetaArgs m0 args) = 0
  | _, _, .nil => by simp [shiftMetaArgs, metaCountArgs]
  | _, _, .cons hd tl => by
      simp only [shiftMetaArgs, metaCountArgs,
        metaCount_shiftMetaTerm_zero m0 hd, metaCountArgs_shiftMetaArgs_zero m0 tl]
termination_by _ _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

mutual
theorem metaCount_shiftMetaTerm_succ {M : List (MetaArity S)} (m0 : MetaArity S) (i : Fin M.length) :
    ∀ {Ξ : Ctx S} {s : S.Srt} (t : Term (withMetas S M) Ξ s),
      metaCount (M := m0 :: M) i.succ (shiftMetaTerm m0 t) = metaCount i t
  | _, _, .var _ => by simp [shiftMetaTerm, metaCount]
  | _, _, .op (.inl _) args => by
      simp only [shiftMetaTerm, metaCount]
      exact metaCountArgs_shiftMetaArgs_succ m0 i args
  | _, _, .op (.inr (.mk j)) args => by
      simp only [shiftMetaTerm, metaCount]
      rw [metaCountArgs_shiftMetaArgs_succ m0 i args]
      have hIff : (j.succ = i.succ) ↔ (j = i) := Fin.succ_inj
      simp [hIff]
termination_by _ _ t => termNodes t
decreasing_by all_goals simp [termNodes]

theorem metaCountArgs_shiftMetaArgs_succ {M : List (MetaArity S)} (m0 : MetaArity S) (i : Fin M.length) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ : Ctx S} (args : Args (withMetas S M) as Ξ),
      metaCountArgs (M := m0 :: M) i.succ (shiftMetaArgs m0 args) = metaCountArgs i args
  | _, _, .nil => by simp [shiftMetaArgs, metaCountArgs]
  | _, _, .cons hd tl => by
      simp only [shiftMetaArgs, metaCountArgs,
        metaCount_shiftMetaTerm_succ m0 i hd, metaCountArgs_shiftMetaArgs_succ m0 i tl]
termination_by _ _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

mutual
private theorem instantiate_shiftMetaTerm {M : List (MetaArity S)} (m0 : MetaArity S) {Γ : Ctx S}
    (body' : ContextualAssignment S (m0 :: M) Γ) :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (amb : Sub S Γ Δ) (loc : Sub S Ξ Δ)
      (t : Term (withMetas S M) Ξ s),
      ContextualAssignment.instantiate body' amb loc (shiftMetaTerm m0 t) =
        ContextualAssignment.instantiate (fun i => body' i.succ) amb loc t
  | _, _, _, _, _, .var _ => by simp [shiftMetaTerm, ContextualAssignment.instantiate]
  | _, _, _, amb, loc, .op (.inl _) args => by
      simp only [shiftMetaTerm, ContextualAssignment.instantiate,
        instantiateArgs_shiftMetaArgs m0 body' amb loc args]
  | _, _, _, amb, loc, .op (.inr (.mk _)) args => by
      simp only [shiftMetaTerm, ContextualAssignment.instantiate, ContextualAssignment.apply,
        instantiateArgs_shiftMetaArgs m0 body' amb loc args]
termination_by _ _ _ _ _ t => termNodes t
decreasing_by all_goals simp [termNodes]

private theorem instantiateArgs_shiftMetaArgs {M : List (MetaArity S)} (m0 : MetaArity S) {Γ : Ctx S}
    (body' : ContextualAssignment S (m0 :: M) Γ) :
    ∀ {as : List (List S.Srt × S.Srt)} {Ξ Δ : Ctx S} (amb : Sub S Γ Δ) (loc : Sub S Ξ Δ)
      (args : Args (withMetas S M) as Ξ),
      ContextualAssignment.instantiateArgs body' amb loc (shiftMetaArgs m0 args) =
        ContextualAssignment.instantiateArgs (fun i => body' i.succ) amb loc args
  | _, _, _, _, _, .nil => by simp [shiftMetaArgs, ContextualAssignment.instantiateArgs]
  | _, _, _, amb, loc, .cons (bs := bs) hd tl => by
      simp only [shiftMetaArgs, ContextualAssignment.instantiateArgs]
      apply congrArg₂ Args.cons
      · exact instantiate_shiftMetaTerm m0 body' (ContextualAssignment.weakenSub (S := S) bs amb)
          (liftSub (S := S) loc bs) hd
      · exact instantiateArgs_shiftMetaArgs m0 body' amb loc tl
termination_by _ _ _ _ _ args => argsNodes args
decreasing_by all_goals simp [argsNodes]
end

theorem instClosed_shiftMetaTerm {M : List (MetaArity S)} (m0 : MetaArity S) {Γ : Ctx S} {s : S.Srt}
    (body' : ContextualAssignment S (m0 :: M) Γ) (t : Term (withMetas S M) [] s) :
    instClosed body' (shiftMetaTerm m0 t) = instClosed (fun i => body' i.succ) t :=
  instantiate_shiftMetaTerm m0 body' idSub emptySub t

end MetaShift

/-! #### Source Equational Conversion Generated by Premise-Free `HOEquation`s -/

section HOEqSource

variable {S : Signature} {Judg : Type}

mutual
/-- One-step equational rewrite generated purely by a list of premise-free `HOEquation`s
at arbitrary binder depth `Γ` (independent of `compileFiniteHO`). -/
inductive HOEqStep (eqs : List (HOEquation S Judg)) :
    ∀ {Γ : Ctx S} {s : S.Srt}, Term S Γ s → Term S Γ s → Prop where
  | fwd {Γ : Ctx S} {e : HOEquation S Judg} (he : e ∈ eqs)
      (body : ContextualAssignment S e.metas Γ) :
      HOEqStep eqs (instClosed body e.lhs) (instClosed body e.rhs)
  | rev {Γ : Ctx S} {e : HOEquation S Judg} (he : e ∈ eqs)
      (body : ContextualAssignment S e.metas Γ) :
      HOEqStep eqs (instClosed body e.rhs) (instClosed body e.lhs)
  | cong {Γ : Ctx S} {s : S.Srt} (o : S.Op s) (idx : Fin (S.arity o).length)
      {args args' : Args S (S.arity o) Γ} :
      HOEqArgsStep eqs (S.arity o) idx args args' →
      HOEqStep eqs (.op o args) (.op o args')

inductive HOEqArgsStep (eqs : List (HOEquation S Judg)) :
    ∀ {Γ : Ctx S} (as : List (List S.Srt × S.Srt)), Fin as.length →
      Args S as Γ → Args S as Γ → Prop where
  | zero {Γ bs : Ctx S} {r : S.Srt} {as : List (List S.Srt × S.Srt)}
      {hd hd' : Term S (bs ++ Γ) r} (tl : Args S as Γ) :
      HOEqStep eqs hd hd' →
      HOEqArgsStep eqs ((bs, r) :: as) ⟨0, Nat.zero_lt_succ _⟩ (.cons hd tl) (.cons hd' tl)
  | succ {Γ bs : Ctx S} {r : S.Srt} {as : List (List S.Srt × S.Srt)}
      (hd : Term S (bs ++ Γ) r) {idx : Fin as.length} {tl tl' : Args S as Γ} :
      HOEqArgsStep eqs as idx tl tl' →
      HOEqArgsStep eqs ((bs, r) :: as) idx.succ (.cons hd tl) (.cons hd tl')
end

/-- Multi-step source equational conversion generated by `eqs` at arbitrary binder depth `Γ`. -/
def HOEqConv (eqs : List (HOEquation S Judg)) (Γ : Ctx S) (s : S.Srt) :
    Term S Γ s → Term S Γ s → Prop :=
  ReflTransGen (HOEqStep eqs (Γ := Γ) (s := s))

mutual
private theorem hoEqStep_nil_false_aux :
    ∀ {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : Term S Γ s}, ¬ HOEqStep (Judg := Judg) [] t₁ t₂
  | _, _, _, _, .fwd he _ => nomatch he
  | _, _, _, _, .rev he _ => nomatch he
  | _, _, _, _, .cong _ _ hA => hoEqArgsStep_nil_false_aux hA

private theorem hoEqArgsStep_nil_false_aux :
    ∀ {Γ : Ctx S} {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {a b : Args S as Γ},
      ¬ HOEqArgsStep (Judg := Judg) [] as idx a b
  | _, _, _, _, _, .zero _ h => hoEqStep_nil_false_aux h
  | _, _, _, _, _, .succ _ h => hoEqArgsStep_nil_false_aux h
end

theorem hoEqConv_nil_iff {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : Term S Γ s} :
    HOEqConv (Judg := Judg) [] Γ s t₁ t₂ ↔ t₁ = t₂ := by
  constructor
  · intro h
    cases h with
    | refl => rfl
    | tail _ hStep => exact False.elim (hoEqStep_nil_false_aux hStep)
  · rintro rfl; exact .refl

private theorem argsStepAt_to_hoEqArgsStep {Γ : Ctx S} {eqs : List (HOEquation S Judg)}
    {R : ∀ (bs : Ctx S) (r : S.Srt), Term S (bs ++ Γ) r → Term S (bs ++ Γ) r → Prop}
    (hImp : ∀ bs r u u', R bs r u u' → HOEqStep eqs u u') :
    ∀ {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {a b : Args S as Γ},
      ArgsStepAt R as idx a b → HOEqArgsStep eqs as idx a b
  | _, _, _, _, .zero tl h => .zero tl (hImp _ _ _ _ h)
  | _, _, _, _, .succ hd h => .succ hd (argsStepAt_to_hoEqArgsStep hImp h)

mutual
private theorem hoEqStep_to_theoryDerives (T : FiniteHOTheory S Judg)
    (hEqNoPrems : ∀ e ∈ T.equations, e.premises = []) :
    ∀ {Δ : Ctx S} (H' : TheoryHyps S Judg Δ) {r : S.Srt} {a b : Term S Δ r},
      HOEqStep T.equations a b → TheoryDerives T 0 H' (.eqStep r a b)
  | _, H', _, _, _, .fwd he body =>
      (theoryDerivesAt_iff_step (T := T) (k := 0) (prevD := none)).mpr
        (.eqFwd he body (fun p hp => by rw [hEqNoPrems _ he] at hp; cases hp))
  | _, H', _, _, _, .rev he body =>
      (theoryDerivesAt_iff_step (T := T) (k := 0) (prevD := none)).mpr
        (.eqRev he body (fun p hp => by rw [hEqNoPrems _ he] at hp; cases hp))
  | _, H', _, _, _, .cong o idx hA =>
      (theoryDerivesAt_iff_step (T := T) (k := 0) (prevD := none)).mpr
        (.congEq o idx (hoEqArgsStep_to_argsStepAt T hEqNoPrems H' hA))

private theorem hoEqArgsStep_to_argsStepAt (T : FiniteHOTheory S Judg)
    (hEqNoPrems : ∀ e ∈ T.equations, e.premises = []) :
    ∀ {Δ : Ctx S} (H' : TheoryHyps S Judg Δ)
      {as : List (List S.Srt × S.Srt)} {idx : Fin as.length} {a b : Args S as Δ},
      HOEqArgsStep T.equations as idx a b →
      ArgsStepAt (fun bs r u u' => TheoryDerives T 0 (weakenHyps bs H') (.eqStep r u u')) as idx a b
  | _, H', _, _, _, _, .zero tl h =>
      .zero tl (hoEqStep_to_theoryDerives T hEqNoPrems (weakenHyps _ H') h)
  | _, H', _, _, _, _, .succ hd h =>
      .succ hd (hoEqArgsStep_to_argsStepAt T hEqNoPrems H' h)
end

/-- Exact equivalence between `TheoryDerives T 0 H (.eq s t₁ t₂)` and pure source
`HOEqConv T.equations Γ s t₁ t₂` whenever all equations in `T` are premise-free. -/
theorem theoryDerives_eq_iff_hoEqConv (T : FiniteHOTheory S Judg)
    (hEqNoPrems : ∀ e ∈ T.equations, e.premises = [])
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) {s : S.Srt} (t₁ t₂ : Term S Γ s) :
    TheoryDerives T 0 H (.eq s t₁ t₂) ↔ HOEqConv T.equations Γ s t₁ t₂ := by
  have hSound : ∀ n,
      (∀ {Δ : Ctx S} (H' : TheoryHyps S Judg Δ) {r : S.Srt} (a b : Term S Δ r),
        TheoryDerivesAtN T 0 none n H' (.eqStep r a b) → HOEqStep T.equations a b) ∧
      (∀ {Δ : Ctx S} (H' : TheoryHyps S Judg Δ) {r : S.Srt} (a b : Term S Δ r),
        TheoryDerivesAtN T 0 none n H' (.eq r a b) → HOEqConv T.equations Δ r a b) := by
    intro n
    induction n with
    | zero => exact ⟨fun {_} _ {_} _ _ h => False.elim h, fun {_} _ {_} _ _ h => False.elim h⟩
    | succ m ih =>
        refine ⟨?_, ?_⟩
        · intro Δ H' r a b h
          generalize hG : TheoryGoal.eqStep (S := S) (Judg := Judg) r a b = G at h
          cases h with
          | congEq o idx hArgs =>
              cases hG
              exact .cong o idx (argsStepAt_to_hoEqArgsStep (fun bs r' u u' h' => ih.1 _ u u' h') hArgs)
          | eqFwd he body _ =>
              cases hG
              exact .fwd he body
          | eqRev he body _ =>
              cases hG
              exact .rev he body
          | _ => cases hG
        · intro Δ H' r a b h
          generalize hG : TheoryGoal.eq (S := S) (Judg := Judg) r a b = G at h
          cases h with
          | eqRefl _ => cases hG; exact .refl
          | eqTrans h1 h2 =>
              cases hG
              exact ReflTransGen.head (ih.1 H' _ _ h1) (ih.2 H' _ _ h2)
          | _ => cases hG
  constructor
  · rintro ⟨n, hn⟩
    exact (hSound n).2 H t₁ t₂ hn
  · intro hConv
    have hChain : ∀ {a b : Term S Γ s}, HOEqConv T.equations Γ s a b →
        TheoryDerives T 0 H (.eq s a b) := by
      intro a b hC
      induction hC with
      | refl => exact ⟨1, TheoryStep.eqRefl _⟩
      | @tail x y hPref hLast ih =>
          have hTrans : ∀ {u v w : Term S Γ s},
              TheoryDerives T 0 H (.eq s u v) → TheoryDerives T 0 H (.eq s v w) →
              TheoryDerives T 0 H (.eq s u w) := by
            intro u v w ⟨n, hn⟩ hvw
            induction n generalizing u with
            | zero => exact False.elim hn
            | succ m ihm =>
                generalize hG : TheoryGoal.eq (S := S) (Judg := Judg) s u v = G at hn
                cases hn with
                | eqRefl _ => cases hG; exact hvw
                | eqTrans h1 h2 =>
                    cases hG
                    exact (theoryDerivesAt_iff_step (T := T) (k := 0) (prevD := none)).mpr
                      (.eqTrans ⟨m, h1⟩ (ihm h2))
                | _ => cases hG
          exact hTrans ih
            ((theoryDerivesAt_iff_step (T := T) (k := 0) (prevD := none)).mpr
              (.eqTrans (hoEqStep_to_theoryDerives T hEqNoPrems H hLast) ⟨1, TheoryStep.eqRefl y⟩))
    exact hChain hConv

private theorem theoryDerives_hypLookup_iff_mem (T : FiniteHOTheory S Judg)
    {Γ : Ctx S} (H : TheoryHyps S Judg Γ) (j : Judg) {s : S.Srt} (t : Term S Γ s) :
    TheoryDerives T 0 H (.hypLookup j s t) ↔ ⟨j, s, t⟩ ∈ H := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing H with
    | zero => exact False.elim hn
    | succ m ih =>
        generalize hG : TheoryGoal.hypLookup (S := S) (Judg := Judg) j s t = G at hn
        cases hn with
        | hypHit => cases hG; exact List.mem_cons_self
        | hypSkip hTl => cases hG; exact List.mem_cons_of_mem _ (ih _ hTl)
        | _ => cases hG
  · intro hMem
    induction H with
    | nil => cases hMem
    | cons hd tl ih =>
        rcases List.mem_cons.mp hMem with rfl | hIn
        · exact ⟨1, TheoryStep.hypHit⟩
        · obtain ⟨n, hn⟩ := ih hIn
          exact ⟨n + 1, TheoryStep.hypSkip hn⟩

end HOEqSource

/-! #### General Higher-Order Indexed-Sort Theory & Real `compileFiniteHO` Compilers -/

section IndexedHOCore

variable {S : Signature} [DecidableEq S.Srt] {idxSrt objSrt : S.Srt} {Judg : Type}

/-- An indexed higher-order inference rule over `taggedSig S idxSrt objSrt`:
the object head `headObj` is an arbitrary left-linear Miller pattern (supporting arbitrary
nested binders and projections!) whose metavariables cover `metas`, while the index
expression `headIdx` may be an arbitrary (possibly computed or non-linear) index term! -/
structure IndexedHORule (S : Signature) [DecidableEq S.Srt] (idxSrt objSrt : S.Srt) (Judg : Type) where
  head : Judg
  metas : List (MetaArity (taggedSig S idxSrt objSrt))
  headIdx : Term (withMetas (taggedSig S idxSrt objSrt) metas) [] (some idxSrt)
  headObj : Term (withMetas (taggedSig S idxSrt objSrt) metas) [] (some objSrt)
  headObjMiller : IsMillerPattern headObj
  headObjLinear : IsLinearTerm headObj
  headObjAllMetas : ∀ i : Fin metas.length, 0 < metaCount i headObj
  premises : List (Judg ×
    Term (withMetas (taggedSig S idxSrt objSrt) metas) [] (some idxSrt) ×
    Term (withMetas (taggedSig S idxSrt objSrt) metas) [] (some objSrt))

/-- A higher-order indexed-sort theory carrying premise-free balanced index equations
`idxEquations` and indexed inference rules `idxRules`. -/
structure IndexedHOTheory (S : Signature) [DecidableEq S.Srt] (idxSrt objSrt : S.Srt) (Judg : Type) where
  idxEquations : List (HOEquation (taggedSig S idxSrt objSrt) Judg)
  idxEqNoPrems : ∀ e ∈ idxEquations, e.premises = []
  idxRules : List (IndexedHORule S idxSrt objSrt Judg)

/-- True source semantics of `IndexedHOTheory` at ANY binder depth `Γ`:
rule heads match up to the equational index conversion `HOEqConv IT.idxEquations`. -/
inductive IndexedHODerives (IT : IndexedHOTheory S idxSrt objSrt Judg)
    {Γ : Ctx (taggedSig S idxSrt objSrt)}
    (H : TheoryHyps (taggedSig S idxSrt objSrt) Judg Γ) :
    Judg → Term (taggedSig S idxSrt objSrt) Γ (some idxSrt) →
      Term (taggedSig S idxSrt objSrt) Γ (some objSrt) → Prop where
  | hyp {j : Judg} {i : Term (taggedSig S idxSrt objSrt) Γ (some idxSrt)}
      {t : Term (taggedSig S idxSrt objSrt) Γ (some objSrt)} :
      ⟨j, none, mkAtIdx i t⟩ ∈ H →
      IndexedHODerives IT H j i t
  | rule {r : IndexedHORule S idxSrt objSrt Judg} (hr : r ∈ IT.idxRules)
      (body : ContextualAssignment (taggedSig S idxSrt objSrt) r.metas Γ)
      {i : Term (taggedSig S idxSrt objSrt) Γ (some idxSrt)} :
      HOEqConv IT.idxEquations Γ (some idxSrt) (instClosed body r.headIdx) i →
      (∀ p ∈ r.premises,
        IndexedHODerives IT H p.1 (instClosed body p.2.1) (instClosed body p.2.2)) →
      IndexedHODerives IT H r.head i (instClosed body r.headObj)

/-- Compile an `IndexedHORule` into a genuine left-linear Miller `HOInferenceRule` by
replacing its index head position with a fresh 0-ary Miller slot `$J` plus an explicit
delayed `HOPremise.eq` index-conversion premise `shiftMeta r.headIdx == $J`! -/
def convGuardRule (r : IndexedHORule S idxSrt objSrt Judg) :
    HOInferenceRule (taggedSig S idxSrt objSrt) Judg where
  head := r.head
  metas := ([], some idxSrt) :: r.metas
  sort := none
  lhs := mkAtIdxPat
    (freshSlotHead (taggedSig S idxSrt objSrt) r.metas (some idxSrt))
    (shiftMetaTerm ([], some idxSrt) r.headObj)
  premises :=
    .eq (some idxSrt)
      (shiftMetaTerm ([], some idxSrt) r.headIdx)
      (freshSlotHead (taggedSig S idxSrt objSrt) r.metas (some idxSrt)) ::
    r.premises.map fun p =>
      .judg p.1 none (mkAtIdxPat
        (shiftMetaTerm ([], some idxSrt) p.2.1)
        (shiftMetaTerm ([], some idxSrt) p.2.2))
  lhsMiller := by
    change IsMillerPatternArgs _
    exact ⟨(freshSlotHead_isMiller_linear (taggedSig S idxSrt objSrt) r.metas (some idxSrt)).1,
      shiftMetaTerm_isMiller ([], some idxSrt) r.headObj r.headObjMiller, trivial⟩
  lhsLinear := fun i => by
    cases i using Fin.cases with
    | zero =>
        change metaCount (M := ([], some idxSrt) :: r.metas) ⟨0, Nat.zero_lt_succ r.metas.length⟩
          (mkAtIdxPat (freshSlotHead (taggedSig S idxSrt objSrt) r.metas (some idxSrt))
            (shiftMetaTerm ([], some idxSrt) r.headObj)) ≤ 1
        simp only [metaCount, metaCountArgs, Nat.add_zero, metaCount_shiftMetaTerm_zero, freshSlotHead]
        simp
    | succ k =>
        simp only [metaCount, metaCountArgs, Nat.add_zero, metaCount_shiftMetaTerm_succ, freshSlotHead]
        have hNe : (⟨0, Nat.zero_lt_succ r.metas.length⟩ : Fin (([], some idxSrt) :: r.metas).length) ≠ k.succ :=
          (Fin.succ_ne_zero k).symm
        simp only [hNe, ↓reduceIte, Nat.zero_add]
        exact r.headObjLinear k
  lhsAllMetas := fun i => by
    cases i using Fin.cases with
    | zero =>
        change 0 < metaCount (M := ([], some idxSrt) :: r.metas) ⟨0, Nat.zero_lt_succ r.metas.length⟩
          (mkAtIdxPat (freshSlotHead (taggedSig S idxSrt objSrt) r.metas (some idxSrt))
            (shiftMetaTerm ([], some idxSrt) r.headObj))
        simp only [metaCount, metaCountArgs, Nat.add_zero, metaCount_shiftMetaTerm_zero, freshSlotHead]
        simp
    | succ k =>
        simp only [metaCount, metaCountArgs, Nat.add_zero, metaCount_shiftMetaTerm_succ, freshSlotHead]
        have hNe : (⟨0, Nat.zero_lt_succ r.metas.length⟩ : Fin (([], some idxSrt) :: r.metas).length) ≠ k.succ :=
          (Fin.succ_ne_zero k).symm
        simp only [hNe, ↓reduceIte, Nat.zero_add]
        exact r.headObjAllMetas k

/-- **Conversion-Guarded Translation into `FiniteHOTheory`**: keeps all balanced index
equations `IT.idxEquations` so `compileFiniteHO`'s real `exchange` rules discharge the
delayed `HOPremise.eq` index-conversion premises! -/
def toConvGuardedIndexedHOTheory (IT : IndexedHOTheory S idxSrt objSrt Judg) :
    FiniteHOTheory (taggedSig S idxSrt objSrt) Judg where
  rank _ := 0
  equations := IT.idxEquations
  rewrites := []
  inferences := IT.idxRules.map convGuardRule
  eqStratified := fun e he p hp => by rw [IT.idxEqNoPrems e he] at hp; cases hp
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hinf
    cases hp with
    | head => trivial
    | tail _ hIn =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hIn
        exact Nat.le_refl 0

/-- **Rigid (Index-Oblivious) Translation into `FiniteHOTheory`**: drops index equations
(`equations := []`), so the delayed `.eq` guard reduces to pure syntactic identity `=`. -/
def toRigidIndexedHOTheory (IT : IndexedHOTheory S idxSrt objSrt Judg) :
    FiniteHOTheory (taggedSig S idxSrt objSrt) Judg where
  rank _ := 0
  equations := []
  rewrites := []
  inferences := IT.idxRules.map convGuardRule
  eqStratified := fun _ h => nomatch h
  rwStratified := fun _ h => nomatch h
  infStratified := fun inf hinf p hp => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hinf
    cases hp with
    | head => trivial
    | tail _ hIn =>
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hIn
        exact Nat.le_refl 0

/-- **Real `compileFiniteHO` Compilation of Equational Indexed Higher-Order Sorts**. -/
noncomputable def compileConvGuardedIndexedHO
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    (IT : IndexedHOTheory S idxSrt objSrt Judg) :
    FiniteHOProgram (taggedSig S idxSrt objSrt) Judg :=
  compileFiniteHO (toConvGuardedIndexedHOTheory IT)

/-- **Real `compileFiniteHO` Compilation of Rigid (Index-Oblivious) Higher-Order Sorts**. -/
noncomputable def compileRigidIndexedHO
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    (IT : IndexedHOTheory S idxSrt objSrt Judg) :
    FiniteHOProgram (taggedSig S idxSrt objSrt) Judg :=
  compileFiniteHO (toRigidIndexedHOTheory IT)

private theorem instClosed_freshSlot {TS : Signature} {M : List (MetaArity TS)} {Γ : Ctx TS}
    {s : TS.Srt} (body' : ContextualAssignment TS (([], s) :: M) Γ) :
    instClosed body' (freshSlotHead TS M s) = body' ⟨0, Nat.zero_lt_succ M.length⟩ := by
  simp only [instClosed, freshSlotHead, ContextualAssignment.instantiate,
    ContextualAssignment.apply, ContextualAssignment.instantiateArgs]
  have hSub : ContextualAssignment.joinSub (argsToSub (S := TS) (bs := []) (Γ := Γ) .nil)
      (fun s' (v' : Var Γ s') => Term.var v') = fun s' (v' : Var Γ s') => Term.var v' := by
    funext r v; rfl
  rw [hSub]
  exact (bind_var_eq_rename (fun _ v => v) (body' ⟨0, Nat.zero_lt_succ M.length⟩)).trans (rename_id _)

private theorem theoryDerives_convGuarded_iff_indexedHODerives
    (IT : IndexedHOTheory S idxSrt objSrt Judg)
    {Γ : Ctx (taggedSig S idxSrt objSrt)}
    (H : TheoryHyps (taggedSig S idxSrt objSrt) Judg Γ)
    (j : Judg) (i : Term (taggedSig S idxSrt objSrt) Γ (some idxSrt))
    (t : Term (taggedSig S idxSrt objSrt) Γ (some objSrt)) :
    TheoryDerives (toConvGuardedIndexedHOTheory IT) 0 H (.judg j none (mkAtIdx i t)) ↔
      IndexedHODerives IT H j i t := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing j i t with
    | zero => exact False.elim hn
    | succ m ih =>
        generalize hTm : mkAtIdx i t = u at hn
        generalize hG : TheoryGoal.judg (S := taggedSig S idxSrt objSrt) j none u = G at hn
        cases hn with
        | hypStart hLk =>
            cases hG; subst hTm
            exact .hyp ((theoryDerives_hypLookup_iff_mem (toConvGuardedIndexedHOTheory IT) H j _).mp ⟨m, hLk⟩)
        | infRule hinf _ body' hPrems =>
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hinf
            cases hG
            have hLhsEq : instClosed body' (convGuardRule r).lhs =
                mkAtIdx (body' ⟨0, Nat.zero_lt_succ r.metas.length⟩)
                  (instClosed (fun k => body' k.succ) r.headObj) := by
              simp only [convGuardRule, mkAtIdxPat, mkAtIdx, instClosed,
                ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs, liftSub]
              congr 1
              apply congrArg₂ Args.cons
              · exact instClosed_freshSlot body'
              · apply congrArg₂ Args.cons
                · exact instClosed_shiftMetaTerm ([], some idxSrt) body' r.headObj
                · rfl
            rw [hLhsEq] at hTm
            have hArgsEq := eq_of_heq (Term.op.inj hTm).2
            have hI : i = body' ⟨0, Nat.zero_lt_succ r.metas.length⟩ := (Args.cons.inj hArgsEq).1
            have hObj : t = instClosed (fun k => body' k.succ) r.headObj :=
              (Args.cons.inj (Args.cons.inj hArgsEq).2).1
            subst hObj
            let body'' : ContextualAssignment (taggedSig S idxSrt objSrt) (([], some idxSrt) :: r.metas) Γ :=
              body'
            have hEqPrem := hPrems _ List.mem_cons_self
            simp only [PremiseEval] at hEqPrem
            change TheoryDerivesAtN (toConvGuardedIndexedHOTheory IT) 0 none m H
              (.eq (some idxSrt)
                (instAt (Ξ := []) body'' (shiftMetaTerm ([], some idxSrt) r.headIdx))
                (instAt (Ξ := []) body'' (freshSlotHead (taggedSig S idxSrt objSrt) r.metas (some idxSrt)))) at hEqPrem
            have hI' : body'' ⟨0, Nat.zero_lt_succ r.metas.length⟩ = i := hI.symm
            rw [instAt_nil, instAt_nil, instClosed_shiftMetaTerm, instClosed_freshSlot, hI'] at hEqPrem
            have hConv : HOEqConv IT.idxEquations Γ (some idxSrt)
                (instClosed (fun k => body'' k.succ) r.headIdx) i :=
              (theoryDerives_eq_iff_hoEqConv (toConvGuardedIndexedHOTheory IT) IT.idxEqNoPrems H _ _).mp
                ⟨m, hEqPrem⟩
            refine .rule hr (fun k => body'' k.succ) hConv fun p hp => ?_
            have hMemP : HOPremise.judg p.1 none (mkAtIdxPat
                (shiftMetaTerm ([], some idxSrt) p.2.1)
                (shiftMetaTerm ([], some idxSrt) p.2.2)) ∈ (convGuardRule r).premises :=
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
            have hPD := hPrems _ hMemP
            simp only [PremiseEval] at hPD
            have hInstP : instClosed body'' (mkAtIdxPat
                (shiftMetaTerm ([], some idxSrt) p.2.1)
                (shiftMetaTerm ([], some idxSrt) p.2.2)) =
                mkAtIdx (instClosed (fun k => body'' k.succ) p.2.1)
                  (instClosed (fun k => body'' k.succ) p.2.2) := by
              simp only [mkAtIdx, instClosed,
                ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs, liftSub]
              congr 1
              apply congrArg₂ Args.cons
              · exact instClosed_shiftMetaTerm ([], some idxSrt) body'' p.2.1
              · apply congrArg₂ Args.cons
                · exact instClosed_shiftMetaTerm ([], some idxSrt) body'' p.2.2
                · rfl
            change TheoryDerivesAtN (toConvGuardedIndexedHOTheory IT) 0 none m H
              (.judg p.1 none (instAt (Ξ := []) body'' _)) at hPD
            rw [instAt_nil, hInstP] at hPD
            exact ih p.1 _ _ hPD
        | _ => cases hG
  · intro hD
    induction hD with
    | hyp hMem =>
        exact (theoryDerivesAt_iff_step (T := toConvGuardedIndexedHOTheory IT) (k := 0) (prevD := none)).mpr
          (.hypStart ((theoryDerives_hypLookup_iff_mem (toConvGuardedIndexedHOTheory IT) H _ _).mpr hMem))
    | @rule r hr body i hConv _ ih =>
        let body' : ContextualAssignment (taggedSig S idxSrt objSrt) (([], some idxSrt) :: r.metas) Γ :=
          fun k => Fin.cases
            (motive := fun idx => Term (taggedSig S idxSrt objSrt)
              (((([], some idxSrt) :: r.metas).get idx).1 ++ Γ)
              ((([], some idxSrt) :: r.metas).get idx).2)
            i (fun k' => body k') k
        have hLhsEq : instClosed body' (convGuardRule r).lhs = mkAtIdx i (instClosed body r.headObj) := by
          simp only [convGuardRule, mkAtIdxPat, mkAtIdx, instClosed,
            ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs, liftSub]
          congr 1
          apply congrArg₂ Args.cons
          · exact instClosed_freshSlot body'
          · apply congrArg₂ Args.cons
            · exact instClosed_shiftMetaTerm ([], some idxSrt) body' r.headObj
            · rfl
        rw [← hLhsEq]
        refine (theoryDerivesAt_iff_step (T := toConvGuardedIndexedHOTheory IT) (k := 0) (prevD := none)).mpr
          (TheoryStep.infRule (inf := convGuardRule r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
            (Nat.le_refl 0) body' fun p hp => ?_)
        cases hp with
        | head =>
            simp only [PremiseEval]
            change TheoryDerives (toConvGuardedIndexedHOTheory IT) 0 H
              (.eq (some idxSrt)
                (instAt (Ξ := []) body' (shiftMetaTerm ([], some idxSrt) r.headIdx))
                (instAt (Ξ := []) body' (freshSlotHead (taggedSig S idxSrt objSrt) r.metas (some idxSrt))))
            rw [instAt_nil, instAt_nil, instClosed_shiftMetaTerm, instClosed_freshSlot]
            exact (theoryDerives_eq_iff_hoEqConv (toConvGuardedIndexedHOTheory IT) IT.idxEqNoPrems H _ _).mpr hConv
        | tail _ hIn =>
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hIn
            simp only [PremiseEval]
            change TheoryDerives (toConvGuardedIndexedHOTheory IT) 0 H
              (.judg q.1 none (instAt (Ξ := []) body' (mkAtIdxPat
                (shiftMetaTerm ([], some idxSrt) q.2.1)
                (shiftMetaTerm ([], some idxSrt) q.2.2))))
            have hInstQ : instClosed body' (mkAtIdxPat
                (shiftMetaTerm ([], some idxSrt) q.2.1)
                (shiftMetaTerm ([], some idxSrt) q.2.2)) =
                mkAtIdx (instClosed body q.2.1) (instClosed body q.2.2) := by
              simp only [mkAtIdx, instClosed,
                ContextualAssignment.instantiate, ContextualAssignment.instantiateArgs, liftSub]
              congr 1
              apply congrArg₂ Args.cons
              · exact instClosed_shiftMetaTerm ([], some idxSrt) body' q.2.1
              · apply congrArg₂ Args.cons
                · exact instClosed_shiftMetaTerm ([], some idxSrt) body' q.2.2
                · rfl
            rw [instAt_nil, hInstQ]
            exact ih q hq

/-- **Main Bridge Theorem 1 (`compileConvGuardedIndexedHO_finite_and_adequate`)**:
For ANY higher-order indexed theory `IT` over ANY finite many-sorted binding signature `S`
(WITH arbitrary binders!), compiling via the **ACTUAL `compileFiniteHO`** produces a
strictly finite closed-context program that is **100% sound and complete** at EVERY
binder depth `d = Γ.length` — discharging equational index conversion through
`compileFiniteHO`'s genuine `exchangeStay`/`exchangeStep`/`eqFwd`/`eqRev`/`congEq` rules! -/
theorem compileConvGuardedIndexedHO_finite_and_adequate
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    (IT : IndexedHOTheory S idxSrt objSrt Judg) :
    (compileConvGuardedIndexedHO IT).rules.length =
      8 + Fintype.card Judg + 4 * argPositions (taggedSig S idxSrt objSrt) +
      2 * IT.idxEquations.length + IT.idxRules.length ∧
    ∀ {Γ : Ctx (taggedSig S idxSrt objSrt)}
      (H : TheoryHyps (taggedSig S idxSrt objSrt) Judg Γ)
      (j : Judg) (i : Term (taggedSig S idxSrt objSrt) Γ (some idxSrt))
      (t : Term (taggedSig S idxSrt objSrt) Γ (some objSrt)),
      FHOProgramDerives (compileConvGuardedIndexedHO IT) (fun _ => 0) 0
          (packHyps H) (packGoal (.judg j none (mkAtIdx i t))) ↔
        IndexedHODerives IT H j i t := by
  refine ⟨?_, fun H j i t =>
    (compileFiniteHO_adequate (toConvGuardedIndexedHOTheory IT) 0 H (.judg j none (mkAtIdx i t))).trans
      (theoryDerives_convGuarded_iff_indexedHODerives IT H j i t)⟩
  have hFin := (compileFiniteHO_finite (toConvGuardedIndexedHOTheory IT)).1
  simpa [compileConvGuardedIndexedHO, toConvGuardedIndexedHOTheory] using hFin

/-- **Main Bridge Theorem 2 (`compileRigidIndexedHO_finite_and_adequate_when_free`)**:
When `IT.idxEquations = []` (rigid/free index constructors), the rigid `compileFiniteHO`
compilation `compileRigidIndexedHO IT` is strictly finite AND 100% sound and complete at
EVERY binder depth `d = Γ.length`! -/
theorem compileRigidIndexedHO_finite_and_adequate_when_free
    [Fintype S.Srt] [∀ s, Fintype (S.Op s)] [Fintype Judg]
    (IT : IndexedHOTheory S idxSrt objSrt Judg) (hFree : IT.idxEquations = []) :
    (compileRigidIndexedHO IT).rules.length =
      8 + Fintype.card Judg + 4 * argPositions (taggedSig S idxSrt objSrt) +
      IT.idxRules.length ∧
    ∀ {Γ : Ctx (taggedSig S idxSrt objSrt)}
      (H : TheoryHyps (taggedSig S idxSrt objSrt) Judg Γ)
      (j : Judg) (i : Term (taggedSig S idxSrt objSrt) Γ (some idxSrt))
      (t : Term (taggedSig S idxSrt objSrt) Γ (some objSrt)),
      FHOProgramDerives (compileRigidIndexedHO IT) (fun _ => 0) 0
          (packHyps H) (packGoal (.judg j none (mkAtIdx i t))) ↔
        IndexedHODerives IT H j i t := by
  have hEqTheory : toRigidIndexedHOTheory IT = toConvGuardedIndexedHOTheory IT := by
    cases IT with
    | mk eqs noP rules =>
        simp only at hFree
        subst hFree
        rfl
  have hConv := compileConvGuardedIndexedHO_finite_and_adequate IT
  refine ⟨?_, fun H j i t => ?_⟩
  · have hFin := (compileFiniteHO_finite (toRigidIndexedHOTheory IT)).1
    simpa [compileRigidIndexedHO, toRigidIndexedHOTheory] using hFin
  · unfold compileRigidIndexedHO
    rw [hEqTheory]
    exact hConv.2 H j i t

end IndexedHOCore

/-! #### End-to-End Concrete Peano `Vec(n)` Separation Inside `FHOProgramDerives (compileFiniteHO ...)` -/

namespace VecHOBridge

inductive VecSrt : Type where
  | idx | vec
  deriving DecidableEq

instance : Fintype VecSrt where
  elems := {.idx, .vec}
  complete x := by cases x <;> simp

inductive VecBaseOp : VecSrt → Type where
  | zero : VecBaseOp .idx
  | succ : VecBaseOp .idx
  | plus : VecBaseOp .idx
  | vNil : VecBaseOp .vec
  | vCons : VecBaseOp .vec
  | vApp : VecBaseOp .vec
  | vLam : VecBaseOp .vec
  deriving DecidableEq

instance : ∀ s : VecSrt, Fintype (VecBaseOp s)
  | .idx => { elems := {.zero, .succ, .plus}, complete := fun x => by cases x <;> simp }
  | .vec => { elems := {.vNil, .vCons, .vApp, .vLam}, complete := fun x => by cases x <;> simp }

/-- Higher-order `Vec` signature WITH native binder `vLam : (vec → vec) → vec`,
index constructors `zero, succ, plus`, and vector constructors `vNil, vCons, vApp`. -/
abbrev vecBaseSig : Signature where
  Srt := VecSrt
  Op := VecBaseOp
  arity
    | .zero => []
    | .succ => [([], .idx)]
    | .plus => [([], .idx), ([], .idx)]
    | .vNil => []
    | .vCons => [([], .idx), ([], .vec)]
    | .vApp => [([], .idx), ([], .idx), ([], .vec), ([], .vec)]
    | .vLam => [([.vec], .vec)]

abbrev vecTSig : Signature := taggedSig vecBaseSig .idx .vec

abbrev vZero {Γ : Ctx vecTSig} : Term vecTSig Γ (some .idx) :=
  .op (.base .zero) .nil
abbrev vSucc {Γ : Ctx vecTSig} (n : Term vecTSig Γ (some .idx)) : Term vecTSig Γ (some .idx) :=
  .op (.base .succ) (.cons n .nil)
abbrev vPlus {Γ : Ctx vecTSig} (a b : Term vecTSig Γ (some .idx)) : Term vecTSig Γ (some .idx) :=
  .op (.base .plus) (.cons a (.cons b .nil))
abbrev vNilTm {Γ : Ctx vecTSig} : Term vecTSig Γ (some .vec) :=
  .op (.base .vNil) .nil
abbrev vConsTm {Γ : Ctx vecTSig} (n : Term vecTSig Γ (some .idx))
    (xs : Term vecTSig Γ (some .vec)) : Term vecTSig Γ (some .vec) :=
  .op (.base .vCons) (.cons n (.cons xs .nil))
abbrev vAppTm {Γ : Ctx vecTSig} (m n : Term vecTSig Γ (some .idx))
    (xs ys : Term vecTSig Γ (some .vec)) : Term vecTSig Γ (some .vec) :=
  .op (.base .vApp) (.cons m (.cons n (.cons xs (.cons ys .nil))))

/-- Balanced `HOEquation`: `plus(zero, n) == n` (left-linear, right-linear, balanced!). -/
def vecPlusZeroEq : HOEquation vecTSig Unit where
  metas := [([], some .idx)]
  sort := some .idx
  lhs := Term.op (S := withMetas vecTSig [([], some .idx)]) (.inl (.base .plus))
    (.cons (Term.op (S := withMetas vecTSig [([], some .idx)]) (.inl (.base .zero)) .nil)
      (.cons (freshSlotHead vecTSig [] (some .idx)) .nil))
  rhs := freshSlotHead vecTSig [] (some .idx)
  premises := []
  lhsMiller := ⟨trivial, (freshSlotHead_isMiller_linear vecTSig [] (some .idx)).1, trivial⟩
  lhsLinear := fun i => by fin_cases i; decide
  lhsAllMetas := fun i => by fin_cases i; decide
  rhsMiller := (freshSlotHead_isMiller_linear vecTSig [] (some .idx)).1
  rhsLinear := (freshSlotHead_isMiller_linear vecTSig [] (some .idx)).2
  rhsAllMetas := fun i => by fin_cases i; decide

/-- `vNil : Vec(zero)`. -/
def vNilHORule : IndexedHORule vecBaseSig .idx .vec Unit where
  head := ()
  metas := []
  headIdx := Term.op (S := withMetas vecTSig []) (.inl (.base .zero)) .nil
  headObj := Term.op (S := withMetas vecTSig []) (.inl (.base .vNil)) .nil
  headObjMiller := trivial
  headObjLinear := fun i => Fin.elim0 i
  headObjAllMetas := fun i => Fin.elim0 i
  premises := []

abbrev vConsMetas : List (MetaArity vecTSig) := [([], some .idx), ([], some .vec)]

/-- `vCons(n, xs) : Vec(succ n) ← xs : Vec(n)`. -/
def vConsHORule : IndexedHORule vecBaseSig .idx .vec Unit where
  head := ()
  metas := vConsMetas
  headIdx := Term.op (S := withMetas vecTSig vConsMetas) (.inl (.base .succ))
    (.cons (Term.op (S := withMetas vecTSig vConsMetas) (.inr (MetaOp.mk (M := vConsMetas) ⟨0, by decide⟩)) .nil) .nil)
  headObj := Term.op (S := withMetas vecTSig vConsMetas) (.inl (.base .vCons))
    (.cons (Term.op (S := withMetas vecTSig vConsMetas) (.inr (MetaOp.mk (M := vConsMetas) ⟨0, by decide⟩)) .nil)
      (.cons (Term.op (S := withMetas vecTSig vConsMetas) (.inr (MetaOp.mk (M := vConsMetas) ⟨1, by decide⟩)) .nil) .nil))
  headObjMiller := by
    change IsMillerPatternArgs _
    exact ⟨⟨RenInj.empty [], fun _ v => nomatch v⟩, ⟨RenInj.empty [], fun _ v => nomatch v⟩, trivial⟩
  headObjLinear := fun i => by fin_cases i <;> decide
  headObjAllMetas := fun i => by fin_cases i <;> decide
  premises := [((),
    Term.op (S := withMetas vecTSig vConsMetas) (.inr (MetaOp.mk (M := vConsMetas) ⟨0, by decide⟩)) .nil,
    Term.op (S := withMetas vecTSig vConsMetas) (.inr (MetaOp.mk (M := vConsMetas) ⟨1, by decide⟩)) .nil)]

abbrev vAppMetas : List (MetaArity vecTSig) :=
  [([], some .idx), ([], some .idx), ([], some .vec), ([], some .vec)]

/-- `vApp(m, n, xs, ys) : Vec(plus m n) ← xs : Vec(m), ys : Vec(n)`. -/
def vAppHORule : IndexedHORule vecBaseSig .idx .vec Unit where
  head := ()
  metas := vAppMetas
  headIdx := Term.op (S := withMetas vecTSig vAppMetas) (.inl (.base .plus))
    (.cons (Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨0, by decide⟩)) .nil)
      (.cons (Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨1, by decide⟩)) .nil) .nil))
  headObj := Term.op (S := withMetas vecTSig vAppMetas) (.inl (.base .vApp))
    (.cons (Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨0, by decide⟩)) .nil)
      (.cons (Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨1, by decide⟩)) .nil)
        (.cons (Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨2, by decide⟩)) .nil)
          (.cons (Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨3, by decide⟩)) .nil) .nil))))
  headObjMiller := by
    change IsMillerPatternArgs _
    exact ⟨⟨RenInj.empty [], fun _ v => nomatch v⟩, ⟨RenInj.empty [], fun _ v => nomatch v⟩,
      ⟨RenInj.empty [], fun _ v => nomatch v⟩, ⟨RenInj.empty [], fun _ v => nomatch v⟩, trivial⟩
  headObjLinear := fun i => by fin_cases i <;> decide
  headObjAllMetas := fun i => by fin_cases i <;> decide
  premises :=
    [((), Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨0, by decide⟩)) .nil,
          Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨2, by decide⟩)) .nil),
     ((), Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨1, by decide⟩)) .nil,
          Term.op (S := withMetas vecTSig vAppMetas) (.inr (MetaOp.mk (M := vAppMetas) ⟨3, by decide⟩)) .nil)]

/-- Equational higher-order `Vec(n)` theory with balanced `HOEquation` `plus(zero, n) == n`. -/
def vecHOTheory : IndexedHOTheory vecBaseSig .idx .vec Unit where
  idxEquations := [vecPlusZeroEq]
  idxEqNoPrems := fun e he => by simp only [List.mem_singleton] at he; subst he; rfl
  idxRules := [vNilHORule, vConsHORule, vAppHORule]

/-- **End-to-End `compileFiniteHO` Indexed-Sort Separation Theorem
(`equational_vec_ho_separation_on_compileFiniteHO`)**:
Executed directly inside **ACTUAL `FHOProgramDerives (compileFiniteHO ...)`** on `vecHOTheory`
(over a higher-order binding signature WITH native binder `vLam` and balanced `HOEquation`
`plus(zero, n) == n`):
1. Exact finite rule count: `compileConvGuardedIndexedHO` adds exactly `2` rules (`eqFwd`, `eqRev`)
   to `compileRigidIndexedHO` (zero depth parameter!);
2. **Rigid positive**: `compileRigidIndexedHO vecHOTheory` derives rigid
   `Vec(succ (succ zero), vCons (succ zero) (vCons zero vNil))`;
3. **Rigid negative**: `compileRigidIndexedHO vecHOTheory` **FAILS** on equational
   `Vec(succ zero, vApp zero (succ zero) vNil (vCons zero vNil))` (because `plus zero (succ zero) ≠ succ zero`!);
4. **Conversion-guarded positive**: `compileConvGuardedIndexedHO vecHOTheory` **SUCCEEDS**
   on `Vec(succ zero, vApp zero (succ zero) vNil (vCons zero vNil))` by firing `compileFiniteHO`'s
   real `exchangeStep` + `eqFwd vecPlusZeroEq` + `exchangeStay` rules! -/
theorem equational_vec_ho_separation_on_compileFiniteHO :
    let vLen2 : Term vecTSig [] (some .vec) := vConsTm (vSucc vZero) (vConsTm vZero vNilTm)
    let vApp01 : Term vecTSig [] (some .vec) := vAppTm vZero (vSucc vZero) vNilTm (vConsTm vZero vNilTm)
    (compileConvGuardedIndexedHO vecHOTheory).rules.length =
      (compileRigidIndexedHO vecHOTheory).rules.length + 2 ∧
    FHOProgramDerives (compileRigidIndexedHO vecHOTheory) (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none (mkAtIdx (vSucc (vSucc vZero)) vLen2))) ∧
    (¬ FHOProgramDerives (compileRigidIndexedHO vecHOTheory) (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none (mkAtIdx (vSucc vZero) vApp01)))) ∧
    FHOProgramDerives (compileConvGuardedIndexedHO vecHOTheory) (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none (mkAtIdx (vSucc vZero) vApp01))) := by
  intro vLen2 vApp01
  let rigidIT : IndexedHOTheory vecBaseSig .idx .vec Unit :=
    ⟨[], (fun _ h => nomatch h), vecHOTheory.idxRules⟩
  have hLenDiff : (compileConvGuardedIndexedHO vecHOTheory).rules.length =
      (compileRigidIndexedHO vecHOTheory).rules.length + 2 := by
    have h1 := (compileConvGuardedIndexedHO_finite_and_adequate vecHOTheory).1
    have h2 := (compileRigidIndexedHO_finite_and_adequate_when_free rigidIT rfl).1
    have hSame : compileRigidIndexedHO vecHOTheory = compileRigidIndexedHO rigidIT := rfl
    rw [hSame, h1, h2]
    simp [vecHOTheory, rigidIT]
  -- Helper derivations in `rigidIT` (no index equations)
  have hNilRigid : IndexedHODerives rigidIT (Γ := []) [] () vZero vNilTm :=
    IndexedHODerives.rule (r := vNilHORule) List.mem_cons_self (fun i => Fin.elim0 i) .refl
      (fun _ h => nomatch h)
  let bCons0 : ContextualAssignment vecTSig vConsMetas [] := fun i =>
    Fin.cases (motive := fun j => Term vecTSig ((vConsMetas.get j).1 ++ []) (vConsMetas.get j).2)
      vZero (fun j => Fin.cases
        (motive := fun k => Term vecTSig ((vConsMetas.get k.succ).1 ++ []) (vConsMetas.get k.succ).2)
        vNilTm (fun k => Fin.elim0 k) j) i
  have hCons1Rigid : IndexedHODerives rigidIT (Γ := []) [] () (vSucc vZero) (vConsTm vZero vNilTm) := by
    refine IndexedHODerives.rule (r := vConsHORule)
      (List.mem_cons_of_mem _ List.mem_cons_self) bCons0 .refl fun p hp => ?_
    cases hp with
    | head => exact hNilRigid
    | tail _ h => cases h
  let bCons1 : ContextualAssignment vecTSig vConsMetas [] := fun i =>
    Fin.cases (motive := fun j => Term vecTSig ((vConsMetas.get j).1 ++ []) (vConsMetas.get j).2)
      (vSucc vZero) (fun j => Fin.cases
        (motive := fun k => Term vecTSig ((vConsMetas.get k.succ).1 ++ []) (vConsMetas.get k.succ).2)
        (vConsTm vZero vNilTm) (fun k => Fin.elim0 k) j) i
  have hCons2Rigid : IndexedHODerives rigidIT (Γ := []) [] () (vSucc (vSucc vZero)) vLen2 := by
    refine IndexedHODerives.rule (r := vConsHORule)
      (List.mem_cons_of_mem _ List.mem_cons_self) bCons1 .refl fun p hp => ?_
    cases hp with
    | head => exact hCons1Rigid
    | tail _ h => cases h
  have hPosRigid : FHOProgramDerives (compileRigidIndexedHO vecHOTheory) (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none (mkAtIdx (vSucc (vSucc vZero)) vLen2))) :=
    ((compileRigidIndexedHO_finite_and_adequate_when_free rigidIT rfl).2 [] () _ _).mpr hCons2Rigid
  -- Negative: `compileRigidIndexedHO vecHOTheory` FAILS on `vApp01` at index `succ zero`!
  have hNegRigid : ¬ FHOProgramDerives (compileRigidIndexedHO vecHOTheory) (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none (mkAtIdx (vSucc vZero) vApp01))) := by
    intro hDer
    have hSrc := ((compileRigidIndexedHO_finite_and_adequate_when_free rigidIT rfl).2 [] () _ _).mp hDer
    generalize hI : vSucc (Γ := []) vZero = i0 at hSrc
    generalize hT : vApp01 = t0 at hSrc
    cases hSrc with
    | hyp hMem => cases hMem
    | @rule r hr body _ hConv _ =>
        have hEqIdx : instClosed body r.headIdx = i0 := hoEqConv_nil_iff.mp hConv
        rcases List.mem_cons.mp hr with rfl | hr1
        · simp only [vNilHORule, vApp01, vAppTm, instClosed, ContextualAssignment.instantiate] at hT
          cases (Term.op.inj hT).1
        · rcases List.mem_cons.mp hr1 with rfl | hr2
          · simp only [vConsHORule, vApp01, vAppTm, instClosed, ContextualAssignment.instantiate] at hT
            cases (Term.op.inj hT).1
          · rcases List.mem_cons.mp hr2 with rfl | hr3
            · rw [← hI] at hEqIdx
              simp only [vAppHORule, vSucc, instClosed, ContextualAssignment.instantiate] at hEqIdx
              cases (Term.op.inj hEqIdx).1
            · cases hr3
  -- Positive: `compileConvGuardedIndexedHO vecHOTheory` SUCCEEDS on `vApp01` at index `succ zero`!
  have hNilEq : IndexedHODerives vecHOTheory (Γ := []) [] () vZero vNilTm :=
    IndexedHODerives.rule (r := vNilHORule) List.mem_cons_self (fun i => Fin.elim0 i) .refl
      (fun _ h => nomatch h)
  have hCons1Eq : IndexedHODerives vecHOTheory (Γ := []) [] () (vSucc vZero) (vConsTm vZero vNilTm) := by
    refine IndexedHODerives.rule (r := vConsHORule)
      (List.mem_cons_of_mem _ List.mem_cons_self) bCons0 .refl fun p hp => ?_
    cases hp with
    | head => exact hNilEq
    | tail _ h => cases h
  let bApp : ContextualAssignment vecTSig vAppMetas [] := fun i =>
    Fin.cases (motive := fun j => Term vecTSig ((vAppMetas.get j).1 ++ []) (vAppMetas.get j).2)
      vZero (fun j => Fin.cases
        (motive := fun k => Term vecTSig ((vAppMetas.get k.succ).1 ++ []) (vAppMetas.get k.succ).2)
        (vSucc vZero) (fun k => Fin.cases
          (motive := fun l => Term vecTSig ((vAppMetas.get l.succ.succ).1 ++ []) (vAppMetas.get l.succ.succ).2)
          vNilTm (fun l => Fin.cases
            (motive := fun m => Term vecTSig ((vAppMetas.get m.succ.succ.succ).1 ++ []) (vAppMetas.get m.succ.succ.succ).2)
            (vConsTm vZero vNilTm) (fun m => Fin.elim0 m) l) k) j) i
  have hPlusStep : HOEqConv vecHOTheory.idxEquations [] (some .idx)
      (vPlus vZero (vSucc vZero)) (vSucc vZero) := by
    let bEq : ContextualAssignment vecTSig [([], some .idx)] [] := fun i =>
      Fin.cases (motive := fun j => Term vecTSig (([([], some .idx)].get j).1 ++ []) (([([], some .idx)].get j).2))
        (vSucc vZero) (fun j => Fin.elim0 j) i
    exact ReflTransGen.single
      (HOEqStep.fwd (eqs := vecHOTheory.idxEquations) (e := vecPlusZeroEq) List.mem_cons_self bEq)
  have hAppEq : IndexedHODerives vecHOTheory (Γ := []) [] () (vSucc vZero) vApp01 := by
    refine IndexedHODerives.rule (r := vAppHORule)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      bApp hPlusStep fun p hp => ?_
    cases hp with
    | head => exact hNilEq
    | tail _ hp2 =>
        cases hp2 with
        | head => exact hCons1Eq
        | tail _ hp3 => cases hp3
  have hPosConv : FHOProgramDerives (compileConvGuardedIndexedHO vecHOTheory) (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none (mkAtIdx (vSucc vZero) vApp01))) :=
    ((compileConvGuardedIndexedHO_finite_and_adequate vecHOTheory).2 [] () _ _).mpr hAppEq
  exact ⟨hLenDiff, hPosRigid, hNegRigid, hPosConv⟩

end VecHOBridge

end IndexedHOCompilation

end IndexedSorts

/-! ## Section 5: Kernel-Verified Positive & Negative Controls Summary -/

namespace Controls

open MillerSpines
open ChurchFrameFiniteHO
open ChurchFrameFiniteHO.FinitenessSeparation
open EquationsAndScopes
open IndexedSorts

/-! ### Positive Control 1 & 2 Signature: Multi-Binder Projection/Swap + Depth-4 Nesting -/

inductive CtrlOp : Type where
  | lam | f | g | pair | redex | done
  deriving DecidableEq

instance : Fintype CtrlOp where
  elems := {.lam, .f, .g, .pair, .redex, .done}
  complete x := by cases x <;> simp

abbrev ctrlSig : Signature where
  Srt := Unit
  Op _ := CtrlOp
  arity
    | .lam => [([()], ())]
    | .f => [([], ())]
    | .g => [([], ())]
    | .pair => [([], ()), ([], ())]
    | .redex => [([], ()), ([], ())]
    | .done => [([], ()), ([], ())]

abbrev cLam {Γ : Ctx ctrlSig} (body : Term ctrlSig (() :: Γ) ()) : Term ctrlSig Γ () :=
  .op .lam (.cons body .nil)

abbrev cF {Γ : Ctx ctrlSig} (t : Term ctrlSig Γ ()) : Term ctrlSig Γ () := .op .f (.cons t .nil)
abbrev cG {Γ : Ctx ctrlSig} (t : Term ctrlSig Γ ()) : Term ctrlSig Γ () := .op .g (.cons t .nil)
abbrev cPair {Γ : Ctx ctrlSig} (a b : Term ctrlSig Γ ()) : Term ctrlSig Γ () :=
  .op .pair (.cons a (.cons b .nil))
abbrev cRedex {Γ : Ctx ctrlSig} (a b : Term ctrlSig Γ ()) : Term ctrlSig Γ () :=
  .op .redex (.cons a (.cons b .nil))
abbrev cDone {Γ : Ctx ctrlSig} (a b : Term ctrlSig Γ ()) : Term ctrlSig Γ () :=
  .op .done (.cons a (.cons b .nil))

/-- Injective Miller projection + permutation spine `RenInj ctrlSig [(), ()] [(), (), ()]`:
sends `0 ↦ z` (`.zero`), `1 ↦ x` (`.succ (.succ .zero)`), **omitting `y` (`.succ .zero`)**! -/
def projSwapRen : RenInj ctrlSig [(), ()] [(), (), ()] where
  toFun
    | (), .zero => .zero
    | (), .succ .zero => .succ (.succ .zero)
  inv?
    | (), .zero => some .zero
    | (), .succ .zero => none
    | (), .succ (.succ .zero) => some (.succ .zero)
  inv?_toFun
    | (), .zero => rfl
    | (), .succ .zero => rfl
  toFun_of_inv?_some := fun {s y x} h => by
    cases s
    cases y with
    | zero => cases h; rfl
    | succ y1 =>
        cases y1 with
        | zero => cases h
        | succ y2 =>
            cases y2 with
            | zero => cases h; rfl
            | succ y3 => exact nomatch y3

/-- Metavariable context for `projSwap`: one 2-ary metavariable `B : ([(), ()], ())`. -/
abbrev projSwapMetas : List (MetaArity ctrlSig) := [([(), ()], ())]

/-- `f (lam x. lam y. lam z. B[z, x])` (omits `y` and passes `z, x` to `B`!). -/
def projSwapLHS : Term (withMetas ctrlSig projSwapMetas) [] () :=
  .op (.inl .f) (.cons
    (.op (.inl .lam) (.cons
      (.op (.inl .lam) (.cons
        (.op (.inl .lam) (.cons
          (.op (.inr (.mk ⟨0, by decide⟩))
            (.cons (.var .zero) (.cons (.var (.succ (.succ .zero))) .nil)))
          .nil))
        .nil))
      .nil))
    .nil)

/-- `g (lam u. lam v. B[u, v])` (where `u = .succ .zero`, `v = .zero`, swapping `z` and `x`!). -/
def projSwapRHS : Term (withMetas ctrlSig projSwapMetas) [] () :=
  .op (.inl .g) (.cons
    (.op (.inl .lam) (.cons
      (.op (.inl .lam) (.cons
        (.op (.inr (.mk ⟨0, by decide⟩))
          (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil)))
        .nil))
      .nil))
    .nil)

/-- Rewrite rule 1: multi-binder projection & swap `f(lam x. lam y. lam z. B[z, x]) ~> g(lam u. lam v. B[u, v])`. -/
def projSwapRule : HORewriteRule ctrlSig Empty where
  metas := projSwapMetas
  sort := ()
  lhs := projSwapLHS
  rhs := projSwapRHS
  premises := []
  lhsMiller := by
    refine ⟨⟨⟨⟨⟨projSwapRen, fun s v => ?_⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
    cases v with
    | zero => rfl
    | succ w =>
        cases w with
        | zero => rfl
        | succ w' => exact nomatch w'
  lhsLinear := fun i => by fin_cases i; decide
  lhsAllMetas := fun i => by fin_cases i; decide

abbrev rwRedexMetas : List (MetaArity ctrlSig) := [([], ()), ([], ())]

def rwRedexLHS : Term (withMetas ctrlSig rwRedexMetas) [] () :=
  Term.op (S := withMetas ctrlSig rwRedexMetas) (.inl .redex)
    (.cons (Term.op (S := withMetas ctrlSig rwRedexMetas) (.inr (.mk ⟨0, by decide⟩)) .nil)
      (.cons (Term.op (S := withMetas ctrlSig rwRedexMetas) (.inr (.mk ⟨1, by decide⟩)) .nil) .nil))

def rwRedexRHS : Term (withMetas ctrlSig rwRedexMetas) [] () :=
  Term.op (S := withMetas ctrlSig rwRedexMetas) (.inl .done)
    (.cons (Term.op (S := withMetas ctrlSig rwRedexMetas) (.inr (.mk ⟨0, by decide⟩)) .nil)
      (.cons (Term.op (S := withMetas ctrlSig rwRedexMetas) (.inr (.mk ⟨1, by decide⟩)) .nil) .nil))

/-- Rewrite rule 2: depth-0 rewrite `redex(X, Y) ~> done(X, Y)`. -/
def rwRedexRule : HORewriteRule ctrlSig Empty where
  metas := rwRedexMetas
  sort := ()
  lhs := rwRedexLHS
  rhs := rwRedexRHS
  premises := []
  lhsMiller := ⟨⟨RenInj.empty [], fun _ v => nomatch v⟩, ⟨RenInj.empty [], fun _ v => nomatch v⟩, trivial⟩
  lhsLinear := fun i => by fin_cases i <;> decide
  lhsAllMetas := fun i => by fin_cases i <;> decide

/-- Combined control theory containing `projSwapRule` and `rwRedexRule`. -/
def ctrlTheory : FiniteHOTheory ctrlSig Empty where
  rank := Empty.elim
  equations := []
  rewrites := [projSwapRule, rwRedexRule]
  inferences := []
  eqStratified := fun _ h => nomatch h
  rwStratified := fun r hr p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> cases hp
  infStratified := fun _ h => nomatch h

/-- **Positive Control 1 (`posControl_projSwap_miller_and_compiled`)**:
For `projSwap : f(lam x. lam y. lam z. B[z, x]) ~> g(lam u. lam v. B[u, v])`:
1. `tGood := f(lam x. lam y. lam z. pair(z, x))` (does NOT mention `y`) matches uniquely
   via `matchMillerPattern_iff`, and steps via the fixed finite program `compileFiniteHO ctrlTheory`
   to `g(lam u. lam v. pair(u, v))`;
2. `tBad := f(lam x. lam y. lam z. pair(y, x))` (MENTIONS omitted `y`) is **rejected** by
   `matchMillerPattern?` and has ZERO matching contextual assignments! -/
theorem posControl_projSwap_miller_and_compiled :
    let tGood : Term ctrlSig [] () :=
      cF (cLam (cLam (cLam (cPair (.var .zero) (.var (.succ (.succ .zero)))))))
    let tOut : Term ctrlSig [] () :=
      cG (cLam (cLam (cPair (.var (.succ .zero)) (.var .zero))))
    let tBad : Term ctrlSig [] () :=
      cF (cLam (cLam (cLam (cPair (.var (.succ .zero)) (.var (.succ (.succ .zero)))))))
    (∃ body : ContextualAssignment ctrlSig projSwapMetas [],
      instClosed body projSwapLHS = tGood ∧
      ∀ body', instClosed body' projSwapLHS = tGood → body' = body) ∧
    FHOProgramDerives (compileFiniteHO ctrlTheory) ctrlTheory.rank 0 []
      (packGoal (Γ := []) (.step () tGood tOut)) ∧
    (¬ ∃ body : ContextualAssignment ctrlSig projSwapMetas [],
      instClosed body projSwapLHS = tBad) := by
  intro tGood tOut tBad
  let bGood : ContextualAssignment ctrlSig projSwapMetas [] := fun i =>
    Fin.cases (motive := fun j => Term ctrlSig ((projSwapMetas.get j).1 ++ []) (projSwapMetas.get j).2)
      (cPair (.var .zero) (.var (.succ .zero))) (fun j => Fin.elim0 j) i
  have hGoodInst : instClosed bGood projSwapLHS = tGood := rfl
  have hGoodRhs : instClosed bGood projSwapRHS = tOut := rfl
  have hUnique : ∀ body' : ContextualAssignment ctrlSig projSwapMetas [],
      instClosed body' projSwapLHS = tGood → body' = bGood := by
    intro body' hEq
    funext i
    have h1 : instAt body' projSwapLHS = tGood := by rw [instAt_nil]; exact hEq
    have h2 : instAt bGood projSwapLHS = tGood := by rw [instAt_nil]; exact hGoodInst
    exact linearMiller_match_unique projSwapLHS projSwapRule.lhsMiller h1 h2 i
      (projSwapRule.lhsAllMetas i)
  have hStepSrc : TheoryDerives ctrlTheory 0 (Γ := []) [] (.step () tGood tOut) := by
    have hRw : TheoryDerivesAtN ctrlTheory 0 none 1 (Γ := []) [] (.rwStep () tGood tOut) := by
      rw [← hGoodInst, ← hGoodRhs]
      exact TheoryStep.rwRule (r := projSwapRule) List.mem_cons_self bGood (fun _ h => nomatch h)
    exact ⟨2, TheoryStep.stepMod (TheoryStep.eqRefl tGood) hRw (TheoryStep.eqRefl tOut)⟩
  have hBadReject : ¬ ∃ body : ContextualAssignment ctrlSig projSwapMetas [],
      instClosed body projSwapLHS = tBad := by
    rintro ⟨body, hEq⟩
    have hAt : ∃ body : ContextualAssignment ctrlSig projSwapMetas [],
        instAt body projSwapLHS = tBad := ⟨body, by rw [instAt_nil]; exact hEq⟩
    have hMatch := (matchMillerPattern_iff projSwapLHS projSwapRule.lhsMiller projSwapRule.lhsLinear
      tBad (fun i h0 => absurd h0 (Nat.ne_of_gt (projSwapRule.lhsAllMetas i)))).mpr hAt
    have hNone : matchMillerPattern? (CtxPartition.std [] []) projSwapLHS tBad emptyPartial = none := by
      decide
    rw [hNone] at hMatch
    cases hMatch
  exact ⟨⟨bGood, hGoodInst, hUnique⟩,
    (compileFiniteHO_adequate ctrlTheory 0 (Γ := []) [] _).mpr hStepSrc,
    hBadReject⟩

/-- **Positive Control 2 (`posControl_depth4_binder_step_finite_program`)**:
The **SINGLE fixed finite program** `compileFiniteHO ctrlTheory` (explicitly `46` rules,
zero depth parameter!) executes a rewrite step underneath **4 nested binders**
(`lam x₁. lam x₂. lam x₃. lam x₄. redex(x₁, x₃) ~> lam x₁. lam x₂. lam x₃. lam x₄. done(x₁, x₃)`),
strictly deeper than EVERY rule in `ctrlTheory`! -/
theorem posControl_depth4_binder_step_finite_program :
    let t4In : Term ctrlSig [] () :=
      cLam (cLam (cLam (cLam (cRedex (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))))
    let t4Out : Term ctrlSig [] () :=
      cLam (cLam (cLam (cLam (cDone (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))))
    (compileFiniteHO ctrlTheory).rules.length = 46 ∧
    FHOProgramDerives (compileFiniteHO ctrlTheory) ctrlTheory.rank 0 []
      (packGoal (Γ := []) (.step () t4In t4Out)) := by
  intro t4In t4Out
  have hLen : (compileFiniteHO ctrlTheory).rules.length = 46 := by
    have hFin := (compileFiniteHO_finite ctrlTheory).1
    have hArgPos : argPositions ctrlSig = 9 := by
      have hMapSum : ∀ {α : Type} (s : Finset α) (f : α → ℕ), (s.toList.map f).sum = ∑ x ∈ s, f x :=
        fun s f => by rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      unfold argPositions
      have hInner : ((Finset.univ : Finset (ctrlSig.Op ())).toList.map
          fun (o : ctrlSig.Op ()) => (ctrlSig.arity (s := ()) o).length).sum = 9 := by
        rw [hMapSum]
        decide
      have hOuter : ((Finset.univ : Finset Unit).toList.map fun (_ : Unit) => 9).sum = 9 := by
        rw [hMapSum]
        decide
      simpa only [hInner] using hOuter
    simpa [hArgPos, ctrlTheory] using hFin
  let Γ₄ : Ctx ctrlSig := [(), (), (), ()]
  let bRedex : ContextualAssignment ctrlSig rwRedexMetas Γ₄ := fun i =>
    Fin.cases (motive := fun j => Term ctrlSig ((rwRedexMetas.get j).1 ++ Γ₄) (rwRedexMetas.get j).2)
      (.var (.succ (.succ (.succ .zero))))
      (fun j => Fin.cases
        (motive := fun k => Term ctrlSig ((rwRedexMetas.get k.succ).1 ++ Γ₄) (rwRedexMetas.get k.succ).2)
        (.var (.succ .zero)) (fun k => Fin.elim0 k) j) i
  have hRw0 : TheoryDerivesAtN ctrlTheory 0 none 1 (Γ := Γ₄) []
      (.rwStep () (cRedex (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
                  (cDone (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))) :=
    TheoryStep.rwRule (T := ctrlTheory) (k := 0) (prevD := none)
      (D := TheoryDerivesAtN ctrlTheory 0 none 0) (H := []) (r := rwRedexRule)
      (List.mem_cons_of_mem _ List.mem_cons_self) bRedex (fun _ h => nomatch h)
  have hRw1 : TheoryDerivesAtN ctrlTheory 0 none 2 (Γ := [(), (), ()]) []
      (.rwStep () (cLam (cRedex (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))
                  (cLam (cDone (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))) :=
    TheoryStep.congRw (S := ctrlSig) (o := CtrlOp.lam) ⟨0, by decide⟩ (.zero .nil hRw0)
  have hRw2 : TheoryDerivesAtN ctrlTheory 0 none 3 (Γ := [(), ()]) []
      (.rwStep () (cLam (cLam (cRedex (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))
                  (cLam (cLam (cDone (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))) :=
    TheoryStep.congRw (S := ctrlSig) (o := CtrlOp.lam) ⟨0, by decide⟩ (.zero .nil hRw1)
  have hRw3 : TheoryDerivesAtN ctrlTheory 0 none 4 (Γ := [()]) []
      (.rwStep () (cLam (cLam (cLam (cRedex (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))))
                  (cLam (cLam (cLam (cDone (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))))) :=
    TheoryStep.congRw (S := ctrlSig) (o := CtrlOp.lam) ⟨0, by decide⟩ (.zero .nil hRw2)
  have hRw4 : TheoryDerivesAtN ctrlTheory 0 none 5 (Γ := []) [] (.rwStep () t4In t4Out) :=
    TheoryStep.congRw (S := ctrlSig) (o := CtrlOp.lam) ⟨0, by decide⟩ (.zero .nil hRw3)
  have hStepSrc : TheoryDerives ctrlTheory 0 (Γ := []) [] (.step () t4In t4Out) :=
    ⟨6, TheoryStep.stepMod
      (theoryDerivesAtN_mono (n := 1) (m := 5) (by omega) (TheoryStep.eqRefl t4In))
      hRw4
      (theoryDerivesAtN_mono (n := 1) (m := 5) (by omega) (TheoryStep.eqRefl t4Out))⟩
  exact ⟨hLen, (compileFiniteHO_adequate ctrlTheory 0 (Γ := []) [] _).mpr hStepSrc⟩

/-- **Positive Control 3 (`posControl_scoped_hyp_and_no_leakage`)**:
`fresh x in { with jH(x) in { jH(x) } }` derives `jOut(c)` under `compileFiniteHO`, with
zero hypothesis leakage after exiting the scope. -/
theorem posControl_scoped_hyp_and_no_leakage :
    TheoryDerives ScopeBoundaries.scopeLeakTheory 0 (Γ := []) [] (.judg .jOut () ScopeBoundaries.scopeC) ∧
    FHOProgramDerives (compileFiniteHO ScopeBoundaries.scopeLeakTheory)
      ScopeBoundaries.scopeLeakTheory.rank 0 []
      (packGoal (Γ := []) (.judg .jOut () ScopeBoundaries.scopeC)) ∧
    ¬ TheoryDerives ScopeBoundaries.scopeLeakTheory 0 (Γ := []) [] (.judg .jH () ScopeBoundaries.scopeC) ∧
    ¬ FHOProgramDerives (compileFiniteHO ScopeBoundaries.scopeLeakTheory)
      ScopeBoundaries.scopeLeakTheory.rank 0 []
      (packGoal (Γ := []) (.judg .jH () ScopeBoundaries.scopeC)) ∧
    ¬ TheoryDerives ScopeBoundaries.scopeLeakTheory 0 (Γ := [()]) [] (.judg .jH () (.var .zero)) :=
  ScopeBoundaries.no_hyp_leakage_after_exit

/-- **Positive Control 4 (`posControl_equational_vec_conversion_guarded`)**:
Equational indexed `Vec` is accepted BOTH in the abstract conversion-guarded model
(`Vec(plus zero (succ zero))` vs `Vec(succ zero)`) AND end-to-end inside the **ACTUAL
`FHOProgramDerives (compileFiniteHO ...)`** on `VecHOBridge.vecHOTheory` (with native
binder `vLam` and balanced `HOEquation` `plus(zero, n) == n`)! -/
theorem posControl_equational_vec_conversion_guarded :
    (let H : IdxHyps EquationalVecBoundary.natIdxSig Unit EquationalVecBoundary.VecTm :=
      [((), EquationalVecBoundary.idxPlus EquationalVecBoundary.idxZero
              (EquationalVecBoundary.idxSucc EquationalVecBoundary.idxZero), .vNil)]
     ConvGuardedDerives (compileConvGuardedIndexed EquationalVecBoundary.eqVecTheory)
      EquationalVecBoundary.eqVecTheory.idxConv
      H ((), EquationalVecBoundary.idxSucc EquationalVecBoundary.idxZero, .vNil)) ∧
    FHOProgramDerives
      (IndexedHOCompilation.compileConvGuardedIndexedHO IndexedHOCompilation.VecHOBridge.vecHOTheory)
      (fun _ => 0) 0 []
      (packGoal (Γ := []) (.judg () none
        (IndexedHOCompilation.mkAtIdx
          (IndexedHOCompilation.VecHOBridge.vSucc IndexedHOCompilation.VecHOBridge.vZero)
          (IndexedHOCompilation.VecHOBridge.vAppTm
            IndexedHOCompilation.VecHOBridge.vZero
            (IndexedHOCompilation.VecHOBridge.vSucc IndexedHOCompilation.VecHOBridge.vZero)
            IndexedHOCompilation.VecHOBridge.vNilTm
            (IndexedHOCompilation.VecHOBridge.vConsTm
              IndexedHOCompilation.VecHOBridge.vZero
              IndexedHOCompilation.VecHOBridge.vNilTm))))) :=
  ⟨EquationalVecBoundary.equational_vec_accepted_by_conversion_guarded,
   IndexedHOCompilation.VecHOBridge.equational_vec_ho_separation_on_compileFiniteHO.2.2.2⟩

/-- **Negative Control 1 (`negControl_nonMiller_four_incomparable_unifiers`)**:
Non-Miller application `M[a]` matched against `f(a, a)` has 4 distinct pairwise-unequal
solutions (`b₁, b₂, b₃, b₄`) and lacks a unique MGU. -/
theorem negControl_nonMiller_four_incomparable_unifiers :
    instClosed (NonMillerBoundary.assignOf NonMillerBoundary.b₁) NonMillerBoundary.nonMillerPat =
      NonMillerBoundary.targetFAA ∧
    instClosed (NonMillerBoundary.assignOf NonMillerBoundary.b₂) NonMillerBoundary.nonMillerPat =
      NonMillerBoundary.targetFAA ∧
    instClosed (NonMillerBoundary.assignOf NonMillerBoundary.b₃) NonMillerBoundary.nonMillerPat =
      NonMillerBoundary.targetFAA ∧
    instClosed (NonMillerBoundary.assignOf NonMillerBoundary.b₄) NonMillerBoundary.nonMillerPat =
      NonMillerBoundary.targetFAA ∧
    NonMillerBoundary.b₁ ≠ NonMillerBoundary.b₂ ∧ NonMillerBoundary.b₁ ≠ NonMillerBoundary.b₃ ∧
    NonMillerBoundary.b₁ ≠ NonMillerBoundary.b₄ ∧ NonMillerBoundary.b₂ ≠ NonMillerBoundary.b₃ ∧
    NonMillerBoundary.b₂ ≠ NonMillerBoundary.b₄ ∧ NonMillerBoundary.b₃ ≠ NonMillerBoundary.b₄ :=
  NonMillerBoundary.nonMiller_four_incomparable_unifiers

/-- **Negative Control 2 (`negControl_finite_ctx_indexed_program_misses_depth_succ`)**:
Any finite-site context-indexed second-order `RuleSyntax.Program` misses every depth `> D`. -/
theorem negControl_finite_ctx_indexed_program_misses_depth_succ
    {S : Signature} {O : Type} [DecidableEq O] {atomSort : S.Srt}
    (P : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)) [Finite P.Site]
    (hHasObs : ∀ i : P.Site, (P.rule i).body.take ≠ [] ∨ (P.rule i).body.read ≠ []) :
    ∃ D : ℕ, ∀ (w w' : RuleSyntax.State (RuleSyntax.Contextual.Terms S) O)
      (M : Multiset (GSLTCompilation.GuardedBridge.ScopedAtom S atomSort)),
      GSLTCompilation.GuardedBridge.ScopedCarriesBag w M →
      (∀ a ∈ M, D < a.1.length) →
      ¬ RuleSyntax.Transition (Interface.Frames.contextual S) O
          (RuleSyntax.Contextual.declarations S) P w w' :=
  finite_ctx_indexed_program_misses_depth_succ P hHasObs

/-- **Negative Control 3 (`negControl_context_free_absent_unsound_under_with`)**:
Reusing a context-free empty-hypothesis negative verdict inside `with jP(c)` unsoundly
derives `jQ(c)` whereas true scoped `TheoryDerives` and `compileFiniteHO` refute it. -/
theorem negControl_context_free_absent_unsound_under_with :
    let H : TheoryHyps ScopeBoundaries.scopeSig ScopeBoundaries.AbsentJudg [] :=
      [⟨.jP, (), ScopeBoundaries.scopeC⟩]
    (¬ TheoryDerives ScopeBoundaries.absentScopeTheory 0 (Γ := []) []
        (.judg .jP () ScopeBoundaries.scopeC)) ∧
    TheoryDerives ScopeBoundaries.absentScopeTheory 1 (Γ := []) []
      (.judg .jQ () ScopeBoundaries.scopeC) ∧
    (¬ TheoryDerives ScopeBoundaries.absentScopeTheory 1 (Γ := []) H
        (.judg .jQ () ScopeBoundaries.scopeC)) ∧
    (¬ FHOProgramDerives (compileFiniteHO ScopeBoundaries.absentScopeTheory)
        ScopeBoundaries.absentScopeTheory.rank 1
        (packHyps H) (packGoal (Γ := []) (.judg .jQ () ScopeBoundaries.scopeC))) ∧
    ScopeBoundaries.NaiveContextFreeAbsentStep ScopeBoundaries.absentScopeTheory H
      .jQ () ScopeBoundaries.scopeC :=
  ScopeBoundaries.context_free_absent_unsound_under_with

/-- **Negative Control 4 (`negControl_structural_index_matching_incomplete`)**:
Purely structural index matching misses `Vec(plus zero (succ zero))` vs `Vec(succ zero)`
BOTH in the abstract indexed-sort model AND end-to-end inside `FHOProgramDerives
(compileRigidIndexedHO vecHOTheory)`! -/
theorem negControl_structural_index_matching_incomplete :
    (let H : IdxHyps EquationalVecBoundary.natIdxSig Unit EquationalVecBoundary.VecTm :=
      [((), EquationalVecBoundary.idxPlus EquationalVecBoundary.idxZero
              (EquationalVecBoundary.idxSucc EquationalVecBoundary.idxZero), .vNil)]
     IdxDerives EquationalVecBoundary.eqVecTheory H
      ((), EquationalVecBoundary.idxSucc EquationalVecBoundary.idxZero, .vNil) ∧
     ¬ StructIdxDerives EquationalVecBoundary.eqVecTheory H
        ((), EquationalVecBoundary.idxSucc EquationalVecBoundary.idxZero, .vNil)) ∧
    ¬ FHOProgramDerives
        (IndexedHOCompilation.compileRigidIndexedHO IndexedHOCompilation.VecHOBridge.vecHOTheory)
        (fun _ => 0) 0 []
        (packGoal (Γ := []) (.judg () none
          (IndexedHOCompilation.mkAtIdx
            (IndexedHOCompilation.VecHOBridge.vSucc IndexedHOCompilation.VecHOBridge.vZero)
            (IndexedHOCompilation.VecHOBridge.vAppTm
              IndexedHOCompilation.VecHOBridge.vZero
              (IndexedHOCompilation.VecHOBridge.vSucc IndexedHOCompilation.VecHOBridge.vZero)
              IndexedHOCompilation.VecHOBridge.vNilTm
              (IndexedHOCompilation.VecHOBridge.vConsTm
                IndexedHOCompilation.VecHOBridge.vZero
                IndexedHOCompilation.VecHOBridge.vNilTm))))) :=
  ⟨EquationalVecBoundary.structural_index_matching_incomplete,
   IndexedHOCompilation.VecHOBridge.equational_vec_ho_separation_on_compileFiniteHO.2.2.1⟩

/-- **Negative Control 5 (`negControl_without_exchange_misses_comm`)**:
Dropping equational `exchange` breaks completeness on symmetric `comm : add(x, y) == add(y, x)`. -/
theorem negControl_without_exchange_misses_comm :
    ¬ FHOProgramDerives (CommBoundary.dropExchange (compileFiniteHO CommBoundary.commTheory))
        CommBoundary.commTheory.rank 0 []
        (packGoal (Γ := []) (.step () (CommBoundary.commAdd CommBoundary.commB CommBoundary.commA)
          CommBoundary.commOk)) :=
  CommBoundary.without_exchange_misses_comm

/-- **Negative Control 6 (`negControl_indexed_inherits_conversion_complexity`)**:
Indexed-sort matching reduces 1-to-1 to arbitrary index conversion `R`. -/
theorem negControl_indexed_inherits_conversion_complexity {I : IdxSig}
    (R : ClosedIdx I → ClosedIdx I → Prop)
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    (hTrans : ∀ {x y z}, R x y → R y z → R x z)
    (i₁ i₂ : ClosedIdx I) :
    IdxDerives (singleHypTheory R hRefl hSymm hTrans) [((), i₁, ())] ((), i₂, ()) ↔ R i₁ i₂ :=
  indexed_matching_inherits_conversion_complexity R hRefl hSymm hTrans i₁ i₂

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FiniteHOCompilation

