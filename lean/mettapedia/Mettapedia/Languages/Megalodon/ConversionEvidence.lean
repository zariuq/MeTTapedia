import Mettapedia.Logic.TierZero.ComputedConversion
import Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic

/-!
# Tier-0 Conversion Evidence for Megalodon's Lazy Conversion (`ConversionEvidence`)

Instantiates `Mettapedia.Logic.TierZero.ComputedConversion.DeclaredComputation` on Megalodon's
erased terms `ETm` for any plain definition map `defs : Name → Option ETm`, so every conversion
accepted by `ConvLazy` comes with independently recheckable tier-0 evidence (`TierZero.check`)
without trusting any conversion machine or strategy.

## Main Results

1. **Computable Shift Inverses (`tpUnshift`, `eUnshift`, `etUnshift`)**:
   - Exact partial left-inverses to `tpShift c 1`, `eshift c 1`, and `etshift c 1`, certifying
     when a subterm is free of de Bruijn index `0` so `.eta` and `.teta` can be fired by a
     computable partial function.
2. **Declared Computation (`megalodonComp defs`)**:
   - Rules (`MegRule`): `beta`, `eta`, `tbeta`, `teta`, `unfold`.
   - Positions (`MegPos := List MegDir`): constructor-tagged paths into `ETm`.
   - `fire := fireAt defs`: partial function descending along a path and firing one rule at root.
3. **Exact Step & Closure Characterization**:
   - **Exact one-step relation (`megalodonComp_step_iff`)**: `(megalodonComp defs).Step` is
     exact single-step `EBeta1 ∨ EEta1 ∨ Delta1 defs`.
   - **Relation to `EStep ∨ Delta1 defs`**: `EStep` in `PolymorphicBetaEtaConfluence` is
     `EParBeta ∨ EEta1` (Takahashi parallel, reflexive β/tβ), which is strictly coarser in one step
     (`megalodonComp_step_imp_eStep_or_delta1`, `eStep_strictly_coarser_than_single_step`), while
     its reflexive-transitive and equivalence closures coincide **exactly**
     (`megalodonComp_reflTransGen_iff`, `megalodonComp_eqvGen_iff`), yielding confluence
     (`megalodonComp_confluent`) under `ClosedDefs` + `AcyclicDefs`.
4. **Tier-0 Evidence & Proof-Size Bounds from `ConvLazy`**:
   - `tier0_proof_of_betaEtaDeltaConv`: via `betaEtaDeltaConv_church_rosser` and
     `derivation_of_common_reduct`, every `BetaEtaDeltaConv defs u v` yields a common reduct `c`
     reached in `m` and `n` firings and an accepted tier-0 proof of length `≤ 2 * (m + n) + 4`.
   - `convLazy_has_tier0_proof`: untyped soundness on `tmBindClosed` terms under `ClosedProtDefs` +
     `DefAcyclic`, with the same `2 * (m + n) + 4` size bound.
   - `convLazy_iff_tier0_proof_genProp` / `convLazy_iff_tier0_proof_plain` and bundled
     `convLazy_genProp_tier0_evidence` / `convLazy_plain_tier0_evidence`: under `WellTypedEnv` +
     `DefAcyclic` (via `convLazy_total_genProp_defAcyclic` / `convLazy_total_plain_defAcyclic`),
     `ConvLazy env.tt a b .t` holds **if and only if** an accepted tier-0 proof exists, and every
     accepted pair has a proof of length `≤ 2 * (m + n) + 4` from a common reduct.
   - `convLazy_false_no_tier0_proof`: whenever `ConvLazy env.tt a b .f` on a same-typed pair
     (plain or genProp), no accepted tier-0 proof exists.
5. **Controls & Strict Axiom Audit**:
   - `control_needs_eta`: `λ(x:prop). f x ≡ f` (accepted by `ConvLazy`, tier-0 proof of length
     `≤ 6`, provably NOT convertible by β + δ alone).
   - `control_needs_unfold`: `nmId nmQ ≡ nmQ` (accepted by `ConvLazy`, tier-0 proof of length
     `≤ 8`, provably NOT convertible by β + η alone).
   - `control_late_realized_param_tier0_proof`: late-realized parameter breaking `RankedAcyclic`
     yet accepted by `ConvLazy` with a tier-0 proof of length `≤ 12`.
   - `control_refused_no_tier0_proof`: distinct parameters `nmP` vs `nmQ` refused by `ConvLazy`
     with provably no accepted tier-0 proof.
   - All exported theorems audited strictly within `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ConversionEvidence

open _root_.Relation
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.ComputedConversion
open Mettapedia.Logic.PolymorphicBetaEtaConfluence
open Mettapedia.Languages.Megalodon.RuleModuleBindings
  (UNat MBool Name Tp Tm tpEq_iff tmEq_iff)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic

/-! ## Section 1: Computable Partial Shift Inverses (`tpUnshift`, `eUnshift`, `etUnshift`) -/

/-- Partial left-inverse to `tpShift c 1`: succeeds iff type variable `c` does not occur free
in `a`, decrementing all free type variables `> c` by `1`. -/
def tpUnshift (c : Nat) : Tp → Option Tp
  | .var i =>
    if i.toNat < c then some (.var i)
    else if i.toNat = c then none
    else some (.var (UNat.ofNat (i.toNat - 1)))
  | .prop => some .prop
  | .base i => some (.base i)
  | .arr a b => do
    let a' ← tpUnshift c a
    let b' ← tpUnshift c b
    some (.arr a' b')
  | .all a => (tpUnshift (c + 1) a).map .all

theorem tpUnshift_eq_some_iff (c : Nat) (a b : Tp) :
    tpUnshift c a = some b ↔ a = tpShift c 1 b := by
  constructor
  · intro h
    induction a generalizing c b with
    | var i =>
      simp only [tpUnshift] at h
      split at h
      · rename_i hlt
        cases h
        simp [tpShift, hlt]
      · split at h
        · cases h
        · rename_i hge hne
          cases h
          have hge' : ¬ i.toNat - 1 < c := by omega
          have hadd : 1 + (i.toNat - 1) = i.toNat := by omega
          simp [tpShift, UNat.toNat_ofNat, hge', hadd, UNat.ofNat_toNat]
    | prop => cases h; rfl
    | base i => cases h; rfl
    | arr a1 a2 ih1 ih2 =>
      simp only [tpUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨b1, h1, b2, h2, rfl⟩
      simp [tpShift, ih1 c b1 h1, ih2 c b2 h2]
    | all a1 ih =>
      simp only [tpUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨b1, h1, rfl⟩
      simp [tpShift, ih (c + 1) b1 h1]
  · intro h
    subst h
    induction b generalizing c with
    | var j =>
      simp only [tpShift, tpUnshift]
      split
      · simp [*]
      · rename_i hge
        have h1 : ¬ 1 + j.toNat < c := by omega
        have h2 : 1 + j.toNat ≠ c := by omega
        have hsub : 1 + j.toNat - 1 = j.toNat := by omega
        simp [UNat.toNat_ofNat, h1, h2, hsub, UNat.ofNat_toNat]
    | prop => rfl
    | base i => rfl
    | arr b1 b2 ih1 ih2 =>
      simp [tpShift, tpUnshift, ih1 c, ih2 c]
    | all b1 ih =>
      simp [tpShift, tpUnshift, ih (c + 1)]

/-- Partial left-inverse to `eshift c 1`: succeeds iff term variable `c` does not occur free in
`g`, decrementing all free term variables `> c` by `1`. -/
def eUnshift (c : Nat) : ETm → Option ETm
  | .db i =>
    if i < c then some (.db i)
    else if i = c then none
    else some (.db (i - 1))
  | .atom a => some (.atom a)
  | .app f x => do
    let f' ← eUnshift c f
    let x' ← eUnshift c x
    some (.app f' x')
  | .lam b => (eUnshift (c + 1) b).map .lam
  | .typeApp f a => (eUnshift c f).map (fun f' => .typeApp f' a)
  | .typeLam b => (eUnshift c b).map .typeLam
  | .unary op _ => nomatch op
  | .bin op p q => do
    let p' ← eUnshift c p
    let q' ← eUnshift c q
    some (.bin op p' q')
  | .bind op a b => (eUnshift (c + 1) b).map (fun b' => .bind op a b')
  | .tbind op b => (eUnshift c b).map (fun b' => .tbind op b')

theorem eUnshift_eq_some_iff (c : Nat) (g f : ETm) :
    eUnshift c g = some f ↔ g = eshift c 1 f := by
  constructor
  · intro h
    induction g generalizing c f with
    | db i =>
      simp only [eUnshift] at h
      split at h
      · rename_i hlt; cases h; simp [eshift, pshift, hlt]
      · split at h
        · cases h
        · rename_i hge hne; cases h
          have hge' : ¬ i - 1 < c := by omega
          simp only [eshift, pshift, hge', ↓reduceIte]
          congr 1; omega
    | atom a => cases h; rfl
    | app g1 g2 ih1 ih2 =>
      simp only [eUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨f1, h1, f2, h2, rfl⟩
      simp [eshift, pshift, ih1 c f1 h1, ih2 c f2 h2]
    | lam b ih =>
      simp only [eUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [eshift, pshift, ih (c + 1) f1 h1]
    | typeApp g1 a ih =>
      simp only [eUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [eshift, pshift, ih c f1 h1]
    | typeLam b ih =>
      simp only [eUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [eshift, pshift, ih c f1 h1]
    | unary op _ => exact nomatch op
    | bin op p q ihp ihq =>
      simp only [eUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨f1, h1, f2, h2, rfl⟩
      simp [eshift, pshift, ihp c f1 h1, ihq c f2 h2]
    | bind op a b ih =>
      simp only [eUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [eshift, pshift, ih (c + 1) f1 h1]
    | tbind op b ih =>
      simp only [eUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [eshift, pshift, ih c f1 h1]
  · intro h
    subst h
    induction f generalizing c with
    | db i =>
      simp only [eshift, pshift, eUnshift]
      split
      · simp [*]
      · rename_i hge
        have h1 : ¬ 1 + i < c := by omega
        have h2 : 1 + i ≠ c := by omega
        simp [h1, h2]
    | atom a => rfl
    | app f1 f2 ih1 ih2 => simp [eshift, pshift, eUnshift, ih1 c, ih2 c]
    | lam b ih => simp [eshift, pshift, eUnshift, ih (c + 1)]
    | typeApp f1 a ih => simp [eshift, pshift, eUnshift, ih c]
    | typeLam b ih => simp [eshift, pshift, eUnshift, ih c]
    | unary op _ => exact nomatch op
    | bin op p q ihp ihq => simp [eshift, pshift, eUnshift, ihp c, ihq c]
    | bind op a b ih => simp [eshift, pshift, eUnshift, ih (c + 1)]
    | tbind op b ih => simp [eshift, pshift, eUnshift, ih c]

/-- Partial left-inverse to `etshift c 1`: succeeds iff type variable `c` does not occur free in
`g`, decrementing all free type variables `> c` by `1`. -/
def etUnshift (c : Nat) : ETm → Option ETm
  | .db i => some (.db i)
  | .atom a => some (.atom a)
  | .app f x => do
    let f' ← etUnshift c f
    let x' ← etUnshift c x
    some (.app f' x')
  | .lam b => (etUnshift c b).map .lam
  | .typeApp f a => do
    let f' ← etUnshift c f
    let a' ← tpUnshift c a
    some (.typeApp f' a')
  | .typeLam b => (etUnshift (c + 1) b).map .typeLam
  | .unary op _ => nomatch op
  | .bin op p q => do
    let p' ← etUnshift c p
    let q' ← etUnshift c q
    some (.bin op p' q')
  | .bind op a b => do
    let a' ← tpUnshift c a
    let b' ← etUnshift c b
    some (.bind op a' b')
  | .tbind op b => (etUnshift (c + 1) b).map (fun b' => .tbind op b')

theorem etUnshift_eq_some_iff (c : Nat) (g f : ETm) :
    etUnshift c g = some f ↔ g = etshift c 1 f := by
  constructor
  · intro h
    induction g generalizing c f with
    | db i => cases h; rfl
    | atom a => cases h; rfl
    | app g1 g2 ih1 ih2 =>
      simp only [etUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨f1, h1, f2, h2, rfl⟩
      simp [etshift, ptshift, ih1 c f1 h1, ih2 c f2 h2]
    | lam b ih =>
      simp only [etUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [etshift, ptshift, ih c f1 h1]
    | typeApp g1 a ih =>
      simp only [etUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨f1, h1, a1, ha1, rfl⟩
      simp [etshift, ptshift, mgTypeOps, ih c f1 h1, (tpUnshift_eq_some_iff c a a1).mp ha1]
    | typeLam b ih =>
      simp only [etUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [etshift, ptshift, ih (c + 1) f1 h1]
    | unary op _ => exact nomatch op
    | bin op p q ihp ihq =>
      simp only [etUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨f1, h1, f2, h2, rfl⟩
      simp [etshift, ptshift, ihp c f1 h1, ihq c f2 h2]
    | bind op a b ih =>
      simp only [etUnshift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨a1, ha1, f1, h1, rfl⟩
      simp [etshift, ptshift, mgTypeOps, (tpUnshift_eq_some_iff c a a1).mp ha1, ih c f1 h1]
    | tbind op b ih =>
      simp only [etUnshift, Option.map_eq_some_iff] at h
      rcases h with ⟨f1, h1, rfl⟩
      simp [etshift, ptshift, ih (c + 1) f1 h1]
  · intro h
    subst h
    induction f generalizing c with
    | db i => rfl
    | atom a => rfl
    | app f1 f2 ih1 ih2 => simp [etshift, ptshift, etUnshift, ih1 c, ih2 c]
    | lam b ih => simp [etshift, ptshift, etUnshift, ih c]
    | typeApp f1 a ih =>
      simp only [etshift, ptshift, etUnshift]
      have h1 : etUnshift c (ptshift mgTypeOps c 1 f1) = some f1 := ih c
      have h2 : tpUnshift c (mgTypeOps.shift c 1 a) = some a :=
        (tpUnshift_eq_some_iff c _ a).mpr rfl
      simp [h1, h2]
    | typeLam b ih => simp [etshift, ptshift, etUnshift, ih (c + 1)]
    | unary op _ => exact nomatch op
    | bin op p q ihp ihq => simp [etshift, ptshift, etUnshift, ihp c, ihq c]
    | bind op a b ih =>
      simp only [etshift, ptshift, etUnshift]
      have h1 : tpUnshift c (mgTypeOps.shift c 1 a) = some a :=
        (tpUnshift_eq_some_iff c _ a).mpr rfl
      have h2 : etUnshift c (ptshift mgTypeOps c 1 b) = some b := ih c
      simp [h1, h2]
    | tbind op b ih => simp [etshift, ptshift, etUnshift, ih (c + 1)]

/-! ## Section 2: `DeclaredComputation` Instance on `ETm` -/

/-- The five computation rules of Megalodon's erased-term βηδ-conversion. -/
inductive MegRule where
  /-- Term β-contraction: `(λ b) x ↦ einst 0 x b`. -/
  | beta
  /-- Term η-contraction: `λ ((eshift 0 1 f) 0) ↦ f`. -/
  | eta
  /-- Type β-contraction: `(Λ b) [a] ↦ etinst 0 a b`. -/
  | tbeta
  /-- Type η-contraction: `Λ ((etshift 0 1 f) [var 0]) ↦ f`. -/
  | teta
  /-- Definition unfolding: `named n ↦ body` when `defs n = some body`. -/
  | unfold
  deriving DecidableEq, Repr

/-- One step downward into an `ETm` subterm. -/
inductive MegDir where
  | appL
  | appR
  | lam
  | typeApp
  | typeLam
  | impL
  | impR
  | all
  | typeAll
  deriving DecidableEq, Repr

/-- A position in an `ETm` term: a path of child directions from the root. -/
abbrev MegPos : Type := List MegDir

/-- Fire a single rule at the root of an `ETm` term. -/
def fireRoot (defs : Name → Option ETm) : MegRule → ETm → Option ETm
  | .beta, .app (.lam b) x => some (einst 0 x b)
  | .eta, .lam (.app g (.db 0)) => eUnshift 0 g
  | .tbeta, .typeApp (.typeLam b) a => some (etinst 0 a b)
  | .teta, .typeLam (.typeApp g (.var .z)) => etUnshift 0 g
  | .unfold, .atom (.named n) => defs n
  | _, _ => none

/-- Fire a single rule at position `pos` inside an `ETm` term. -/
def fireAt (defs : Name → Option ETm) (r : MegRule) : MegPos → ETm → Option ETm
  | [], t => fireRoot defs r t
  | .appL :: ds, .app f x => (fireAt defs r ds f).map (fun f' => .app f' x)
  | .appR :: ds, .app f x => (fireAt defs r ds x).map (fun x' => .app f x')
  | .lam :: ds, .lam b => (fireAt defs r ds b).map .lam
  | .typeApp :: ds, .typeApp f a => (fireAt defs r ds f).map (fun f' => .typeApp f' a)
  | .typeLam :: ds, .typeLam b => (fireAt defs r ds b).map .typeLam
  | .impL :: ds, .bin op p q => (fireAt defs r ds p).map (fun p' => .bin op p' q)
  | .impR :: ds, .bin op p q => (fireAt defs r ds q).map (fun q' => .bin op p q')
  | .all :: ds, .bind op a b => (fireAt defs r ds b).map (fun b' => .bind op a b')
  | .typeAll :: ds, .tbind op b => (fireAt defs r ds b).map (fun b' => .tbind op b')
  | _ :: _, _ => none

/-- **Megalodon erased-term βηδ declared computation** for a plain definition map
`defs : Name → Option ETm`. -/
abbrev megalodonComp (defs : Name → Option ETm) : DeclaredComputation.{0} where
  T := ETm
  Rule := MegRule
  Pos := MegPos
  fire := fireAt defs

/-! ## Section 3: Exact One-Step Characterization & Equivalence with `EStep ∨ Delta1 defs` -/

/-- Single-step term and type β-contraction on `ETm` (one redex at one position). -/
inductive EBeta1 : ETm → ETm → Prop
  | beta {b x : ETm} : EBeta1 (.app (.lam b) x) (einst 0 x b)
  | tbeta {b : ETm} {a : Tp} : EBeta1 (.typeApp (.typeLam b) a) (etinst 0 a b)
  | appL {f f' x : ETm} : EBeta1 f f' → EBeta1 (.app f x) (.app f' x)
  | appR {f x x' : ETm} : EBeta1 x x' → EBeta1 (.app f x) (.app f x')
  | lam {b b' : ETm} : EBeta1 b b' → EBeta1 (.lam b) (.lam b')
  | typeApp {f f' : ETm} {a : Tp} : EBeta1 f f' → EBeta1 (.typeApp f a) (.typeApp f' a)
  | typeLam {b b' : ETm} : EBeta1 b b' → EBeta1 (.typeLam b) (.typeLam b')
  | impL {p p' q : ETm} : EBeta1 p p' → EBeta1 (.imp p q) (.imp p' q)
  | impR {p q q' : ETm} : EBeta1 q q' → EBeta1 (.imp p q) (.imp p q')
  | all {a : Tp} {b b' : ETm} : EBeta1 b b' → EBeta1 (.all a b) (.all a b')
  | typeAll {b b' : ETm} : EBeta1 b b' → EBeta1 (.typeAll b) (.typeAll b')

/-- Combined single-redex step on `ETm`: single-step β/tβ, single-step η/tη, or single-step δ. -/
def SingleStep (defs : Name → Option ETm) (u v : ETm) : Prop :=
  EBeta1 u v ∨ EEta1 u v ∨ Delta1 defs u v

private theorem fireRoot_sound {defs : Name → Option ETm} {r : MegRule} {u v : ETm}
    (h : fireRoot defs r u = some v) : SingleStep defs u v := by
  cases r with
  | beta =>
    cases u with
    | app f x =>
      cases f with
      | lam b =>
        simp only [fireRoot, Option.some.injEq] at h
        subst h
        exact Or.inl .beta
      | _ => simp [fireRoot] at h
    | _ => simp [fireRoot] at h
  | eta =>
    cases u with
    | lam body =>
      cases body with
      | app g arg =>
        cases arg with
        | db i =>
          cases i with
          | zero =>
            simp only [fireRoot] at h
            have hg := (eUnshift_eq_some_iff 0 g v).mp h
            subst hg
            exact Or.inr (Or.inl .eta)
          | succ _ => simp [fireRoot] at h
        | _ => simp [fireRoot] at h
      | _ => simp [fireRoot] at h
    | _ => simp [fireRoot] at h
  | tbeta =>
    cases u with
    | typeApp f a =>
      cases f with
      | typeLam b =>
        simp only [fireRoot, Option.some.injEq] at h
        subst h
        exact Or.inl .tbeta
      | _ => simp [fireRoot] at h
    | _ => simp [fireRoot] at h
  | teta =>
    cases u with
    | typeLam body =>
      cases body with
      | typeApp g a =>
        cases a with
        | var i =>
          cases i with
          | z =>
            simp only [fireRoot] at h
            have hg := (etUnshift_eq_some_iff 0 g v).mp h
            subst hg
            exact Or.inr (Or.inl .teta)
          | s _ => simp [fireRoot] at h
        | _ => simp [fireRoot] at h
      | _ => simp [fireRoot] at h
    | _ => simp [fireRoot] at h
  | unfold =>
    cases u with
    | atom a =>
      cases a with
      | named n =>
        simp only [fireRoot] at h
        exact Or.inr (Or.inr (.unfold h))
      | prim _ => simp [fireRoot] at h
    | _ => simp [fireRoot] at h

private theorem fireAt_sound {defs : Name → Option ETm} {r : MegRule} {pos : MegPos} {u v : ETm}
    (h : fireAt defs r pos u = some v) : SingleStep defs u v := by
  induction pos generalizing u v with
  | nil => exact fireRoot_sound h
  | cons d ds ih =>
    cases d with
    | appL =>
      cases u with
      | app f x =>
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨f', hf', rfl⟩
        rcases ih hf' with hb | he | hd
        · exact Or.inl (.appL hb)
        · exact Or.inr (Or.inl (.appL he))
        · exact Or.inr (Or.inr (.appL hd))
      | _ => simp [fireAt] at h
    | appR =>
      cases u with
      | app f x =>
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨x', hx', rfl⟩
        rcases ih hx' with hb | he | hd
        · exact Or.inl (.appR hb)
        · exact Or.inr (Or.inl (.appR he))
        · exact Or.inr (Or.inr (.appR hd))
      | _ => simp [fireAt] at h
    | lam =>
      cases u with
      | lam b =>
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb', rfl⟩
        rcases ih hb' with hb | he | hd
        · exact Or.inl (.lam hb)
        · exact Or.inr (Or.inl (.lam he))
        · exact Or.inr (Or.inr (.lam hd))
      | _ => simp [fireAt] at h
    | typeApp =>
      cases u with
      | typeApp f a =>
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨f', hf', rfl⟩
        rcases ih hf' with hb | he | hd
        · exact Or.inl (.typeApp hb)
        · exact Or.inr (Or.inl (.typeApp he))
        · exact Or.inr (Or.inr (.typeApp hd))
      | _ => simp [fireAt] at h
    | typeLam =>
      cases u with
      | typeLam b =>
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb', rfl⟩
        rcases ih hb' with hb | he | hd
        · exact Or.inl (.typeLam hb)
        · exact Or.inr (Or.inl (.typeLam he))
        · exact Or.inr (Or.inr (.typeLam hd))
      | _ => simp [fireAt] at h
    | impL =>
      cases u with
      | bin op p q =>
        cases op
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨p', hp', rfl⟩
        rcases ih hp' with hb | he | hd
        · exact Or.inl (.impL hb)
        · exact Or.inr (Or.inl (.binL he))
        · exact Or.inr (Or.inr (.impL hd))
      | _ => simp [fireAt] at h
    | impR =>
      cases u with
      | bin op p q =>
        cases op
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨q', hq', rfl⟩
        rcases ih hq' with hb | he | hd
        · exact Or.inl (.impR hb)
        · exact Or.inr (Or.inl (.binR he))
        · exact Or.inr (Or.inr (.impR hd))
      | _ => simp [fireAt] at h
    | all =>
      cases u with
      | bind op a b =>
        cases op
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb', rfl⟩
        rcases ih hb' with hb | he | hd
        · exact Or.inl (.all hb)
        · exact Or.inr (Or.inl (.bind he))
        · exact Or.inr (Or.inr (.all hd))
      | _ => simp [fireAt] at h
    | typeAll =>
      cases u with
      | tbind op b =>
        cases op
        simp only [fireAt, Option.map_eq_some_iff] at h
        rcases h with ⟨b', hb', rfl⟩
        rcases ih hb' with hb | he | hd
        · exact Or.inl (.typeAll hb)
        · exact Or.inr (Or.inl (.tbind he))
        · exact Or.inr (Or.inr (.typeAll hd))
      | _ => simp [fireAt] at h

theorem eBeta1_to_step {defs : Name → Option ETm} {u v : ETm} (h : EBeta1 u v) :
    (megalodonComp defs).Step u v := by
  induction h with
  | beta => exact ⟨.beta, [], rfl⟩
  | tbeta => exact ⟨.tbeta, [], rfl⟩
  | appL _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .appL :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | appR _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .appR :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | lam _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .lam :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeApp _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeApp :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeLam _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeLam :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | impL _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .impL :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | impR _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .impR :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | all _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .all :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeAll _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeAll :: p, by simpa [megalodonComp, fireAt] using hp⟩

theorem eEta1_to_step {defs : Name → Option ETm} {u v : ETm} (h : EEta1 u v) :
    (megalodonComp defs).Step u v := by
  induction h with
  | @eta f =>
    exact ⟨.eta, [], by
      simp only [megalodonComp, fireAt, fireRoot]
      exact (eUnshift_eq_some_iff 0 (eshift 0 1 f) f).mpr rfl⟩
  | @teta f =>
    exact ⟨.teta, [], by
      simp only [megalodonComp, fireAt, fireRoot]
      exact (etUnshift_eq_some_iff 0 (etshift 0 1 f) f).mpr rfl⟩
  | appL _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .appL :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | appR _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .appR :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | lam _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .lam :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeApp _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeApp :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeLam _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeLam :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | @unary op _ _ _ => exact nomatch op
  | binL _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .impL :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | binR _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .impR :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | bind _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .all :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | tbind _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeAll :: p, by simpa [megalodonComp, fireAt] using hp⟩

theorem delta1_to_step {defs : Name → Option ETm} {u v : ETm} (h : Delta1 defs u v) :
    (megalodonComp defs).Step u v := by
  induction h with
  | unfold hd => exact ⟨.unfold, [], by simp [megalodonComp, fireAt, fireRoot, hd]⟩
  | appL _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .appL :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | appR _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .appR :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | lam _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .lam :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | impL _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .impL :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | impR _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .impR :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | all _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .all :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeApp _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeApp :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeLam _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeLam :: p, by simpa [megalodonComp, fireAt] using hp⟩
  | typeAll _ ih => rcases ih with ⟨r, p, hp⟩; exact ⟨r, .typeAll :: p, by simpa [megalodonComp, fireAt] using hp⟩

/-- **Exact One-Step Characterization**: the one-step firing relation of `megalodonComp defs` is
precisely single-step β/tβ, single-step η/tη, or single-step δ (`SingleStep defs`). -/
theorem megalodonComp_step_iff (defs : Name → Option ETm) (u v : ETm) :
    (megalodonComp defs).Step u v ↔ SingleStep defs u v := by
  constructor
  · rintro ⟨r, pos, h⟩; exact fireAt_sound h
  · rintro (hb | he | hd)
    · exact eBeta1_to_step hb
    · exact eEta1_to_step he
    · exact delta1_to_step hd

theorem eBeta1_to_eParBeta {u v : ETm} (h : EBeta1 u v) : EParBeta u v := by
  induction h with
  | beta => exact .beta (eParBeta_refl _) (eParBeta_refl _)
  | tbeta => exact .tbeta (eParBeta_refl _)
  | appL _ ih => exact .app ih (eParBeta_refl _)
  | appR _ ih => exact .app (eParBeta_refl _) ih
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | impL _ ih => exact .bin ih (eParBeta_refl _)
  | impR _ ih => exact .bin (eParBeta_refl _) ih
  | all _ ih => exact .bind ih
  | typeAll _ ih => exact .tbind ih

/-- Every single firing of `megalodonComp defs` is a step in `EStep ∨ Delta1 defs`. -/
theorem megalodonComp_step_imp_eStep_or_delta1 {defs : Name → Option ETm} {u v : ETm}
    (h : (megalodonComp defs).Step u v) : EStep u v ∨ Delta1 defs u v := by
  rcases (megalodonComp_step_iff defs u v).mp h with hb | he | hd
  · exact Or.inl (Or.inl (eBeta1_to_eParBeta hb))
  · exact Or.inl (Or.inr he)
  · exact Or.inr hd

/-- `EStep` (which uses reflexive parallel β-reduction `EParBeta`) is strictly coarser than
single-position firing in one step: `.db 0` has `EStep (.db 0) (.db 0)` by `ParBeta.db`, while
no single-position rule fires on `.db 0`. -/
theorem eStep_strictly_coarser_than_single_step (defs : Name → Option ETm) :
    ∃ u v : ETm, EStep u v ∧ ¬ (megalodonComp defs).Step u v := by
  refine ⟨.db 0, .db 0, Or.inl .db, ?_⟩
  rintro ⟨r, pos, h⟩
  cases pos with
  | nil => cases r <;> simp [megalodonComp, fireAt, fireRoot] at h
  | cons d ds => cases d <;> simp [megalodonComp, fireAt] at h

private theorem eBeta1Star_appL {f f' x : ETm} (h : ReflTransGen EBeta1 f f') :
    ReflTransGen EBeta1 (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.appL hs)

private theorem eBeta1Star_appR {f x x' : ETm} (h : ReflTransGen EBeta1 x x') :
    ReflTransGen EBeta1 (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.appR hs)

private theorem eBeta1Star_lam {b b' : ETm} (h : ReflTransGen EBeta1 b b') :
    ReflTransGen EBeta1 (.lam b) (.lam b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.lam hs)

private theorem eBeta1Star_typeApp {f f' : ETm} {a : Tp} (h : ReflTransGen EBeta1 f f') :
    ReflTransGen EBeta1 (.typeApp f a) (.typeApp f' a) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.typeApp hs)

private theorem eBeta1Star_typeLam {b b' : ETm} (h : ReflTransGen EBeta1 b b') :
    ReflTransGen EBeta1 (.typeLam b) (.typeLam b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.typeLam hs)

private theorem eBeta1Star_impL {p p' q : ETm} (h : ReflTransGen EBeta1 p p') :
    ReflTransGen EBeta1 (.imp p q) (.imp p' q) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.impL hs)

private theorem eBeta1Star_impR {p q q' : ETm} (h : ReflTransGen EBeta1 q q') :
    ReflTransGen EBeta1 (.imp p q) (.imp p q') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.impR hs)

private theorem eBeta1Star_all {a : Tp} {b b' : ETm} (h : ReflTransGen EBeta1 b b') :
    ReflTransGen EBeta1 (.all a b) (.all a b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.all hs)

private theorem eBeta1Star_typeAll {b b' : ETm} (h : ReflTransGen EBeta1 b b') :
    ReflTransGen EBeta1 (.typeAll b) (.typeAll b') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (.typeAll hs)

/-- Every parallel β/tβ step `EParBeta u v` decomposes into a finite sequence of single-step
`EBeta1` contractions. -/
theorem eParBeta_to_reflTransGen_eBeta1 {u v : ETm} (h : EParBeta u v) :
    ReflTransGen EBeta1 u v := by
  induction h with
  | db | atom => exact .refl
  | app _ _ ihf ihx => exact (eBeta1Star_appL ihf).trans (eBeta1Star_appR ihx)
  | lam _ ih => exact eBeta1Star_lam ih
  | typeApp _ ih => exact eBeta1Star_typeApp ih
  | typeLam _ ih => exact eBeta1Star_typeLam ih
  | @unary op _ _ _ => exact nomatch op
  | @bin op _ _ _ _ _ _ ihp ihq => cases op; exact (eBeta1Star_impL ihp).trans (eBeta1Star_impR ihq)
  | @bind op _ _ _ _ ih => cases op; exact eBeta1Star_all ih
  | @tbind op _ _ _ ih => cases op; exact eBeta1Star_typeAll ih
  | beta _ _ ihb ihx =>
    exact ((eBeta1Star_appL (eBeta1Star_lam ihb)).trans (eBeta1Star_appR ihx)).tail .beta
  | tbeta _ ihb =>
    exact (eBeta1Star_typeApp (eBeta1Star_typeLam ihb)).tail .tbeta

private theorem reflTransGen_to_eqvGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : ReflTransGen R a b) : EqvGen R a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .trans _ _ _ ih (.rel _ _ hs)

/-- **Exact Multi-Step Equality**: multi-step single-position firing of `megalodonComp defs`
coincides **exactly** with multi-step `EStep ∨ Delta1 defs`. -/
theorem megalodonComp_reflTransGen_iff (defs : Name → Option ETm) (u v : ETm) :
    ReflTransGen (megalodonComp defs).Step u v ↔
      ReflTransGen (fun x y => EStep x y ∨ Delta1 defs x y) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact .tail ih (megalodonComp_step_imp_eStep_or_delta1 hs)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      refine ih.trans ?_
      rcases hs with (hpb | heta) | hd
      · exact ReflTransGen.mono (fun _ _ hb => eBeta1_to_step hb) _ _
          (eParBeta_to_reflTransGen_eBeta1 hpb)
      · exact .single (eEta1_to_step heta)
      · exact .single (delta1_to_step hd)

/-- **Exact Conversion Equality**: the equivalence closure of `(megalodonComp defs).Step`
(and therefore tier-0 derivability & acceptance for `conversion (megalodonComp defs)`) coincides
**exactly** with `BetaEtaDeltaConv defs`. -/
theorem megalodonComp_eqvGen_iff (defs : Name → Option ETm) (u v : ETm) :
    EqvGen (megalodonComp defs).Step u v ↔ BetaEtaDeltaConv defs u v := by
  rw [betaEtaDeltaConv_iff_eqvGen]
  constructor
  · intro h
    exact EqvGen.mono (fun _ _ hs => megalodonComp_step_imp_eStep_or_delta1 hs) _ _ h
  · intro h
    induction h with
    | rel _ _ hs =>
      rcases hs with (hpb | heta) | hd
      · exact reflTransGen_to_eqvGen
          (ReflTransGen.mono (fun _ _ hb => eBeta1_to_step hb) _ _
            (eParBeta_to_reflTransGen_eBeta1 hpb))
      · exact .rel _ _ (eEta1_to_step heta)
      · exact .rel _ _ (delta1_to_step hd)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- **Confluence of `megalodonComp defs`**: under any closed, acyclic definition map,
`(megalodonComp defs).Step` is confluent. -/
theorem megalodonComp_confluent {defs : Name → Option ETm}
    (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs) :
    Confluent (megalodonComp defs).Step := by
  intro a b c hab hac
  have hba : EqvGen (megalodonComp defs).Step b c :=
    .trans _ a _ (.symm _ _ (reflTransGen_to_eqvGen hab)) (reflTransGen_to_eqvGen hac)
  have hbed : BetaEtaDeltaConv defs b c := (megalodonComp_eqvGen_iff defs b c).mp hba
  obtain ⟨w, hwb, hwc⟩ := betaEtaDeltaConv_church_rosser hclosed hacyc hbed
  exact ⟨w, (megalodonComp_reflTransGen_iff defs b w).mpr hwb,
            (megalodonComp_reflTransGen_iff defs c w).mpr hwc⟩

/-! ## Section 4: Tier-0 Proofs & Size Bounds from `ConvLazy` -/

/-- **Tier-0 Proof & Size Bound from `BetaEtaDeltaConv`**:
under any closed, acyclic definition map, every `BetaEtaDeltaConv defs u v` yields a common
reduct `c` reached in `m` and `n` single-position firings, a tier-0 derivation, and an accepted
tier-0 proof of length `≤ 2 * (m + n) + 4` (via `betaEtaDeltaConv_church_rosser` and
`derivation_of_common_reduct`). -/
theorem tier0_proof_of_betaEtaDeltaConv
    {defs : Name → Option ETm} (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs)
    {u v : ETm} (hconv : BetaEtaDeltaConv defs u v) :
    ∃ (c : ETm) (m n : ℕ),
      (megalodonComp defs).Reaches m u c ∧
      (megalodonComp defs).Reaches n v c ∧
      Derivable (conversion (megalodonComp defs)) [] (u, v) ∧
      ∃ (proof : List (Node (conversion (megalodonComp defs)))) (root : Kid),
        check [] proof root (u, v) = true ∧ proof.length ≤ 2 * (m + n) + 4 := by
  obtain ⟨c, huc, hvc⟩ := betaEtaDeltaConv_church_rosser hclosed hacyc hconv
  obtain ⟨m, hrm⟩ := DeclaredComputation.reflTransGen_iff_reaches.mp
    ((megalodonComp_reflTransGen_iff defs u c).mpr huc)
  obtain ⟨n, hrn⟩ := DeclaredComputation.reflTransGen_iff_reaches.mp
    ((megalodonComp_reflTransGen_iff defs v c).mpr hvc)
  obtain ⟨hderiv, proof, root, hchk, hlen⟩ := derivation_of_common_reduct hrm hrn
  exact ⟨c, m, n, hrm, hrn, hderiv, proof, root, hchk, hlen⟩

/-- **Untyped Soundness into Tier-0 Evidence (`DefAcyclic`)**:
every pair of `tmBindClosed` terms accepted by `ConvLazy tt a b .t` in a closed, `DefAcyclic`
theory has a common reduct `c` reached in `m` and `n` firings and an accepted tier-0 proof of
length `≤ 2 * (m + n) + 4`. -/
theorem convLazy_has_tier0_proof
    {tt : TermTrie} (hclosed : ClosedProtDefs tt) (hacyc : DefAcyclic tt)
    {a b : Tm} (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hconv : ConvLazy tt a b .t) :
    let C := megalodonComp (defsOfTermTrie tt)
    ∃ (c : ETm) (m n : ℕ),
      C.Reaches m (erase a) c ∧
      C.Reaches n (erase b) c ∧
      Derivable (conversion C) [] (erase a, erase b) ∧
      ∃ (proof : List (Node (conversion C))) (root : Kid),
        check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 2 * (m + n) + 4 :=
  tier0_proof_of_betaEtaDeltaConv
    (closedDefs_of_closedProtDefs hclosed)
    (acyclicDefs_of_defAcyclic hacyc)
    (convLazy_sound_betaEtaDeltaConv hclosed hacyc hpa hpb hconv)

/-- **Refusal Soundness (No Tier-0 Proof When `ConvLazy` Refuses, `DefAcyclic`)**:
whenever `ConvLazy env.tt a b .f` on a same-typed pair (plain or generalized proposition) in a
`WellTypedEnv` + `DefAcyclic` theory, **no** accepted tier-0 proof of `(erase a, erase b)` exists. -/
theorem convLazy_false_no_tier0_proof
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (htp : SameTypedPair env ts a b)
    (href : ConvLazy env.tt a b .f) :
    ¬ ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie env.tt))))) (root : Kid),
      check [] proof root (erase a, erase b) = true := by
  intro hex
  have heqv : EqvGen (megalodonComp (defsOfTermTrie env.tt)).Step (erase a) (erase b) :=
    (check_iff_eqvGen (C := megalodonComp (defsOfTermTrie env.tt)) (erase a) (erase b)).mp hex
  have hbed : BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
    (megalodonComp_eqvGen_iff (defsOfTermTrie env.tt) (erase a) (erase b)).mp heqv
  exact convLazy_false_not_betaEtaDeltaConv henv hacyc hpa hpb htp href hbed

/-- **Exact Tier-0 Evidence Bi-Implication on Generalized Propositions (`DefAcyclic`)**:
under the exactness hypotheses of `ConvLazyDefAcyclic`, `ConvLazy env.tt a b .t` holds if and
only if there is an accepted tier-0 proof of `(erase a, erase b)` — proved via
`convLazy_total_genProp_defAcyclic` and `betaEtaDeltaConv_church_rosser`. -/
theorem convLazy_iff_tier0_proof_genProp
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    ConvLazy env.tt a b .t ↔
      ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie env.tt))))) (root : Kid),
        check [] proof root (erase a, erase b) = true := by
  constructor
  · intro hconv
    obtain ⟨_, _, _, _, _, _, proof, root, hchk, _⟩ :=
      convLazy_has_tier0_proof henv.closedProtDefs hacyc hpa hpb hconv
    exact ⟨proof, root, hchk⟩
  · intro hex
    have heqv := (check_iff_eqvGen (C := megalodonComp (defsOfTermTrie env.tt))
      (erase a) (erase b)).mp hex
    have hbed := (megalodonComp_eqvGen_iff (defsOfTermTrie env.tt) (erase a) (erase b)).mp heqv
    obtain ⟨r, hr⟩ := convLazy_total_genProp_defAcyclic henv hacyc hpa hpb hga hgb
    cases r with
    | t => exact hr
    | f =>
      exact False.elim
        (convLazy_false_not_betaEtaDeltaConv henv hacyc hpa hpb (.genProp hga hgb) hr hbed)

/-- **Exact Tier-0 Evidence Bi-Implication on Plain Typed Terms (`DefAcyclic`)**. -/
theorem convLazy_iff_tier0_proof_plain
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ConvLazy env.tt a b .t ↔
      ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie env.tt))))) (root : Kid),
        check [] proof root (erase a, erase b) = true := by
  constructor
  · intro hconv
    obtain ⟨_, _, _, _, _, _, proof, root, hchk, _⟩ :=
      convLazy_has_tier0_proof henv.closedProtDefs hacyc hpa hpb hconv
    exact ⟨proof, root, hchk⟩
  · intro hex
    have heqv := (check_iff_eqvGen (C := megalodonComp (defsOfTermTrie env.tt))
      (erase a) (erase b)).mp hex
    have hbed := (megalodonComp_eqvGen_iff (defsOfTermTrie env.tt) (erase a) (erase b)).mp heqv
    obtain ⟨r, hr⟩ := convLazy_total_plain_defAcyclic henv hacyc hpa hpb hia hib
    cases r with
    | t => exact hr
    | f =>
      exact False.elim
        (convLazy_false_not_betaEtaDeltaConv henv hacyc hpa hpb (.plain hia hib) hr hbed)

/-- **Headline Theorem (Generalized Propositions, `DefAcyclic`, with Proof-Size Bound)**:
on `tmBindClosed` generalized propositions in any `WellTypedEnv` + `DefAcyclic` theory:
1. `ConvLazy env.tt a b .t` holds iff an accepted tier-0 proof exists, and
2. whenever `ConvLazy env.tt a b .t`, there is a common reduct `c` reached in `m` and `n`
   single-position firings and an accepted tier-0 proof of length `≤ 2 * (m + n) + 4`. -/
theorem convLazy_genProp_tier0_evidence
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    let C := megalodonComp (defsOfTermTrie env.tt)
    (ConvLazy env.tt a b .t ↔
      ∃ (proof : List (Node (conversion C))) (root : Kid),
        check [] proof root (erase a, erase b) = true) ∧
    (ConvLazy env.tt a b .t →
      ∃ (c : ETm) (m n : ℕ),
        C.Reaches m (erase a) c ∧
        C.Reaches n (erase b) c ∧
        Derivable (conversion C) [] (erase a, erase b) ∧
        ∃ (proof : List (Node (conversion C))) (root : Kid),
          check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 2 * (m + n) + 4) :=
  ⟨convLazy_iff_tier0_proof_genProp henv hacyc hpa hpb hga hgb,
   convLazy_has_tier0_proof henv.closedProtDefs hacyc hpa hpb⟩

/-- **Headline Theorem (Plain Typed Terms, `DefAcyclic`, with Proof-Size Bound)**. -/
theorem convLazy_plain_tier0_evidence
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    let C := megalodonComp (defsOfTermTrie env.tt)
    (ConvLazy env.tt a b .t ↔
      ∃ (proof : List (Node (conversion C))) (root : Kid),
        check [] proof root (erase a, erase b) = true) ∧
    (ConvLazy env.tt a b .t →
      ∃ (c : ETm) (m n : ℕ),
        C.Reaches m (erase a) c ∧
        C.Reaches n (erase b) c ∧
        Derivable (conversion C) [] (erase a, erase b) ∧
        ∃ (proof : List (Node (conversion C))) (root : Kid),
          check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 2 * (m + n) + 4) :=
  ⟨convLazy_iff_tier0_proof_plain henv hacyc hpa hpb hia hib,
   convLazy_has_tier0_proof henv.closedProtDefs hacyc hpa hpb⟩

/-- Convenience corollary for `TmInferEnv` + `tmProt`. -/
theorem convLazy_inferEnv_iff_tier0_proof
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmInferEnv env d ts a ty) (hib : TmInferEnv env d ts b ty) :
    ConvLazy env.tt a b .t ↔
      ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie env.tt))))) (root : Kid),
        check [] proof root (erase a, erase b) = true :=
  convLazy_iff_tier0_proof_plain henv hacyc
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainInfer_of_inferEnv hia) (tmPlainInfer_of_inferEnv hib)

/-- Convenience corollary for `TmIsPropEnv` + `tmProt`. -/
theorem convLazy_isPropEnv_iff_tier0_proof
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmIsPropEnv env d ts a) (hib : TmIsPropEnv env d ts b) :
    ConvLazy env.tt a b .t ↔
      ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie env.tt))))) (root : Kid),
        check [] proof root (erase a, erase b) = true :=
  convLazy_iff_tier0_proof_genProp henv hacyc
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmGenProp_of_isPropEnv hia) (tmGenProp_of_isPropEnv hib)

/-! ## Section 5: Controls (Needs η, Needs Unfolding, Late Realization, Refused Pair) -/

section Controls

private def nmP : Name := .nil
private def nmQ : Name := .o .nil
private def nmF : Name := .i .nil
private def nmId : Name := .o (.o .nil)
private def nmD : Name := .i (.o .nil)

private def etaEnv : TermEnv :=
  ⟨.nil, ttPutFn .nil nmF (.param (.arr .prop .prop)) .z⟩

private theorem etaEnv_get_F : ttGetFn etaEnv.tt nmF = .param (.arr .prop .prop) := by decide

private theorem etaEnv_wellTyped : WellTypedEnv etaEnv where
  prims_closed := by intro i a h; cases i <;> simp [etaEnv, primsNthFn] at h
  params_closed := by
    intro n a h
    by_cases hF : n = nmF
    · subst hF; rw [etaEnv_get_F] at h; cases h; exact ⟨rfl, rfl⟩
    · simp [etaEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hF), ttGetFn] at h
  defs_ok := by
    intro n a b h
    by_cases hF : n = nmF
    · subst hF; rw [etaEnv_get_F] at h; cases h
    · simp [etaEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hF), ttGetFn] at h

private theorem etaEnv_defAcyclic : DefAcyclic etaEnv.tt := by
  intro n
  refine Acc.intro n fun _ ⟨_, _, h, _⟩ => ?_
  by_cases hF : n = nmF
  · subst hF; rw [etaEnv_get_F] at h; cases h
  · simp [etaEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hF), ttGetFn] at h

/-- **Control 1 (Pair that NEEDS η)**: `λ(x:prop). f x` and `f` are accepted by `ConvLazy`,
have an accepted tier-0 proof of length `≤ 6` (1 η firing at `[]`, 0 on RHS), and are provably
NOT convertible by β + δ alone. -/
theorem control_needs_eta :
    let a : Tm := .lam .prop (.app (.named nmF) (.db .z))
    let b : Tm := .named nmF
    let C := megalodonComp (defsOfTermTrie etaEnv.tt)
    ConvLazy etaEnv.tt a b .t ∧
    (∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 6) ∧
    ¬ EqvGen (fun x y => EBeta1 x y ∨ Delta1 (defsOfTermTrie etaEnv.tt) x y) (erase a) (erase b) := by
  intro a b C
  have hfire : C.fire .eta [] (erase a) = some (erase b) := by
    simp [C, megalodonComp, fireAt, fireRoot, a, b, erase, eUnshift, UNat.toNat_z]
  have hreachL : C.Reaches 1 (erase a) (erase b) := .head .eta [] hfire (.refl _)
  have hreachR : C.Reaches 0 (erase b) (erase b) := .refl _
  obtain ⟨_, proof, root, hchk, hlen⟩ := derivation_of_common_reduct hreachL hreachR
  have hia : TmPlainInfer etaEnv .nil a (.arr .prop .prop) :=
    .lam rfl (.app (.named etaEnv_get_F .param) (.db rfl))
  have hib : TmPlainInfer etaEnv .nil b (.arr .prop .prop) :=
    .named etaEnv_get_F .param
  have hcl : ConvLazy etaEnv.tt a b .t :=
    (convLazy_iff_tier0_proof_plain etaEnv_wellTyped etaEnv_defAcyclic
      (by decide) (by decide) hia hib).mpr ⟨proof, root, hchk⟩
  have hnoBD : ¬ EqvGen (fun x y => EBeta1 x y ∨ Delta1 (defsOfTermTrie etaEnv.tt) x y)
      (erase a) (erase b) := by
    have hdefsNone : ∀ n, defsOfTermTrie etaEnv.tt n = none := by
      intro n
      unfold defsOfTermTrie
      by_cases hF : n = nmF
      · subst hF; rw [etaEnv_get_F]
      · simp [etaEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hF), ttGetFn]
    intro heq
    have heq_beta : EqvGen (ParBeta mgTypeOps) (erase a) (erase b) := by
      refine EqvGen.mono (fun x y hs => ?_) _ _ heq
      rcases hs with hb | hd
      · exact eBeta1_to_eParBeta hb
      · exfalso
        have hnone : ∀ u v, ¬ Delta1 (defsOfTermTrie etaEnv.tt) u v := by
          intro u v hd'
          induction hd' with
          | unfold h => rw [hdefsNone] at h; cases h
          | appL _ ih | appR _ ih | lam _ ih | impL _ ih | impR _ ih
          | all _ ih | typeApp _ ih | typeLam _ ih | typeAll _ ih => exact ih
        exact hnone x y hd
    have hconf : Confluent (ParBeta (Atom := MgEAtom) (UnaryOp := PEmpty.{1})
        (BinOp := Unit) (BindOp := Unit) (TBindOp := Unit) mgTypeOps) :=
      confluent_of_reflDiamond (fun h1 h2 => by
        obtain ⟨c, hc1, hc2⟩ := parBeta_diamond h1 h2
        exact ⟨c, Or.inr hc1, Or.inr hc2⟩)
    obtain ⟨w, hwa, hwb⟩ := hconf.eqvGen_iff_join.mp heq_beta
    have hfix_a : ∀ z, ReflTransGen (ParBeta mgTypeOps) (erase a) z → z = erase a := by
      intro z hstar
      induction hstar with
      | refl => rfl
      | tail _ hpb ih =>
        subst ih
        cases hpb with
        | lam h1 =>
          cases h1 with
          | app hf hx => cases hf; cases hx; rfl
    have hfix_b : ∀ z, ReflTransGen (ParBeta mgTypeOps) (erase b) z → z = erase b := by
      intro z hstar
      induction hstar with
      | refl => rfl
      | tail _ hpb ih =>
        subst ih
        cases hpb; rfl
    have heqab : erase a = erase b := (hfix_a w hwa).symm.trans (hfix_b w hwb)
    cases heqab
  exact ⟨hcl, ⟨proof, root, hchk, by omega⟩, hnoBD⟩

private def unfoldEnv : TermEnv :=
  ⟨.nil,
    ttPutFn (ttPutFn .nil nmQ (.param .prop) .z)
      nmId (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (.s .z)⟩

private theorem unfoldEnv_get_Q : ttGetFn unfoldEnv.tt nmQ = .param .prop := by decide
private theorem unfoldEnv_get_Id :
    ttGetFn unfoldEnv.tt nmId = .defn (.arr .prop .prop) (.lam .prop (.db .z)) := by decide

private theorem unfoldEnv_wellTyped : WellTypedEnv unfoldEnv where
  prims_closed := by intro i a h; cases i <;> simp [unfoldEnv, primsNthFn] at h
  params_closed := by
    intro n a h
    by_cases hId : n = nmId
    · subst hId; rw [unfoldEnv_get_Id] at h; cases h
    · by_cases hQ : n = nmQ
      · subst hQ; rw [unfoldEnv_get_Q] at h; cases h; exact ⟨rfl, rfl⟩
      · simp [unfoldEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hId), ttGetFn_ttPutFn_ne _ (Ne.symm hQ), ttGetFn] at h
  defs_ok := by
    intro n a b h
    by_cases hId : n = nmId
    · subst hId; rw [unfoldEnv_get_Id] at h; cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, .lam .prop (.db .z)⟩
    · by_cases hQ : n = nmQ
      · subst hQ; rw [unfoldEnv_get_Q] at h; cases h
      · simp [unfoldEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hId), ttGetFn_ttPutFn_ne _ (Ne.symm hQ), ttGetFn] at h

private theorem unfoldEnv_defAcyclic : DefAcyclic unfoldEnv.tt := by
  intro n
  refine Acc.intro n fun _ ⟨_, _, h, hment⟩ => ?_
  by_cases hId : n = nmId
  · subst hId; rw [unfoldEnv_get_Id] at h; cases h; simp [tmMentions] at hment
  · by_cases hQ : n = nmQ
    · subst hQ; rw [unfoldEnv_get_Q] at h; cases h
    · simp [unfoldEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hId), ttGetFn_ttPutFn_ne _ (Ne.symm hQ), ttGetFn] at h

/-- **Control 2 (Pair that NEEDS Unfolding)**: `nmId nmQ` and `nmQ` (where `nmId := λx:prop. x`)
are accepted by `ConvLazy`, have an accepted tier-0 proof of length `≤ 8` (2 firings on LHS:
`.unfold` at `[.appL]` then `.beta` at `[]`, 0 on RHS), and are provably NOT βη-convertible
without unfolding (`¬ EConv`). -/
theorem control_needs_unfold :
    let a : Tm := .app (.named nmId) (.named nmQ)
    let b : Tm := .named nmQ
    let C := megalodonComp (defsOfTermTrie unfoldEnv.tt)
    ConvLazy unfoldEnv.tt a b .t ∧
    (∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 8) ∧
    ¬ EConv (erase a) (erase b) := by
  intro a b C
  have h1 : C.fire .unfold [.appL] (erase a) = some (.app (.lam (.db 0)) (ETm.named nmQ)) := by
    simp [C, megalodonComp, fireAt, fireRoot, a, erase, defsOfTermTrie, unfoldEnv_get_Id, UNat.toNat_z]
  have h2 : C.fire .beta [] (.app (.lam (.db 0)) (ETm.named nmQ)) = some (erase b) := by
    simp [C, megalodonComp, fireAt, fireRoot, b, erase, einst, pinst]
  have hreachL : C.Reaches 2 (erase a) (erase b) :=
    .head .unfold [.appL] h1 (.head .beta [] h2 (.refl _))
  have hreachR : C.Reaches 0 (erase b) (erase b) := .refl _
  obtain ⟨_, proof, root, hchk, hlen⟩ := derivation_of_common_reduct hreachL hreachR
  have hia : TmPlainInfer unfoldEnv .nil a .prop :=
    .app (.named unfoldEnv_get_Id .defn) (.named unfoldEnv_get_Q .param)
  have hib : TmPlainInfer unfoldEnv .nil b .prop :=
    .named unfoldEnv_get_Q .param
  have hcl : ConvLazy unfoldEnv.tt a b .t :=
    (convLazy_iff_tier0_proof_plain unfoldEnv_wellTyped unfoldEnv_defAcyclic
      (by decide) (by decide) hia hib).mpr ⟨proof, root, hchk⟩
  have hnoEConv : ¬ EConv (erase a) (erase b) := by
    intro hec
    have hna : IsENormal (erase a) := by
      intro v hs
      rcases hs with hpb | heta
      · cases hpb with | app hf hx => cases hf; cases hx; rfl
      · cases heta with | appL hf => cases hf | appR hx => cases hx
    have hnb : IsENormal (erase b) := by
      intro v hs
      rcases hs with hpb | heta
      · cases hpb; rfl
      · cases heta
    have heq := eConv_normal_eq hec hna hnb
    cases heq
  exact ⟨hcl, ⟨proof, root, hchk, by omega⟩, hnoEConv⟩

private def lateEnv : TermEnv :=
  ⟨.nil,
    ttPutFn
      (ttPutFn
        (ttPutFn .nil nmQ (.param .prop) .z)
        nmD (.defn (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z)))) (.s .z))
      nmP (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (.s (.s .z))⟩

private theorem lateEnv_get_Q : ttGetFn lateEnv.tt nmQ = .param .prop := by decide
private theorem lateEnv_get_D :
    ttGetFn lateEnv.tt nmD = .defn (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z))) := by
  decide
private theorem lateEnv_get_P :
    ttGetFn lateEnv.tt nmP = .defn (.arr .prop .prop) (.lam .prop (.db .z)) := by decide

private theorem lateEnv_get_other {n : Name} (hQ : n ≠ nmQ) (hD : n ≠ nmD) (hP : n ≠ nmP) :
    ttGetFn lateEnv.tt n = .absent := by
  simp only [lateEnv, ttGetFn_ttPutFn_ne _ hP.symm, ttGetFn_ttPutFn_ne _ hD.symm,
    ttGetFn_ttPutFn_ne _ hQ.symm, ttGetFn]

private theorem lateEnv_wellTyped : WellTypedEnv lateEnv where
  prims_closed := by intro i a h; cases i <;> simp [lateEnv, primsNthFn] at h
  params_closed := by
    intro n a h
    by_cases hQ : n = nmQ
    · subst hQ; rw [lateEnv_get_Q] at h; cases h; exact ⟨rfl, rfl⟩
    · by_cases hD : n = nmD
      · subst hD; rw [lateEnv_get_D] at h; cases h
      · by_cases hP : n = nmP
        · subst hP; rw [lateEnv_get_P] at h; cases h
        · rw [lateEnv_get_other hQ hD hP] at h; cases h
  defs_ok := by
    intro n a b h
    by_cases hP : n = nmP
    · subst hP; rw [lateEnv_get_P] at h; cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, .lam .prop (.db .z)⟩
    · by_cases hD : n = nmD
      · subst hD; rw [lateEnv_get_D] at h; cases h
        exact ⟨rfl, rfl, rfl, rfl, rfl,
          .lam .prop (.app (.named (ttGet_iff.mpr lateEnv_get_P.symm) .defn) (.db .z))⟩
      · by_cases hQ : n = nmQ
        · subst hQ; rw [lateEnv_get_Q] at h; cases h
        · rw [lateEnv_get_other hQ hD hP] at h; cases h

private theorem lateEnv_defAcyclic : DefAcyclic lateEnv.tt := by
  have haccP : Acc (DefDepends lateEnv.tt) nmP :=
    Acc.intro nmP fun _ ⟨_, _, hget, hment⟩ => by
      rw [lateEnv_get_P] at hget; cases hget; simp [tmMentions] at hment
  have haccD : Acc (DefDepends lateEnv.tt) nmD :=
    Acc.intro nmD fun m ⟨_, _, hget, hment⟩ => by
      rw [lateEnv_get_D] at hget; cases hget
      simp only [tmMentions, Bool.or_false, beq_iff_eq] at hment
      subst hment; exact haccP
  intro n
  by_cases hP : n = nmP
  · subst hP; exact haccP
  · by_cases hD : n = nmD
    · subst hD; exact haccD
    · refine Acc.intro n fun _ ⟨_, _, hget, _⟩ => ?_
      by_cases hQ : n = nmQ
      · subst hQ; rw [lateEnv_get_Q] at hget; cases hget
      · rw [lateEnv_get_other hQ hD hP] at hget; cases hget

/-- **Control 3 (Late-Realized Parameter — Breaks `RankedAcyclic`, Has Accepted Tier-0 Proof)**:
`nmD nmQ ≡ nmQ` in `lateEnv` (where `nmP` is realized at rank `2 > 1`) is accepted by `ConvLazy`
and has an accepted tier-0 proof of length `≤ 12` (4 firings on LHS, 0 on RHS). -/
theorem control_late_realized_param_tier0_proof :
    let a : Tm := .app (.named nmD) (.named nmQ)
    let b : Tm := .named nmQ
    let C := megalodonComp (defsOfTermTrie lateEnv.tt)
    ¬ RankedAcyclic lateEnv.tt ∧
    ConvLazy lateEnv.tt a b .t ∧
    ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 12 := by
  intro a b C
  have hnotRanked : ¬ RankedAcyclic lateEnv.tt := by
    intro hrk
    have hgetD : ttGetRankedFn lateEnv.tt nmD =
        .defn (.s .z) (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z))) := by decide
    have hgetP : ttGetRankedFn lateEnv.tt nmP =
        .defn (.s (.s .z)) (.arr .prop .prop) (.lam .prop (.db .z)) := by decide
    have hlt := (hrk nmD (.s .z) (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z))) hgetD).1
      (.s (.s .z)) (.arr .prop .prop) (.lam .prop (.db .z)) hgetP
    simp [UNat.toNat] at hlt
  have h1 : C.fire .unfold [.appL] (erase a) =
      some (.app (.lam (.app (ETm.named nmP) (.db 0))) (ETm.named nmQ)) := by
    simp [C, megalodonComp, fireAt, fireRoot, a, erase, defsOfTermTrie, lateEnv_get_D, UNat.toNat_z]
  have h2 : C.fire .beta [] (.app (.lam (.app (ETm.named nmP) (.db 0))) (ETm.named nmQ)) =
      some (.app (ETm.named nmP) (ETm.named nmQ)) := by
    simp [C, megalodonComp, fireAt, fireRoot, einst, pinst]
  have h3 : C.fire .unfold [.appL] (.app (ETm.named nmP) (ETm.named nmQ)) =
      some (.app (.lam (.db 0)) (ETm.named nmQ)) := by
    simp [C, megalodonComp, fireAt, fireRoot, defsOfTermTrie, lateEnv_get_P, erase, UNat.toNat_z]
  have h4 : C.fire .beta [] (.app (.lam (.db 0)) (ETm.named nmQ)) = some (erase b) := by
    simp [C, megalodonComp, fireAt, fireRoot, b, erase, einst, pinst]
  have hreachL : C.Reaches 4 (erase a) (erase b) :=
    .head .unfold [.appL] h1 (.head .beta [] h2 (.head .unfold [.appL] h3 (.head .beta [] h4 (.refl _))))
  obtain ⟨_, proof, root, hchk, hlen⟩ := derivation_of_common_reduct hreachL (.refl _)
  have hia : TmPlainInfer lateEnv .nil a .prop :=
    .app (.named lateEnv_get_D .defn) (.named lateEnv_get_Q .param)
  have hib : TmPlainInfer lateEnv .nil b .prop := .named lateEnv_get_Q .param
  have hcl : ConvLazy lateEnv.tt a b .t :=
    (convLazy_iff_tier0_proof_plain lateEnv_wellTyped lateEnv_defAcyclic
      (by decide) (by decide) hia hib).mpr ⟨proof, root, hchk⟩
  exact ⟨hnotRanked, hcl, proof, root, hchk, by omega⟩

private def twoParamEnv : TermEnv :=
  ⟨.nil, ttPutFn (ttPutFn .nil nmP (.param .prop) .z) nmQ (.param .prop) (.s .z)⟩

private theorem twoParamEnv_get_P : ttGetFn twoParamEnv.tt nmP = .param .prop := by decide
private theorem twoParamEnv_get_Q : ttGetFn twoParamEnv.tt nmQ = .param .prop := by decide

private theorem twoParamEnv_wellTyped : WellTypedEnv twoParamEnv where
  prims_closed := by intro i a h; cases i <;> simp [twoParamEnv, primsNthFn] at h
  params_closed := by
    intro n a h
    by_cases hQ : n = nmQ
    · subst hQ; rw [twoParamEnv_get_Q] at h; cases h; exact ⟨rfl, rfl⟩
    · by_cases hP : n = nmP
      · subst hP; rw [twoParamEnv_get_P] at h; cases h; exact ⟨rfl, rfl⟩
      · simp [twoParamEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hQ), ttGetFn_ttPutFn_ne _ (Ne.symm hP), ttGetFn] at h
  defs_ok := by
    intro n a b h
    by_cases hQ : n = nmQ
    · subst hQ; rw [twoParamEnv_get_Q] at h; cases h
    · by_cases hP : n = nmP
      · subst hP; rw [twoParamEnv_get_P] at h; cases h
      · simp [twoParamEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hQ), ttGetFn_ttPutFn_ne _ (Ne.symm hP), ttGetFn] at h

private theorem twoParamEnv_defAcyclic : DefAcyclic twoParamEnv.tt := by
  intro n
  refine Acc.intro n fun _ ⟨_, _, h, _⟩ => ?_
  by_cases hQ : n = nmQ
  · subst hQ; rw [twoParamEnv_get_Q] at h; cases h
  · by_cases hP : n = nmP
    · subst hP; rw [twoParamEnv_get_P] at h; cases h
    · simp [twoParamEnv, ttGetFn_ttPutFn_ne _ (Ne.symm hQ), ttGetFn_ttPutFn_ne _ (Ne.symm hP), ttGetFn] at h

/-- **Control 4 (Refused Pair with NO Tier-0 Proof)**: distinct parameters `nmP` and `nmQ` are
refused by `ConvLazy` (`bool.f`), and provably have **no** accepted tier-0 proof. -/
theorem control_refused_no_tier0_proof :
    let a : Tm := .named nmP
    let b : Tm := .named nmQ
    let C := megalodonComp (defsOfTermTrie twoParamEnv.tt)
    ConvLazy twoParamEnv.tt a b .f ∧
    ¬ ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root (erase a, erase b) = true := by
  intro a b C
  have hcl : ConvLazy twoParamEnv.tt a b .f := by
    refine .mk (tmEq_iff.mpr (by decide)) (.ne (.mk .named) (.mk .named) .named .named ?_)
    refine .neuNeu (.mk (tmEq_iff.mpr (by decide)) (.f (ia := .param .prop) (ib := .param .prop) ?_ ?_ .pp))
    · exact .named (ttGetRanked_iff.mpr (by decide))
    · exact .named (ttGetRanked_iff.mpr (by decide))
  have hia : TmPlainInfer twoParamEnv .nil a .prop := .named twoParamEnv_get_P .param
  have hib : TmPlainInfer twoParamEnv .nil b .prop := .named twoParamEnv_get_Q .param
  have hno := convLazy_false_no_tier0_proof twoParamEnv_wellTyped twoParamEnv_defAcyclic
    (by decide) (by decide) (.plain hia hib) hcl
  exact ⟨hcl, hno⟩

end Controls

/-! ## Section 6: Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms tpUnshift_eq_some_iff
#print axioms eUnshift_eq_some_iff
#print axioms etUnshift_eq_some_iff
#print axioms megalodonComp_step_iff
#print axioms megalodonComp_step_imp_eStep_or_delta1
#print axioms eStep_strictly_coarser_than_single_step
#print axioms eBeta1_to_eParBeta
#print axioms eParBeta_to_reflTransGen_eBeta1
#print axioms megalodonComp_reflTransGen_iff
#print axioms megalodonComp_eqvGen_iff
#print axioms megalodonComp_confluent
#print axioms tier0_proof_of_betaEtaDeltaConv
#print axioms convLazy_has_tier0_proof
#print axioms convLazy_false_no_tier0_proof
#print axioms convLazy_iff_tier0_proof_genProp
#print axioms convLazy_iff_tier0_proof_plain
#print axioms convLazy_genProp_tier0_evidence
#print axioms convLazy_plain_tier0_evidence
#print axioms convLazy_inferEnv_iff_tier0_proof
#print axioms convLazy_isPropEnv_iff_tier0_proof
#print axioms control_needs_eta
#print axioms control_needs_unfold
#print axioms control_late_realized_param_tier0_proof
#print axioms control_refused_no_tier0_proof

end Mettapedia.Languages.Megalodon.ConversionEvidence
