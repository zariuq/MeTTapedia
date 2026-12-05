import Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness

/-!
# Soundness of Theory Admission (`MegalodonKernel.module`) and Closed Headline Theorems

This module models the indexed theory-admission rules of
`Mettapedia/metta/gslt/module/MegalodonKernel.module` (lines 1146–1164) and derives the
three kernel invariants (`WellTypedEnv`, `WellFormedKnowns`, `RankedAcyclic`) directly from
reachability from an empty theory with closed primitives (`PrimsClosed`):

1. **Indexed admission rules over the erased `KnownTrie` (`IdxThy`, `ThyAdmitStep`, `ReachableThy`)**:
   - Models `thy.select-param`, `thy.select-known`, `thy.admit-param`, `thy.admit-def`
     (fresh definitions), `thy.admit-axiom`, `thy.admit-hole`, `thy.fill-hole`, and
     `thy.admit-thm` over the erased `KnownTrie` (without `KnownAuth` marks, `Deps` sets,
     or `FILL-HOLE-IDX`'s `ns.has(hs, n) ~> bool.f` anti-circularity guard; see
     `KernelExactAdmission.lean` and `KernelSemanticSoundness.lean` for the exact
     `KnownTrie` metadata, dependency resolution, `FILL-HOLE-IDX` guard, and fixed
     acyclic realization).
   - Proves `tpPoly_iff` (`TpPoly` ↔ `tpFtv ≤ d ∧ tpPolyShape`), `tmInferEnv_fv_ftv`
     (well-typed closed terms have `tmFv = 0 ∧ tmFtv = 0`), `tmInferEnv_no_absent`
     (well-typed terms cannot mention absent names), and fresh-extension monotonicity
     (`tmInferEnv_mono_tt`, `tmIsPropEnv_mono_tt`).
2. **Invariant preservation & closed soundness theorems**:
   - `reachableThy_invariants`: every `T` reachable from `IdxThy.empty ps rs` (with
     `PrimsClosed ps`) satisfies `WellTypedEnv T.te`, `WellFormedKnowns T.te T.kt`,
     `RankedAcyclic T.te.tt`, and `RanksLt T.te.tt T.nseq`.
   - Closed versions of the headline kernel and relative-hole soundness theorems
     (`reachable_thmCheckLazy_refines_thmCheck`, `reachable_relative_derivation_sound`)
     with **zero** undischarged `WellTypedEnv`, `WellFormedKnowns`, or `RankedAcyclic`
     premises.
3. **Formal kernel finding on `ADMIT-DEF-REALIZE-IDX` (`MegalodonKernel.module` line 1157)**:
   - Models `ADMIT-DEF-REALIZE-IDX` verbatim (syntactic `tm.mentions(n, b) ~> bool.f` and
     re-ranking at `nseq`).
   - Proves two concrete negative theorems:
     * `admitDefRealize_breaks_rankedAcyclic`: even an acyclic realization (`param X`,
       `def D := X`, `realize X := Y`) breaks `RankedAcyclic` under admission-order ranks.
     * `admitDefRealize_proves_false_no_axioms`: a 3-step sequence (`param X : prop`,
       `def D : prop := X`, `realize X : prop := D -> False`) satisfies every premise of
       `ADMIT-DEF-REALIZE-IDX` (with `tmMentions X (D -> False) = false`), and
       `ThmCheckLazy` accepts the closed proof `(fun h:X => h h) (fun h:D => h h)` of
       `False = forall p:prop, p` with empty `KnownTrie` (zero axioms).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness

/-! ## Section 1: Indexed Theory State, Selection Tries, and `TpPoly` -/

/-- Cons-list of profile-reserved names (`Names`, `MegalodonKernel.module` lines 81–83). -/
inductive Names
  | nil
  | cons (n : Name) (rest : Names)
  deriving DecidableEq, Repr

/-- Functional mirror of `names.has`. -/
def namesHasFn : Names → Name → Bool
  | .nil, _ => false
  | .cons m rest, n => (n == m) || namesHasFn rest n

/-- Functional mirror of `st.get` (`MegalodonKernel.module` lines 915–918). -/
def stGetFn : SelTrie → Name → SelEntry
  | .nil, _ => .absent
  | .node e _ _, .nil => e
  | .node _ l _, .o n => stGetFn l n
  | .node _ _ r, .i n => stGetFn r n

/-- Functional mirror of `st.put` (`MegalodonKernel.module` lines 919–924). -/
def stPutFn : SelTrie → Name → SelEntry → SelTrie
  | .nil, .nil, e => .node e .nil .nil
  | .nil, .o n, e => .node .absent (stPutFn .nil n e) .nil
  | .nil, .i n, e => .node .absent .nil (stPutFn .nil n e)
  | .node _ l r, .nil, e => .node e l r
  | .node old l r, .o n, e => .node old (stPutFn l n e) r
  | .node old l r, .i n, e => .node old l (stPutFn r n e)

/-- Prefix-polymorphic type formation `tp.poly` (`MegalodonKernel.module` lines 398–402). -/
inductive TpPoly : UNat → Tp → MBool → Prop
  | all {d : UNat} {a : Tp} {r : MBool} :
      TpPoly (.s d) a r → TpPoly d (.all a) r
  | var {d i : UNat} {r : MBool} :
      TpPlain d (.var i) r → TpPoly d (.var i) r
  | prop {d : UNat} :
      TpPoly d .prop .t
  | base {d i : UNat} :
      TpPoly d (.base i) .t
  | arr {d : UNat} {a b : Tp} {r : MBool} :
      TpPlain d (.arr a b) r → TpPoly d (.arr a b) r

/-- Indexed theory state `thy.idx` (`MegalodonKernel.module` line 259). -/
structure IdxThy where
  te : TermEnv
  rs : Names
  nseq : UNat
  kt : KnownTrie
  sp : SelTrie
  sk : SelTrie
  deriving DecidableEq, Repr

/-- Initial empty indexed theory for primitive table `ps` and reserved names `rs`. -/
def IdxThy.empty (ps : Prims) (rs : Names) : IdxThy :=
  { te := { ps := ps, tt := .nil }
    rs := rs
    nseq := .z
    kt := .nil
    sp := .nil
    sk := .nil }

/-- Primitive-table well-formedness: every profile primitive has a closed prefix-polymorphic type. -/
def PrimsClosed (ps : Prims) : Prop :=
  ∀ i a, primsNthFn ps i = .some a → tpFtv a = 0 ∧ tpPolyShape a = true

theorem primsClosed_nil : PrimsClosed .nil := fun i _ h => by
  cases i <;> simp [primsNthFn] at h

/-- `thy.fresh-term` (`FRESH-TERM-IDX`, line 1149): neither reserved nor present in `tt`. -/
def FreshTermIdx (T : IdxThy) (n : Name) : Prop :=
  namesHasFn T.rs n = false ∧ ttGetFn T.te.tt n = .absent

/-- `thy.fresh-known` (`FRESH-KNOWN-IDX`, line 1150): neither reserved nor present in `kt`. -/
def FreshKnownIdx (T : IdxThy) (n : Name) : Prop :=
  namesHasFn T.rs n = false ∧ ktGetFn T.kt n = .absent

/-- Every definition currently in `tt` has admission rank strictly less than `nseq`. -/
def RanksLt (tt : TermTrie) (nseq : UNat) : Prop :=
  ∀ k rk a b, ttGetRankedFn tt k = .defn rk a b → rk.toNat < nseq.toNat

/-! ## Section 2: Exact Indexed Admission Transition System -/

/-- One accepted indexed theory step from `MegalodonKernel.module` lines 1151–1161
(all non-realizing admission rules: selection, parameter, fresh definition, axiom,
hole, hole fill, and theorem).

The separate realization rule `ADMIT-DEF-REALIZE-IDX` (line 1157) is modeled explicitly in
Section 5, where we prove it violates `RankedAcyclic` and admits a closed proof of `False`
with zero axioms. -/
inductive ThyAdmitStep : IdxThy → IdxThy → Prop
  | selectParamNew {T : IdxThy} {n : Name} {a : Tp} :
      TpPoly .z a .t →
      stGetFn T.sp n = .absent →
      ThyAdmitStep T { T with sp := stPutFn T.sp n (.param a) }
  | selectParamSame {T : IdxThy} {n : Name} {a : Tp} :
      TpPoly .z a .t →
      stGetFn T.sp n = .param a →
      ThyAdmitStep T T
  | selectKnownNew {T : IdxThy} {n : Name} {p : Tm} :
      stGetFn T.sk n = .absent →
      ThyAdmitStep T { T with sk := stPutFn T.sk n (.known p) }
  | selectKnownSame {T : IdxThy} {n : Name} {p : Tm} :
      stGetFn T.sk n = .known p →
      ThyAdmitStep T T
  | admitParam {T : IdxThy} {n : Name} {a : Tp} :
      FreshTermIdx T n →
      TpPoly .z a .t →
      stGetFn T.sp n = .param a →
      ThyAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.param a) T.nseq }
          nseq := .s T.nseq }
  | admitDef {T : IdxThy} {n : Name} {a : Tp} {b : Tm} :
      FreshTermIdx T n →
      TpPoly .z a .t →
      tmProt b = true →
      TmNf b b →
      TmInferEnv T.te .z .nil b a →
      ThyAdmitStep T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.defn a b) T.nseq }
          nseq := .s T.nseq }
  | admitAxiom {T : IdxThy} {n : Name} {p : Tm} :
      FreshKnownIdx T n →
      tmProt p = true →
      TmIsPropEnv T.te .z .nil p →
      stGetFn T.sk n = .known p →
      ThyAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutFn T.kt n (.known p) }
  | admitHole {T : IdxThy} {n : Name} {p : Tm} :
      FreshKnownIdx T n →
      tmProt p = true →
      TmIsPropEnv T.te .z .nil p →
      ThyAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutFn T.kt n (.known p) }
  | fillHole {T : IdxThy} {n : Name} {p : Tm} {e : Pf} :
      ktGetFn T.kt n = .known p →
      ThmCheckLazy T.te T.kt p e →
      ThyAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutFn T.kt n (.known p) }
  | admitThm {T : IdxThy} {n : Name} {p : Tm} {e : Pf} :
      FreshKnownIdx T n →
      ThmCheckLazy T.te T.kt p e →
      ThyAdmitStep T
        { T with
          nseq := .s T.nseq
          kt := ktPutFn T.kt n (.known p) }

/-- Multi-step reachability from `IdxThy.empty ps rs` by accepted admissions. -/
inductive ReachableThy (ps : Prims) (rs : Names) : IdxThy → Prop
  | empty : ReachableThy ps rs (IdxThy.empty ps rs)
  | step {T₁ T₂ : IdxThy} :
      ReachableThy ps rs T₁ → ThyAdmitStep T₁ T₂ → ReachableThy ps rs T₂

/-! ## Section 3: Formation, Closure, Freshness, and Monotonicity Lemmas -/

theorem tpFtv_le_of_tpPlain {d : Nat} {a : Tp} (h : tpPlain d a = true) :
    tpFtv a ≤ d := by
  induction a with
  | var i =>
    simp only [tpPlain, decide_eq_true_eq] at h
    simp only [tpFtv]
    omega
  | prop | base _ => simp [tpFtv]
  | arr x y ihx ihy =>
    simp only [tpPlain, Bool.and_eq_true] at h
    simp only [tpFtv]
    exact Nat.max_le.mpr ⟨ihx h.1, ihy h.2⟩
  | all _ => simp [tpPlain] at h

theorem tpFtv_le_of_TpPlain {d : UNat} {a : Tp} (h : TpPlain d a .t) :
    tpFtv a ≤ d.toNat := by
  have hbool : tpPlain d.toNat a = true := by
    have hiff := tpPlain_iff.mp h
    cases hp : tpPlain d.toNat a
    · simp [hp] at hiff
    · rfl
  exact tpFtv_le_of_tpPlain hbool

theorem tpPoly_sound {d : UNat} {a : Tp} (h : TpPoly d a .t) :
    tpFtv a ≤ d.toNat ∧ tpPolyShape a = true := by
  generalize hr : MBool.t = r at h
  induction h with
  | all _ ih =>
    rcases ih hr with ⟨hftv, hshape⟩
    simp only [UNat.toNat] at hftv
    exact ⟨by simp only [tpFtv]; omega, hshape⟩
  | var hp =>
    subst hr
    exact ⟨tpFtv_le_of_TpPlain hp, tpPolyShape_of_plainShape (tpPlainShape_of_TpPlain hp)⟩
  | prop => exact ⟨Nat.zero_le _, rfl⟩
  | base => exact ⟨Nat.zero_le _, rfl⟩
  | arr hp =>
    subst hr
    exact ⟨tpFtv_le_of_TpPlain hp, tpPolyShape_of_plainShape (tpPlainShape_of_TpPlain hp)⟩

theorem tpPoly_zero_sound {a : Tp} (h : TpPoly .z a .t) :
    tpFtv a = 0 ∧ tpPolyShape a = true := by
  have ⟨hftv, hshape⟩ := tpPoly_sound h
  exact ⟨Nat.eq_zero_of_le_zero hftv, hshape⟩

theorem tpsLenFn_tshift (c k : Nat) (ts : TpList) :
    tpsLenFn (tpsTShiftFn c k ts) = tpsLenFn ts := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [tpsTShiftFn, tpsLenFn, ih]

theorem tpsLenFn_shift1 (ts : TpList) :
    tpsLenFn (tpsShift1Fn ts) = tpsLenFn ts :=
  tpsLenFn_tshift 0 1 ts

theorem lt_tpsLenFn_of_tpsNth {ts : TpList} {i : UNat} {a : Tp} (h : TpsNth ts i a) :
    i.toNat < tpsLenFn ts := by
  induction h with
  | z => simp [UNat.toNat, tpsLenFn]
  | s _ ih => simp only [UNat.toNat, tpsLenFn]; omega

/-- Well-typed terms are closed in free term variables beyond `tpsLenFn ts` and in free
type variables beyond `d.toNat`. -/
theorem tmInferEnv_fv_ftv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {a : Tp}
    (h : TmInferEnv env d ts m a) :
    tmFv m ≤ tpsLenFn ts ∧ tmFtv m ≤ d.toNat := by
  induction h with
  | db hnth =>
    have hlt := lt_tpsLenFn_of_tpsNth hnth
    exact ⟨by simp only [tmFv]; omega, Nat.zero_le _⟩
  | prim _ | named _ _ =>
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | app _ _ ihf ihx =>
    exact ⟨Nat.max_le.mpr ⟨ihf.1, ihx.1⟩, Nat.max_le.mpr ⟨ihf.2, ihx.2⟩⟩
  | typeApp hp _ _ ihf =>
    exact ⟨ihf.1, Nat.max_le.mpr ⟨ihf.2, tpFtv_le_of_TpPlain hp⟩⟩
  | lam hp _ ihm =>
    have hfv : tmFv _ ≤ tpsLenFn _ + 1 := ihm.1
    exact ⟨by simp only [tmFv]; omega, Nat.max_le.mpr ⟨tpFtv_le_of_TpPlain hp, ihm.2⟩⟩
  | typeLam hsh _ ihm =>
    rw [tpsShift1_iff.mp hsh, tpsLenFn_shift1] at ihm
    have hftv : tmFtv _ ≤ _ + 1 := ihm.2
    exact ⟨ihm.1, by simp only [tmFtv]; omega⟩
  | imp _ _ ihp ihq =>
    exact ⟨Nat.max_le.mpr ⟨ihp.1, ihq.1⟩, Nat.max_le.mpr ⟨ihp.2, ihq.2⟩⟩
  | all hp _ ihm =>
    have hfv : tmFv _ ≤ tpsLenFn _ + 1 := ihm.1
    exact ⟨by simp only [tmFv]; omega, Nat.max_le.mpr ⟨tpFtv_le_of_TpPlain hp, ihm.2⟩⟩

theorem tmInferEnv_closed_empty {env : TermEnv} {m : Tm} {a : Tp}
    (h : TmInferEnv env .z .nil m a) :
    tmFv m = 0 ∧ tmFtv m = 0 := by
  have ⟨hfv, hftv⟩ := tmInferEnv_fv_ftv h
  exact ⟨Nat.eq_zero_of_le_zero hfv, Nat.eq_zero_of_le_zero hftv⟩

/-- A well-typed term in `env` cannot mention any name absent from `env.tt`. -/
theorem tmInferEnv_no_absent {ps : Prims} {tt : TermTrie} {d : UNat} {ts : TpList}
    {m : Tm} {a : Tp} {n : Name}
    (h : TmInferEnv ⟨ps, tt⟩ d ts m a) (habs : ttGetFn tt n = .absent) :
    tmMentions n m = false := by
  generalize henv : TermEnv.mk ps tt = env at h
  induction h with
  | db _ | prim _ => rfl
  | @named ps' tt' _ _ k e _ hg hi =>
    cases henv
    simp only [tmMentions, beq_eq_false_iff_ne]
    intro heq
    subst heq
    have hget := ttGet_iff.mp hg
    rw [habs] at hget
    subst hget
    cases hi
  | app _ _ ihf ihx =>
    simp [tmMentions, ihf henv, ihx henv]
  | typeApp _ _ _ ihf => exact ihf henv
  | lam _ _ ihm => exact ihm henv
  | typeLam _ _ ihm => exact ihm henv
  | imp _ _ ihp ihq =>
    simp [tmMentions, ihp henv, ihq henv]
  | all _ _ ihm => exact ihm henv

/-- Monotonicity of `TmInferEnv` under any extension of `tt` that preserves all non-absent entries. -/
theorem tmInferEnv_mono_tt {ps : Prims} {tt₁ tt₂ : TermTrie}
    (hsub : ∀ k e, ttGetFn tt₁ k = e → e ≠ .absent → ttGetFn tt₂ k = e)
    {d : UNat} {ts : TpList} {m : Tm} {a : Tp}
    (h : TmInferEnv ⟨ps, tt₁⟩ d ts m a) :
    TmInferEnv ⟨ps, tt₂⟩ d ts m a := by
  generalize henv : TermEnv.mk ps tt₁ = env at h
  induction h with
  | db hnth => exact .db hnth
  | prim hp => cases henv; exact .prim hp
  | @named ps' tt' _ _ k e _ hg hi =>
    cases henv
    have hget : ttGetFn tt₁ k = e := (ttGet_iff.mp hg).symm
    have hne : e ≠ .absent := by cases hi <;> simp
    exact .named (ttGet_iff.mpr (hsub k e hget hne).symm) hi
  | app _ _ ihf ihx => exact .app (ihf henv) (ihx henv)
  | typeApp hp _ hinst ihf => exact .typeApp hp (ihf henv) hinst
  | lam hp _ ihm => exact .lam hp (ihm henv)
  | typeLam hsh _ ihm => exact .typeLam hsh (ihm henv)
  | imp _ _ ihp ihq => exact .imp (ihp henv) (ihq henv)
  | all hp _ ihm => exact .all hp (ihm henv)

/-- Monotonicity of `TmIsPropEnv` under any extension of `tt` that preserves all non-absent entries. -/
theorem tmIsPropEnv_mono_tt {ps : Prims} {tt₁ tt₂ : TermTrie}
    (hsub : ∀ k e, ttGetFn tt₁ k = e → e ≠ .absent → ttGetFn tt₂ k = e)
    {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropEnv ⟨ps, tt₁⟩ d ts m) :
    TmIsPropEnv ⟨ps, tt₂⟩ d ts m := by
  induction h with
  | typeAll _ ih => exact .typeAll ih
  | db hi => exact .db (tmInferEnv_mono_tt hsub hi)
  | named hi => exact .named (tmInferEnv_mono_tt hsub hi)
  | prim hi => exact .prim (tmInferEnv_mono_tt hsub hi)
  | app hi => exact .app (tmInferEnv_mono_tt hsub hi)
  | lam hi => exact .lam (tmInferEnv_mono_tt hsub hi)
  | imp hi => exact .imp (tmInferEnv_mono_tt hsub hi)
  | all hi => exact .all (tmInferEnv_mono_tt hsub hi)
  | typeApp hi => exact .typeApp (tmInferEnv_mono_tt hsub hi)
  | typeLam hi => exact .typeLam (tmInferEnv_mono_tt hsub hi)

/-- Putting a fresh name into `TermTrie` preserves every existing non-absent entry. -/
theorem ttPutFn_fresh_mono {tt : TermTrie} {n : Name} {e₀ : TermEntry} {rk : UNat}
    (hfresh : ttGetFn tt n = .absent) :
    ∀ k e, ttGetFn tt k = e → e ≠ .absent → ttGetFn (ttPutFn tt n e₀ rk) k = e := by
  intro k e hget hne
  by_cases hkn : k = n
  · subst hkn
    rw [hfresh] at hget
    exact absurd hget.symm hne
  · rw [ttGetFn_ttPutFn_ne tt (Ne.symm hkn)]
    exact hget

/-- If every definition in `tt` has rank `< bound`, every term satisfies `tmDefRankLt tt bound`. -/
theorem tmDefRankLt_of_ranksLt {tt : TermTrie} {bound : UNat}
    (hr : RanksLt tt bound) (m : Tm) :
    tmDefRankLt tt bound.toNat m := by
  induction m with
  | db _ | prim _ => trivial
  | named n => exact fun rk a b hget => hr n rk a b hget
  | app _ _ ihf ihx => exact ⟨ihf, ihx⟩
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih => exact ih
  | imp _ _ ihp ihq => exact ⟨ihp, ihq⟩

/-! ## Section 4: Reachable Theory Invariants & Closed Headline Soundness Theorems -/

/-- Complete inductive invariant maintained across all fresh indexed admissions:
`WellTypedEnv`, `WellFormedKnowns`, `RankedAcyclic`, and strict rank upper bound `RanksLt`. -/
structure TheoryInvariants (T : IdxThy) : Prop where
  wellTyped : WellTypedEnv T.te
  knownsWF : WellFormedKnowns T.te T.kt
  acyclic : RankedAcyclic T.te.tt
  ranksLt : RanksLt T.te.tt T.nseq

theorem empty_invariants {ps : Prims} {rs : Names} (hprims : PrimsClosed ps) :
    TheoryInvariants (IdxThy.empty ps rs) where
  wellTyped :=
    { prims_closed := hprims
      params_closed := fun _ _ h => by simp [IdxThy.empty, ttGetFn] at h
      defs_ok := fun _ _ _ h => by simp [IdxThy.empty, ttGetFn] at h }
  knownsWF := fun _ _ h => by simp [IdxThy.empty, ktGetFn] at h
  acyclic := fun _ _ _ _ h => by simp [IdxThy.empty, ttGetRankedFn] at h
  ranksLt := fun _ _ _ _ h => by simp [IdxThy.empty, ttGetRankedFn] at h

/-- Every accepted `ThyAdmitStep` preserves `TheoryInvariants`. -/
theorem thyAdmitStep_preserves_invariants {T₁ T₂ : IdxThy}
    (hinv : TheoryInvariants T₁) (hstep : ThyAdmitStep T₁ T₂) :
    TheoryInvariants T₂ := by
  cases hstep with
  | selectParamNew _ _ | selectParamSame _ _ | selectKnownNew _ | selectKnownSame _ =>
    exact ⟨hinv.wellTyped, hinv.knownsWF, hinv.acyclic, hinv.ranksLt⟩
  | @admitParam n a hfresh hpoly _ =>
    have habs : ttGetFn T₁.te.tt n = .absent := hfresh.2
    have hmono := ttPutFn_fresh_mono (e₀ := .param a) (rk := T₁.nseq) habs
    have ⟨hftv, hshape⟩ := tpPoly_zero_sound hpoly
    refine
      { wellTyped :=
          { prims_closed := hinv.wellTyped.prims_closed
            params_closed := fun k a' hg => by
              by_cases hkn : k = n
              · subst hkn
                rw [ttGetFn_ttPutFn_eq] at hg
                cases hg
                exact ⟨hftv, hshape⟩
              · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hkn)] at hg
                exact hinv.wellTyped.params_closed k a' hg
            defs_ok := fun k a' b' hg => by
              by_cases hkn : k = n
              · subst hkn
                rw [ttGetFn_ttPutFn_eq] at hg
                cases hg
              · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hkn)] at hg
                have ⟨h1, h2, h3, h4, h5, hinf⟩ := hinv.wellTyped.defs_ok k a' b' hg
                exact ⟨h1, h2, h3, h4, h5, tmInferEnv_mono_tt hmono hinf⟩ }
        knownsWF := fun k p hg => by
          have ⟨hp, hisp⟩ := hinv.knownsWF k p hg
          exact ⟨hp, tmIsPropEnv_mono_tt hmono hisp⟩
        acyclic := by
          apply ttPutFn_preserves_rankedAcyclic hinv.acyclic
          · intro k rk' a' b' hrk
            have hget := ttGetRankedFn_def_imp_ttGetFn hrk
            have ⟨_, _, _, _, _, hinf⟩ := hinv.wellTyped.defs_ok k a' b' hget
            exact tmInferEnv_no_absent hinf habs
          · intro _ _ hcontr; cases hcontr
        ranksLt := fun k rk' a' b' hrk => by
          by_cases hkn : k = n
          · subst hkn
            rw [ttGetRankedFn_ttPutFn_eq] at hrk
            simp [ttEntryRankedFn] at hrk
          · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hkn)] at hrk
            have hlt := hinv.ranksLt k rk' a' b' hrk
            simp only [UNat.toNat]
            omega }
  | @admitDef n a b hfresh hpoly hprot _ hinf =>
    have habs : ttGetFn T₁.te.tt n = .absent := hfresh.2
    have hmono := ttPutFn_fresh_mono (e₀ := .defn a b) (rk := T₁.nseq) habs
    have ⟨hftv, hshape⟩ := tpPoly_zero_sound hpoly
    have ⟨hbfv, hbftv⟩ := tmInferEnv_closed_empty hinf
    refine
      { wellTyped :=
          { prims_closed := hinv.wellTyped.prims_closed
            params_closed := fun k a' hg => by
              by_cases hkn : k = n
              · subst hkn
                rw [ttGetFn_ttPutFn_eq] at hg
                cases hg
              · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hkn)] at hg
                exact hinv.wellTyped.params_closed k a' hg
            defs_ok := fun k a' b' hg => by
              by_cases hkn : k = n
              · subst hkn
                rw [ttGetFn_ttPutFn_eq] at hg
                cases hg
                exact ⟨hftv, hshape, hbfv, hbftv, hprot, tmInferEnv_mono_tt hmono hinf⟩
              · rw [ttGetFn_ttPutFn_ne _ (Ne.symm hkn)] at hg
                have ⟨h1, h2, h3, h4, h5, hinf'⟩ := hinv.wellTyped.defs_ok k a' b' hg
                exact ⟨h1, h2, h3, h4, h5, tmInferEnv_mono_tt hmono hinf'⟩ }
        knownsWF := fun k p hg => by
          have ⟨hp, hisp⟩ := hinv.knownsWF k p hg
          exact ⟨hp, tmIsPropEnv_mono_tt hmono hisp⟩
        acyclic := by
          apply ttPutFn_preserves_rankedAcyclic hinv.acyclic
          · intro k rk' a' b' hrk
            have hget := ttGetRankedFn_def_imp_ttGetFn hrk
            have ⟨_, _, _, _, _, hinf'⟩ := hinv.wellTyped.defs_ok k a' b' hget
            exact tmInferEnv_no_absent hinf' habs
          · intro a' b' heq
            cases heq
            exact ⟨tmInferEnv_no_absent hinf habs, tmDefRankLt_of_ranksLt hinv.ranksLt b⟩
        ranksLt := fun k rk' a' b' hrk => by
          by_cases hkn : k = n
          · subst hkn
            rw [ttGetRankedFn_ttPutFn_eq] at hrk
            simp only [ttEntryRankedFn, TermRanked.defn.injEq] at hrk
            obtain ⟨rfl, _, _⟩ := hrk
            simp only [UNat.toNat]
            omega
          · rw [ttGetRankedFn_ttPutFn_ne _ (Ne.symm hkn)] at hrk
            have hlt := hinv.ranksLt k rk' a' b' hrk
            simp only [UNat.toNat]
            omega }
  | admitAxiom _ hprot hisp _ =>
    exact
      { wellTyped := hinv.wellTyped
        knownsWF := wellFormedKnowns_put hinv.knownsWF ⟨hprot, hisp⟩
        acyclic := hinv.acyclic
        ranksLt := fun k rk' a' b' hrk => by
          have hlt := hinv.ranksLt k rk' a' b' hrk
          simp only [UNat.toNat]; omega }
  | admitHole _ hprot hisp =>
    exact
      { wellTyped := hinv.wellTyped
        knownsWF := wellFormedKnowns_put hinv.knownsWF ⟨hprot, hisp⟩
        acyclic := hinv.acyclic
        ranksLt := fun k rk' a' b' hrk => by
          have hlt := hinv.ranksLt k rk' a' b' hrk
          simp only [UNat.toNat]; omega }
  | fillHole _ hlazy =>
    exact
      { wellTyped := hinv.wellTyped
        knownsWF := wellFormedKnowns_put hinv.knownsWF ⟨hlazy.1, hlazy.2.2.1⟩
        acyclic := hinv.acyclic
        ranksLt := fun k rk' a' b' hrk => by
          have hlt := hinv.ranksLt k rk' a' b' hrk
          simp only [UNat.toNat]; omega }
  | admitThm _ hlazy =>
    exact
      { wellTyped := hinv.wellTyped
        knownsWF := wellFormedKnowns_put hinv.knownsWF ⟨hlazy.1, hlazy.2.2.1⟩
        acyclic := hinv.acyclic
        ranksLt := fun k rk' a' b' hrk => by
          have hlt := hinv.ranksLt k rk' a' b' hrk
          simp only [UNat.toNat]; omega }

/-- **Main Admission Invariant Theorem (`reachableThy_invariants`):**
Every indexed theory reached from `IdxThy.empty ps rs` (with `PrimsClosed ps`) by any
sequence of accepted `ThyAdmitStep`s satisfies `WellTypedEnv`, `WellFormedKnowns`,
`RankedAcyclic`, and `RanksLt`. -/
theorem reachableThy_invariants {ps : Prims} {rs : Names} {T : IdxThy}
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T) :
    TheoryInvariants T := by
  induction hreach with
  | empty => exact empty_invariants hprims
  | step _ hstep ih => exact thyAdmitStep_preserves_invariants ih hstep

/-- **Closed Lazy-Kernel Refinement Theorem (`reachable_thmCheckLazy_refines_thmCheck`):**
With zero assumed `WellTypedEnv`, `WellFormedKnowns`, or `RankedAcyclic` premises, any
proof accepted by `ThmCheckLazy` in a reachable theory refines `ThmCheckIdx` and yields
`MegDerives`. -/
theorem reachable_thmCheckLazy_refines_thmCheck {ps : Prims} {rs : Names} {T : IdxThy}
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T)
    {P : Tm} {e : Pf} (hlazy : ThmCheckLazy T.te T.kt P e) :
    ThmCheckIdx T.te T.kt P e ∧ MegDerives T.te T.kt P := by
  have hinv := reachableThy_invariants hprims hreach
  have hidx := thmCheckLazy_refines_thmCheck hinv.wellTyped hinv.knownsWF hinv.acyclic hlazy
  exact ⟨hidx, ⟨e, hidx⟩⟩

/-- Closed specialization for the empty primitive table (`ps = .nil`, zero invariant premises). -/
theorem reachable_thmCheckLazy_refines_thmCheck_nil {rs : Names} {T : IdxThy}
    (hreach : ReachableThy .nil rs T)
    {P : Tm} {e : Pf} (hlazy : ThmCheckLazy T.te T.kt P e) :
    ThmCheckIdx T.te T.kt P e ∧ MegDerives T.te T.kt P :=
  reachable_thmCheckLazy_refines_thmCheck primsClosed_nil hreach hlazy

/-- **Closed Acyclic Fill-Chain Soundness (`reachable_relative_derivation_sound`):**
Discharging open holes `H` in any reachable theory upgrades a theorem checked once by
`ThmCheckLazy` to `MegDerives` in the base theory with zero rechecks and zero assumed
`WellTypedEnv` / `WellFormedKnowns` / `RankedAcyclic` premises. -/
theorem reachable_relative_derivation_sound {ps : Prims} {rs : Names} {T : IdxThy}
    (hprims : PrimsClosed ps) (hreach : ReachableThy ps rs T)
    {H : List (Name × { S : Tm // tmProt S = true ∧ TmIsPropEnv T.te .z .nil S })}
    {P : Tm} {e : Pf}
    (hlazy : ThmCheckLazy T.te
      (RelativeDerivationSound.addHoles
        (megalodonKernelSystem T.te
          (reachableThy_invariants hprims hreach).wellTyped
          (reachableThy_invariants hprims hreach).acyclic)
        ⟨T.kt, (reachableThy_invariants hprims hreach).knownsWF⟩ H).1 P e)
    (hChain : RelativeDerivationSound.AcyclicFillChain
      (megalodonKernelSystem T.te
        (reachableThy_invariants hprims hreach).wellTyped
        (reachableThy_invariants hprims hreach).acyclic)
      ⟨T.kt, (reachableThy_invariants hprims hreach).knownsWF⟩ H) :
    MegDerives T.te T.kt P :=
  let hinv := reachableThy_invariants hprims hreach
  megalodon_relative_derivation_sound hinv.wellTyped hinv.acyclic hinv.knownsWF hlazy hChain

/-! ## Section 5: Formal Kernel Finding — `ADMIT-DEF-REALIZE-IDX` -/

/-- Faithful model of `ADMIT-DEF-REALIZE-IDX` (`MegalodonKernel.module` line 1157),
parameterized by the host's `Identity` relation. Notice it checks only syntactic
`tmMentions n b = false` (not reachability through definitions) and overwrites `n` at
rank `T.nseq`. -/
inductive AdmitDefRealizeStep (Identity : Name → Tp → Tm → Prop) : IdxThy → IdxThy → Prop
  | realize {T : IdxThy} {n : Name} {a : Tp} {b : Tm} :
      ¬ FreshTermIdx T n →
      ttGetFn T.te.tt n = .param a →
      TpPoly .z a .t →
      tmProt b = true →
      TmNf b b →
      TmInferEnv T.te .z .nil b a →
      Identity n a b →
      tmMentions n b = false →
      AdmitDefRealizeStep Identity T
        { T with
          te := { T.te with tt := ttPutFn T.te.tt n (.defn a b) T.nseq }
          nseq := .s T.nseq }

namespace KernelFinding

private def nameX : Name := .o .nil
private def nameD : Name := .i .nil
private def nameY : Name := .o (.o .nil)
private def tmX : Tm := .named nameX
private def tmD : Tm := .named nameD
private def tmY : Tm := .named nameY
private def falseProp : Tm := .all .prop (.db .z)
private def cyclicBody : Tm := .imp tmD falseProp

/-- Russell/Curry self-application proof `(fun h:X => h h) (fun h:D => h h)`. -/
private def russellPf : Pf :=
  .proofApp
    (.proofLam tmX (.proofApp (.hyp .z) (.hyp .z)))
    (.proofLam tmD (.proofApp (.hyp .z) (.hyp .z)))

private theorem nameX_ne_D : nameX ≠ nameD := by decide
private theorem nameD_ne_X : nameD ≠ nameX := by decide
private theorem nameX_ne_Y : nameX ≠ nameY := by decide
private theorem nameD_ne_Y : nameD ≠ nameY := by decide

/-- **Kernel Finding 1 (`admitDefRealize_breaks_rankedAcyclic`):**
Even a completely acyclic realization (`param Y : prop`, `param X : prop`, `def D := X`,
`realize X := Y`) satisfies every premise of `ADMIT-DEF-REALIZE-IDX`, yet breaks
`RankedAcyclic` because `D` (rank 2) mentions `X`, whose rank was overwritten to `3`. -/
theorem admitDefRealize_breaks_rankedAcyclic :
    ∃ T₂ T₃ : IdxThy,
      ReachableThy .nil .nil T₂ ∧
      AdmitDefRealizeStep (fun n a b => n = nameX ∧ a = .prop ∧ b = tmY) T₂ T₃ ∧
      ¬ RankedAcyclic T₃.te.tt := by
  let T00 := IdxThy.empty .nil .nil
  let T01 := { T00 with sp := stPutFn T00.sp nameY (.param .prop) }
  let T02 := { T01 with sp := stPutFn T01.sp nameX (.param .prop) }
  let T0 : IdxThy :=
    { T02 with
      te := { T02.te with tt := ttPutFn T02.te.tt nameY (.param .prop) T02.nseq }
      nseq := .s T02.nseq }
  let T1 : IdxThy :=
    { T0 with
      te := { T0.te with tt := ttPutFn T0.te.tt nameX (.param .prop) T0.nseq }
      nseq := .s T0.nseq }
  let T2 : IdxThy :=
    { T1 with
      te := { T1.te with tt := ttPutFn T1.te.tt nameD (.defn .prop tmX) T1.nseq }
      nseq := .s T1.nseq }
  let T3 : IdxThy :=
    { T2 with
      te := { T2.te with tt := ttPutFn T2.te.tt nameX (.defn .prop tmY) T2.nseq }
      nseq := .s T2.nseq }
  have hS1 : ThyAdmitStep T00 T01 := .selectParamNew .prop rfl
  have hS2 : ThyAdmitStep T01 T02 := .selectParamNew .prop (by decide)
  have hP1 : ThyAdmitStep T02 T0 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have hP2 : ThyAdmitStep T0 T1 := .admitParam ⟨rfl, by decide⟩ .prop (by decide)
  have hgetX1 : ttGetFn T1.te.tt nameX = .param .prop := by decide
  have hD : ThyAdmitStep T1 T2 :=
    .admitDef ⟨rfl, by decide⟩ .prop rfl .named
      (.named (ttGet_iff.mpr hgetX1.symm) .param)
  have hReach2 : ReachableThy .nil .nil T2 :=
    .step (.step (.step (.step (.step .empty hS1) hS2) hP1) hP2) hD
  have hgetX2 : ttGetFn T2.te.tt nameX = .param .prop := by decide
  have hgetY2 : ttGetFn T2.te.tt nameY = .param .prop := by decide
  have hReal : AdmitDefRealizeStep (fun n a b => n = nameX ∧ a = .prop ∧ b = tmY) T2 T3 :=
    .realize
      (fun h => by have := h.2; rw [hgetX2] at this; cases this)
      hgetX2 .prop rfl .named
      (.named (ttGet_iff.mpr hgetY2.symm) .param)
      ⟨rfl, rfl, rfl⟩ rfl
  refine ⟨T2, T3, hReach2, hReal, ?_⟩
  intro hacyc
  have hrankD : ttGetRankedFn T3.te.tt nameD = .defn (.s (.s .z)) .prop tmX := by decide
  have hrankX : ttGetRankedFn T3.te.tt nameX = .defn (.s (.s (.s .z))) .prop tmY := by decide
  have hlt := hacyc nameD (.s (.s .z)) .prop tmX hrankD (.s (.s (.s .z))) .prop tmY hrankX
  simp only [UNat.toNat] at hlt
  omega

/-- **Kernel Finding 2 (`admitDefRealize_proves_false_no_axioms`):**
Starting from the empty theory (zero axioms, empty `KnownTrie`), three admissions —
`param X : prop`, `def D : prop := X`, and `ADMIT-DEF-REALIZE-IDX` of `X := D -> False`
(whose body does not syntactically mention `X` and matches `X`'s content hash) — yield a
theory `T₃` with `T₃.kt = .nil` in which `ThmCheckLazy` accepts a closed proof of
`False = forall p:prop, p`. -/
theorem admitDefRealize_proves_false_no_axioms :
    ∃ T₂ T₃ : IdxThy,
      ReachableThy .nil .nil T₂ ∧
      AdmitDefRealizeStep (fun n a b => n = nameX ∧ a = .prop ∧ b = cyclicBody) T₂ T₃ ∧
      T₃.kt = .nil ∧
      ThmCheckLazy T₃.te T₃.kt falseProp russellPf := by
  let T00 := IdxThy.empty .nil .nil
  let T01 := { T00 with sp := stPutFn T00.sp nameX (.param .prop) }
  let T1 : IdxThy :=
    { T01 with
      te := { T01.te with tt := ttPutFn T01.te.tt nameX (.param .prop) T01.nseq }
      nseq := .s T01.nseq }
  let T2 : IdxThy :=
    { T1 with
      te := { T1.te with tt := ttPutFn T1.te.tt nameD (.defn .prop tmX) T1.nseq }
      nseq := .s T1.nseq }
  let T3 : IdxThy :=
    { T2 with
      te := { T2.te with tt := ttPutFn T2.te.tt nameX (.defn .prop cyclicBody) T2.nseq }
      nseq := .s T2.nseq }
  have hS : ThyAdmitStep T00 T01 := .selectParamNew .prop rfl
  have hP : ThyAdmitStep T01 T1 := .admitParam ⟨rfl, rfl⟩ .prop (by decide)
  have hgetX1 : ttGetFn T1.te.tt nameX = .param .prop := by decide
  have hD : ThyAdmitStep T1 T2 :=
    .admitDef ⟨rfl, by decide⟩ .prop rfl .named
      (.named (ttGet_iff.mpr hgetX1.symm) .param)
  have hReach2 : ReachableThy .nil .nil T2 :=
    .step (.step (.step .empty hS) hP) hD
  have hgetX2 : ttGetFn T2.te.tt nameX = .param .prop := by decide
  have hgetD2 : ttGetFn T2.te.tt nameD = .defn .prop tmX := by decide
  have hFalse2 : TmInferEnv T2.te .z .nil falseProp .prop :=
    .all .prop (.db .z)
  have hBody2 : TmInferEnv T2.te .z .nil cyclicBody .prop :=
    .imp (.named (ttGet_iff.mpr hgetD2.symm) .defn) hFalse2
  have hBodyNf : TmNf cyclicBody cyclicBody :=
    .imp .named (.all .db)
  have hReal : AdmitDefRealizeStep (fun n a b => n = nameX ∧ a = .prop ∧ b = cyclicBody) T2 T3 :=
    .realize
      (fun h => by have := h.2; rw [hgetX2] at this; cases this)
      hgetX2 .prop rfl hBodyNf hBody2 ⟨rfl, rfl, rfl⟩ (by decide)
  -- Now construct the exact `ThmCheckLazy` derivation of `False` in `T3` with `kt = .nil`!
  have hgetX3 : ttGetFn T3.te.tt nameX = .defn .prop cyclicBody := by decide
  have hgetD3 : ttGetFn T3.te.tt nameD = .defn .prop tmX := by decide
  have hrankX3 : ttGetRankedFn T3.te.tt nameX = .defn (.s (.s .z)) .prop cyclicBody := by decide
  have hrankD3 : ttGetRankedFn T3.te.tt nameD = .defn (.s .z) .prop tmX := by decide
  have hInfX3 : TmInferEnv T3.te .z .nil tmX .prop :=
    .named (ttGet_iff.mpr hgetX3.symm) .defn
  have hInfD3 : TmInferEnv T3.te .z .nil tmD .prop :=
    .named (ttGet_iff.mpr hgetD3.symm) .defn
  have hFalseProp3 : TmIsPropEnv T3.te .z .nil falseProp :=
    .all (.all .prop (.db .z))
  -- `whnf.head(tt, X) = imp D False`
  have hWhX : WhnfHead T3.te.tt tmX (.imp tmD falseProp) :=
    .mk (.mk .named) .named
      (.neu (.named (ttGetRanked_iff.mpr hrankX3.symm))
        (.defn .imp .imp .imp))
  -- `whnf.head(tt, D) = imp D False` (unfolds D -> X -> D -> False)
  have hWhD : WhnfHead T3.te.tt tmD (.imp tmD falseProp) :=
    .mk (.mk .named) .named
      (.neu (.named (ttGetRanked_iff.mpr hrankD3.symm))
        (.defn .named .named
          (.neu (.named (ttGetRanked_iff.mpr hrankX3.symm))
            (.defn .imp .imp .imp))))
  -- `conv.lazy(tt, D -> False, X) = true`
  have hConvBodyX : ConvLazy T3.te.tt cyclicBody tmX .t := by
    have hne : TmEq cyclicBody tmX .f := tmEq_iff.mpr (by decide)
    have hReflD : ConvLazy T3.te.tt tmD tmD .t := .mk (tmEq_iff.mpr rfl) .eq
    have hReflF : ConvLazy T3.te.tt falseProp falseProp .t := .mk (tmEq_iff.mpr rfl) .eq
    exact .mk hne (.ne (.mk .imp) (.mk .named) .imp .named
      (.impNeu (.mk (.named (ttGetRanked_iff.mpr hrankX3.symm))
        (.defn .imp .imp (.impImp hReflD (.t hReflF))))))
  -- `conv.lazy(tt, X, D) = true` (rank X = 2 > rank D = 1 -> unfold X -> unfold D -> unfold X -> eq)
  have hConvXD : ConvLazy T3.te.tt tmX tmD .t := by
    have hne : TmEq tmX tmD .f := tmEq_iff.mpr (by decide)
    have hReflD : ConvLazy T3.te.tt tmD tmD .t := .mk (tmEq_iff.mpr rfl) .eq
    have hReflF : ConvLazy T3.te.tt falseProp falseProp .t := .mk (tmEq_iff.mpr rfl) .eq
    have hgt : NatCmp (.s (.s .z)) (.s .z) .gt := natCmp_iff.mpr (by decide)
    exact .mk hne (.ne (.mk .named) (.mk .named) .named .named
      (.neuNeu (.mk hne (.f
        (.named (ttGetRanked_iff.mpr hrankX3.symm))
        (.named (ttGetRanked_iff.mpr hrankD3.symm))
        (.dd hgt (.gt .imp .imp
          (.impNeu (.mk (.named (ttGetRanked_iff.mpr hrankD3.symm))
            (.defn .named .named
              (.impNeu (.mk (.named (ttGetRanked_iff.mpr hrankX3.symm))
                (.defn .imp .imp (.impImp hReflD (.t hReflF))))))))))))))
  -- `f₁ := fun h:X => h h` proves `X -> False`
  have hPf1 : PfLazy T3.te .nil (.ctx .z .nil .nil)
      (.proofLam tmX (.proofApp (.hyp .z) (.hyp .z))) (.imp tmX falseProp) :=
    .proofLam hInfX3 (.proofApp (.hyp .z) hWhX (.hyp .z) hConvXD)
  -- `f₂ := fun h:D => h h` proves `D -> False`
  have hPf2 : PfLazy T3.te .nil (.ctx .z .nil .nil)
      (.proofLam tmD (.proofApp (.hyp .z) (.hyp .z))) (.imp tmD falseProp) :=
    .proofLam hInfD3 (.proofApp (.hyp .z) hWhD (.hyp .z) (.mk (tmEq_iff.mpr rfl) .eq))
  -- `russellPf = f₁ f₂` proves `False`
  have hPfAll : PfLazy T3.te .nil (.ctx .z .nil .nil) russellPf falseProp :=
    .proofApp hPf1 (.mk (.mk .imp) .imp .imp) hPf2 hConvBodyX
  have hLazyFalse : ThmCheckLazy T3.te .nil falseProp russellPf :=
    ⟨rfl, rfl, hFalseProp3, falseProp, hPfAll, .mk (tmEq_iff.mpr rfl) .eq⟩
  exact ⟨T2, T3, hReach2, hReal, rfl, hLazyFalse⟩

end KernelFinding

/-! ## Section 6: Positive Example & Axiom Audit -/

namespace Examples

private def posA : Name := .o .nil
private def posId : Tm := .imp (.named posA) (.named posA)
private def posPf : Pf := .proofLam (.named posA) (.hyp .z)

/-- Positive example: build a theory from empty via `selectParamNew` + `admitParam` and
apply the closed theorem `reachable_thmCheckLazy_refines_thmCheck_nil` with zero manual
`WellTypedEnv` / `WellFormedKnowns` / `RankedAcyclic` proofs. -/
example :
    ∃ T : IdxThy, ReachableThy .nil .nil T ∧ MegDerives T.te T.kt posId := by
  let T0 := IdxThy.empty .nil .nil
  let T1 := { T0 with sp := stPutFn T0.sp posA (.param .prop) }
  let T2 : IdxThy :=
    { T1 with
      te := { T1.te with tt := ttPutFn T1.te.tt posA (.param .prop) T1.nseq }
      nseq := .s T1.nseq }
  have hReach : ReachableThy .nil .nil T2 :=
    .step (.step .empty (.selectParamNew .prop rfl))
      (.admitParam ⟨rfl, rfl⟩ .prop (by decide))
  have hgetA : ttGetFn T2.te.tt posA = .param .prop := by decide
  have hA : TmInferEnv T2.te .z .nil (.named posA) .prop :=
    .named (ttGet_iff.mpr hgetA.symm) .param
  have hLazy : ThmCheckLazy T2.te T2.kt posId posPf :=
    ⟨rfl, rfl, .imp (.imp hA hA), posId, .proofLam hA (.hyp .z), .mk (tmEq_iff.mpr rfl) .eq⟩
  exact ⟨T2, hReach, (reachable_thmCheckLazy_refines_thmCheck_nil hReach hLazy).2⟩

end Examples

/-! ## Axiom audit -/

#print axioms thyAdmitStep_preserves_invariants
#print axioms reachableThy_invariants
#print axioms reachable_thmCheckLazy_refines_thmCheck
#print axioms reachable_thmCheckLazy_refines_thmCheck_nil
#print axioms reachable_relative_derivation_sound
#print axioms KernelFinding.admitDefRealize_breaks_rankedAcyclic
#print axioms KernelFinding.admitDefRealize_proves_false_no_axioms

end Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
