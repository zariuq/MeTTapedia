module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExt

/-!
# Lean's extended terms in the kernel: the encoding and the framework's term functions

The encoding `encX` of `LeanPresExt` extends `LeanPres.encN` to `let`, literals and projections
(`encX_ofV`, `encEqX_ofV`: on lean4lean's terms it is `encN`), and turns the specification's de
Bruijn operations into the framework's binder-correct term functions:
* `abstract_encX`: abstracting the name of the innermost context variable, not among the others,
  from a term of the extended context gives the body of a binder;
* `instantiate_encX`: opening a binder's body at a value is the specification's instantiation
  `Expr.inst`;
* `encX_liftN`, `encX_cons_liftN`: lifting is invisible in the encoding;
* `occurs_encX`, `absent_encCtxX`: a name outside the context occurs in no encoded term or context;
  `fresh_of_absentX`: conversely, a name absent from an encoded context is not among its names;
* `encX_inj`: in distinct names the encoding is injective; `encX_eq_sortT`, `encX_eq_piT`,
  `encX_eq_projT`, `encX_eq_constSpine`: an encoded sort, product, projection or constant spine is
  the encoding of one;
* `inst_patX`: a closed term of a declaration, as a pattern, instantiates at the encodings of its
  level arguments to the encoding of `Expr.instL`.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

section Terms

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

/-! ## Literals and names -/

theorem abstract_litVal (n d : ℕ) : ∀ l, abstractAt (fvar n) d (litVal l) = litVal l
  | .natVal k => abstract_num n d k
  | .strVal s => abstract_str n d s

theorem instantiate_litVal (d : ℕ) (v : Tm) : ∀ l, Term.instantiateAt d v (litVal l) = litVal l
  | .natVal k => instantiate_num d v k
  | .strVal s => instantiate_str d v s

theorem occurs_litVal (n d : ℕ) : ∀ l, occursAt (fvar n) d (litVal l) = false
  | .natVal k => occurs_num n d k
  | .strVal s => occurs_str n d s

theorem supported_litVal (d : ℕ) : ∀ l, Term.supportedAt d (litVal l) = true
  | .natVal k => supported_num d k
  | .strVal s => supported_str d s

theorem litVal_inj : ∀ {l l' : _root_.Lean.Literal}, litVal l = litVal l' → l = l'
  | .natVal k, .natVal k', h => by rw [num_inj.mp h]
  | .strVal s, .strVal s', h => by rw [str_inj.mp h]
  | .natVal _, .strVal _, h | .strVal _, .natVal _, h => by simp [litVal, num, str] at h

theorem abstract_encLit (n d : ℕ) (l : _root_.Lean.Literal) : abstractAt (fvar n) d (encLit l) = encLit l := by
  simp [encLit, abstract_ex, abstract_sym, abstract_litVal]

theorem instantiate_encLit (d : ℕ) (v : Tm) (l : _root_.Lean.Literal) :
    Term.instantiateAt d v (encLit l) = encLit l := by
  simp [encLit, instantiate_ex, instantiate_sym, instantiate_litVal]

theorem occurs_encLit (n d : ℕ) (l : _root_.Lean.Literal) : occursAt (fvar n) d (encLit l) = false := by
  simp [encLit, occurs_ex, occurs_sym, occurs_litVal]

theorem supported_encLit (d : ℕ) (l : _root_.Lean.Literal) : Term.supportedAt d (encLit l) = true := by
  simp [encLit, supported_ex, supported_sym, supported_litVal]

/-! ## Free bound variables -/

theorem freeAt_flds (ts : List Tm) (k : ℕ) : fieldsFreeAt (flds ts) k = ts.any (freeAt · k) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [flds, ih]

theorem freeAt_ex (ts : List Tm) (k : ℕ) : freeAt (ex ts) k = ts.any (freeAt · k) := by
  simp [ex, freeAt_flds]

theorem freeAt_bnd (a b : Tm) (k : ℕ) : freeAt (bnd a b) k = (freeAt a k || freeAt b (k + 1)) := by
  simp [bnd]

theorem freeAt_sym (s : String) (k : ℕ) : freeAt (sym s) k = false := by simp [sym]

theorem freeAt_num (m k : ℕ) : freeAt (num m) k = false := by simp [num]

theorem freeAt_str (s : String) (k : ℕ) : freeAt (str s) k = false := by simp [str]

theorem freeAt_fvar (n k : ℕ) : freeAt (fvar n) k = false := by simp [fvar, flds]

theorem freeAt_encL (k : ℕ) : ∀ l, freeAt (encL l) k = false
  | .zero => by simp [encL, freeAt_ex, freeAt_sym]
  | .succ l => by simp [encL, freeAt_ex, freeAt_sym, freeAt_encL k l]
  | .max l l' => by simp [encL, freeAt_ex, freeAt_sym, freeAt_encL k l, freeAt_encL k l']
  | .imax l l' => by simp [encL, freeAt_ex, freeAt_sym, freeAt_encL k l, freeAt_encL k l']
  | .param i => by simp [encL, freeAt_ex, freeAt_sym, freeAt_num]

theorem freeAt_encName (k : ℕ) : ∀ c, freeAt (encName c) k = false
  | .anonymous => by simp [encName, freeAt_ex, freeAt_sym]
  | .str p s => by simp [encName, freeAt_ex, freeAt_sym, freeAt_str, freeAt_encName k p]
  | .num p m => by simp [encName, freeAt_ex, freeAt_sym, freeAt_num, freeAt_encName k p]

theorem freeAt_encLit (k : ℕ) : ∀ l, freeAt (encLit l) k = false
  | .natVal m => by simp [encLit, litVal, freeAt_ex, freeAt_sym, freeAt_num]
  | .strVal s => by simp [encLit, litVal, freeAt_ex, freeAt_sym, freeAt_str]

theorem freeAt_encVar (ns : List ℕ) {d k : ℕ} (hk : k < d) (i : ℕ) :
    freeAt (encVar ns d i) k = (Expr.bvar i).hasLooseBVar k := by
  rcases encVar_cases ns d i with ⟨h, e⟩ | ⟨h, n, _, e⟩ | ⟨h, _, e⟩ <;> rw [e]
  · simp only [freeAt_idx, Expr.hasLooseBVar]
    rw [Bool.eq_iff_iff]
    simp
  · have : (i == k) = false := by simp; omega
    simp [Expr.hasLooseBVar, freeAt_fvar, this]
  · have : (i == k) = false := by simp; omega
    simp [Expr.hasLooseBVar, outerT, freeAt_ex, freeAt_sym, freeAt_num, this]

/-- **The framework's occurrence test is the dependence test**: below the binders of a term, its
bound variable `k` is free in the encoding exactly when `hasLooseBVar` says so. -/
theorem freeAt_encX (ns : List ℕ) : ∀ (e : Expr) (d k : ℕ), k < d → freeAt (encX ns d e) k = e.hasLooseBVar k
  | .bvar i, d, k, hk => freeAt_encVar ns hk i
  | .sort l, d, k, _ => by simp [encX, sortT, freeAt_ex, freeAt_sym, freeAt_encL, Expr.hasLooseBVar]
  | .const c ls, d, k, _ => by
      simp [encX, constT, freeAt_ex, freeAt_sym, freeAt_encName, freeAt_encL, Expr.hasLooseBVar]
  | .app f a, d, k, hk => by
      simp [encX, appT, freeAt_ex, freeAt_sym, freeAt_encX ns f d k hk, freeAt_encX ns a d k hk,
        Expr.hasLooseBVar]
  | .lam a b, d, k, hk => by
      simp [encX, lamT, freeAt_ex, freeAt_bnd, freeAt_sym, freeAt_encX ns a d k hk,
        freeAt_encX ns b (d + 1) (k + 1) (by omega), Expr.hasLooseBVar]
  | .forallE a b, d, k, hk => by
      simp [encX, piT, freeAt_ex, freeAt_bnd, freeAt_sym, freeAt_encX ns a d k hk,
        freeAt_encX ns b (d + 1) (k + 1) (by omega), Expr.hasLooseBVar]
  | .letE a v b, d, k, hk => by
      simp [encX, letT, freeAt_ex, freeAt_bnd, freeAt_sym, freeAt_encX ns a d k hk,
        freeAt_encX ns v d k hk, freeAt_encX ns b (d + 1) (k + 1) (by omega), Expr.hasLooseBVar,
        Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  | .lit l, d, k, _ => by simp [encX, freeAt_encLit, Expr.hasLooseBVar]
  | .proj t i s, d, k, hk => by
      simp [encX, projT, freeAt_ex, freeAt_sym, freeAt_num, freeAt_encName, freeAt_encX ns s d k hk,
        Expr.hasLooseBVar]

/-! ## The encoding of terms -/

theorem encX_bvar (ns : List ℕ) (d i : ℕ) : encX ns d (.bvar i) = encVar ns d i := rfl

/-- **On lean4lean's terms the encoding is `LeanPres`'s.** -/
theorem encX_ofV (ns : List ℕ) : ∀ (v : VExpr) (d : ℕ), encX ns d (ofV v) = encN ns d v
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, d => by simp only [ofV, encX, encN, encX_ofV ns f d, encX_ofV ns a d]
  | .lam a b, d => by simp only [ofV, encX, encN, encX_ofV ns a d, encX_ofV ns b (d + 1)]
  | .forallE a b, d => by simp only [ofV, encX, encN, encX_ofV ns a d, encX_ofV ns b (d + 1)]

/-- **On lean4lean's contexts the encoding is `LeanPres`'s.** -/
theorem encCtxX_ctxOfV : ∀ (ns : List ℕ) (Γ : List VExpr), encCtxX ns (ctxOfV Γ) = encCtx ns Γ
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | n :: ns, A :: Γ => by
      show snocT (encCtxX ns (ctxOfV Γ)) (fvar n) (encX ns 0 (ofV A)) =
        snocT (encCtx ns Γ) (fvar n) (encN ns 0 A)
      rw [encCtxX_ctxOfV ns Γ, encX_ofV]

theorem encEqX_ofV (ns : List ℕ) (Γ : List VExpr) (e e' A : VExpr) :
    encEqX ns (ctxOfV Γ) (ofV e) (ofV e') (ofV A) = encEq ns Γ e e' A := by
  simp [encEqX, encEq, encCtxX_ctxOfV, encX_ofV]

theorem encJX_ofV (Γ : List VExpr) (e e' A : VExpr) :
    encJX (ctxOfV Γ) (ofV e) (ofV e') (ofV A) = encJ Γ e e' A := by
  have len : (ctxOfV Γ).length = Γ.length := by simp [ctxOfV]
  rw [encJX, len, encEqX_ofV]
  rfl

/-- **Every encoded term is locally closed below its binders.** -/
theorem supported_encX (ns : List ℕ) : ∀ (e : Expr) (d : ℕ), Term.supportedAt d (encX ns d e) = true
  | .bvar i, d => supported_encVar ns d i
  | .sort l, d => by simp [encX, sortT, supported_ex, supported_sym, supported_encL]
  | .const c ls, d => by
      simp [encX, constT, supported_ex, supported_sym, supported_encName, supported_encL]
  | .app f a, d => by
      simp [encX, appT, supported_ex, supported_sym, supported_encX ns f d, supported_encX ns a d]
  | .lam a b, d => by
      simp [encX, lamT, supported_ex, supported_sym, supported_bnd, supported_encX ns a d,
        supported_encX ns b (d + 1)]
  | .forallE a b, d => by
      simp [encX, piT, supported_ex, supported_sym, supported_bnd, supported_encX ns a d,
        supported_encX ns b (d + 1)]
  | .letE a v b, d => by
      simp [encX, letT, supported_ex, supported_sym, supported_bnd, supported_encX ns a d,
        supported_encX ns v d, supported_encX ns b (d + 1)]
  | .lit l, d => supported_encLit d l
  | .proj t i s, d => by
      simp [encX, projT, supported_ex, supported_sym, supported_num, supported_encName,
        supported_encX ns s d]

theorem closed_encX (ns : List ℕ) (e : Expr) : Closed (encX ns 0 e) :=
  closed_of_supportedAt_zero (supported_encX ns e 0)

/-- **Lifting is invisible**: a term lifted past `k` new binders at cutoff `c`, read under those
binders, is the term. -/
theorem encX_liftN (ns : List ℕ) : ∀ (e : Expr) (c k : ℕ), encX ns (c + k) (e.liftN k c) = encX ns c e
  | .bvar i, c, k => by
      simp only [Expr.liftN, encX, liftVar]
      by_cases h : i < c
      · simp only [h, ↓reduceIte]
        rw [encVar_lt (by omega), encVar_lt h]
      · simp only [h, ↓reduceIte]
        have e1 : k + i - (c + k) = i - c := by omega
        simp only [encVar, Nat.not_lt.mpr (by omega : c + k ≤ k + i), h, ↓reduceIte, e1]
  | .sort l, c, k => rfl
  | .const n ls, c, k => rfl
  | .app f a, c, k => by
      simp only [Expr.liftN, encX, encX_liftN ns f c k, encX_liftN ns a c k]
  | .lam a b, c, k => by
      have hb := encX_liftN ns b (c + 1) k
      rw [Nat.add_right_comm] at hb
      simp only [Expr.liftN, encX, encX_liftN ns a c k, hb]
  | .forallE a b, c, k => by
      have hb := encX_liftN ns b (c + 1) k
      rw [Nat.add_right_comm] at hb
      simp only [Expr.liftN, encX, encX_liftN ns a c k, hb]
  | .letE a v b, c, k => by
      have hb := encX_liftN ns b (c + 1) k
      rw [Nat.add_right_comm] at hb
      simp only [Expr.liftN, encX, encX_liftN ns a c k, encX_liftN ns v c k, hb]
  | .lit l, c, k => rfl
  | .proj t i s, c, k => by simp only [Expr.liftN, encX, encX_liftN ns s c k]

/-- **Lifting across a context extension is invisible.** -/
theorem encX_cons_liftN (n : ℕ) (ns : List ℕ) :
    ∀ (e : Expr) (c : ℕ), encX (n :: ns) c (e.liftN 1 c) = encX ns c e
  | .bvar i, c => by
      simp only [Expr.liftN, encX, liftVar]
      by_cases h : i < c
      · simp only [h, ↓reduceIte]
        rw [encVar_lt h, encVar_lt h]
      · simp only [h, ↓reduceIte]
        have e1 : 1 + i - c = (i - c) + 1 := by omega
        simp only [encVar, Nat.not_lt.mpr (by omega : c ≤ 1 + i), h, ↓reduceIte, e1,
          List.getElem?_cons_succ, List.length_cons]
        cases ns[i - c]? with
        | some m => rfl
        | none =>
            simp only [outerT, ex_inj, List.cons.injEq, num_inj, true_and, and_true]
            omega
  | .sort l, c => rfl
  | .const m ls, c => rfl
  | .app f a, c => by
      simp only [Expr.liftN, encX, encX_cons_liftN n ns f c, encX_cons_liftN n ns a c]
  | .lam a b, c => by
      simp only [Expr.liftN, encX, encX_cons_liftN n ns a c, encX_cons_liftN n ns b (c + 1)]
  | .forallE a b, c => by
      simp only [Expr.liftN, encX, encX_cons_liftN n ns a c, encX_cons_liftN n ns b (c + 1)]
  | .letE a v b, c => by
      simp only [Expr.liftN, encX, encX_cons_liftN n ns a c, encX_cons_liftN n ns v c,
        encX_cons_liftN n ns b (c + 1)]
  | .lit l, c => rfl
  | .proj t i s, c => by simp only [Expr.liftN, encX, encX_cons_liftN n ns s c]

theorem encX_lift (ns : List ℕ) (e : Expr) : encX ns 1 e.lift = encX ns 0 e := by
  simpa using encX_liftN ns e 0 1

theorem encX_cons_lift (n : ℕ) (ns : List ℕ) (e : Expr) : encX (n :: ns) 0 e.lift = encX ns 0 e :=
  encX_cons_liftN n ns e 0

/-- **Abstracting the innermost name makes a binder's body.** -/
theorem abstract_encX {n : ℕ} {ns : List ℕ} (fresh : n ∉ ns) :
    ∀ (e : Expr) (d : ℕ), abstractAt (fvar n) d (encX (n :: ns) d e) = encX ns (d + 1) e
  | .bvar i, d => by
      simp only [encX]
      rcases Nat.lt_trichotomy i d with h | rfl | h
      · rw [encVar_lt h, abstract_idx, encVar_lt (by omega)]
        simp [h]
      · rw [encVar_name (n := n) (Nat.le_refl i) (by simp), abstract_fvar, encVar_lt (by omega)]
        simp
      · have e1 : i - d = (i - (d + 1)) + 1 := by omega
        cases hm : ns[i - (d + 1)]? with
        | some m =>
            have hm' : (n :: ns)[i - d]? = some m := by rw [e1, List.getElem?_cons_succ, hm]
            have ne : m ≠ n := fun e => fresh (e ▸ List.mem_of_getElem? hm)
            rw [encVar_name (Nat.le_of_lt h) hm', abstract_fvar, encVar_name (by omega) hm]
            simp [ne]
        | none =>
            have hm' : (n :: ns)[i - d]? = none := by rw [e1, List.getElem?_cons_succ, hm]
            rw [encVar_outer (Nat.le_of_lt h) hm', encVar_outer (by omega) hm]
            simp only [outerT, abstract_ex, List.map_cons, abstract_sym, abstract_num, List.map_nil,
              List.length_cons, ex_inj, List.cons.injEq, num_inj, true_and, and_true]
            omega
  | .sort l, d => by simp [encX, sortT, abstract_ex, abstract_sym, abstract_encL]
  | .const c ls, d => by
      simp [encX, constT, abstract_ex, abstract_sym, abstract_encName, abstract_encL, Function.comp_def]
  | .app f a, d => by
      simp [encX, appT, abstract_ex, abstract_sym, abstract_encX fresh f d, abstract_encX fresh a d]
  | .lam a b, d => by
      simp [encX, lamT, abstract_ex, abstract_sym, abstract_bnd, abstract_encX fresh a d,
        abstract_encX fresh b (d + 1)]
  | .forallE a b, d => by
      simp [encX, piT, abstract_ex, abstract_sym, abstract_bnd, abstract_encX fresh a d,
        abstract_encX fresh b (d + 1)]
  | .letE a v b, d => by
      simp [encX, letT, abstract_ex, abstract_sym, abstract_bnd, abstract_encX fresh a d,
        abstract_encX fresh v d, abstract_encX fresh b (d + 1)]
  | .lit l, d => by simp [encX, abstract_encLit]
  | .proj t i s, d => by
      simp [encX, projT, abstract_ex, abstract_sym, abstract_num, abstract_encName,
        abstract_encX fresh s d]

theorem abstractT_encX {n : ℕ} {ns : List ℕ} (fresh : n ∉ ns) (e : Expr) :
    abstractT (fvar n) (encX (n :: ns) 0 e) = encX ns 1 e :=
  abstract_encX fresh e 0

/-- **Opening a binder's body is the specification's instantiation.** -/
theorem instantiate_encX (ns : List ℕ) (v : Expr) :
    ∀ (b : Expr) (d : ℕ), Term.instantiateAt d (encX ns 0 v) (encX ns (d + 1) b) = encX ns d (b.inst v d)
  | .bvar i, d => by
      rw [encX_bvar]
      simp only [Expr.inst, Expr.instVar]
      rcases Nat.lt_trichotomy i d with h | rfl | h
      · simp only [encVar_lt (by omega : i < d + 1), h, ↓reduceIte, encX_bvar, encVar_lt h,
          Term.instantiateAt]
      · simp only [encVar_lt (by omega : i < i + 1), Nat.lt_irrefl, ↓reduceIte, Term.instantiateAt]
        rw [lift_of_closed (closed_encX ns v)]
        have := encX_liftN ns v 0 i
        rw [Nat.zero_add] at this
        exact this.symm
      · have n1 : ¬ i < d := by omega
        have n2 : ¬ i = d := by omega
        simp only [n1, n2, ↓reduceIte, encX_bvar]
        have e1 : i - 1 - d = i - (d + 1) := by omega
        rcases encVar_cases ns (d + 1) i with ⟨hi, _⟩ | ⟨_, m, hm, em⟩ | ⟨_, hm, em⟩
        · omega
        · rw [em, instantiate_fvar, encVar_name (by omega) (by rw [e1]; exact hm)]
        · rw [em, encVar_outer (by omega) (by rw [e1]; exact hm)]
          simp only [outerT, instantiate_ex, List.map_cons, instantiate_sym, instantiate_num,
            List.map_nil, ex_inj, List.cons.injEq, num_inj, true_and, and_true]
          omega
  | .sort l, d => by simp [encX, sortT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_encL]
  | .const c ls, d => by
      simp [encX, constT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_encName,
        instantiate_encL, Function.comp_def]
  | .app f a, d => by
      simp [encX, appT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_encX ns v f d,
        instantiate_encX ns v a d]
  | .lam a b, d => by
      simp [encX, lamT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_bnd,
        instantiate_encX ns v a d, instantiate_encX ns v b (d + 1)]
  | .forallE a b, d => by
      simp [encX, piT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_bnd,
        instantiate_encX ns v a d, instantiate_encX ns v b (d + 1)]
  | .letE a w b, d => by
      simp [encX, letT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_bnd,
        instantiate_encX ns v a d, instantiate_encX ns v w d, instantiate_encX ns v b (d + 1)]
  | .lit l, d => by simp [encX, Expr.inst, instantiate_encLit]
  | .proj t i s, d => by
      simp [encX, projT, Expr.inst, instantiate_ex, instantiate_sym, instantiate_num,
        instantiate_encName, instantiate_encX ns v s d]

theorem openT_encX (ns : List ℕ) (b v : Expr) : openT (encX ns 1 b) (encX ns 0 v) = encX ns 0 (b.inst v) :=
  instantiate_encX ns v b 0

/-- **A name outside the context occurs in no encoded term.** -/
theorem occurs_encX {n : ℕ} {ns : List ℕ} (out : n ∉ ns) :
    ∀ (e : Expr) (d k : ℕ), occursAt (fvar n) k (encX ns d e) = false
  | .bvar i, d, k => by
      simp only [encX]
      rcases encVar_cases ns d i with ⟨_, e⟩ | ⟨_, m, hm, e⟩ | ⟨_, _, e⟩ <;> rw [e]
      · exact occurs_idx n k i
      · rw [occurs_fvar]
        have ne : m ≠ n := fun h => out (h ▸ List.mem_of_getElem? hm)
        simp [ne]
      · simp [outerT, occurs_ex, occurs_sym, occurs_num]
  | .sort l, d, k => by simp [encX, sortT, occurs_ex, occurs_sym, occurs_encL]
  | .const c ls, d, k => by simp [encX, constT, occurs_ex, occurs_sym, occurs_encName, occurs_encL]
  | .app f a, d, k => by
      simp [encX, appT, occurs_ex, occurs_sym, occurs_encX out f d k, occurs_encX out a d k]
  | .lam a b, d, k => by
      simp [encX, lamT, occurs_ex, occurs_sym, occurs_bnd, occurs_encX out a d k,
        occurs_encX out b (d + 1) (k + 1)]
  | .forallE a b, d, k => by
      simp [encX, piT, occurs_ex, occurs_sym, occurs_bnd, occurs_encX out a d k,
        occurs_encX out b (d + 1) (k + 1)]
  | .letE a v b, d, k => by
      simp [encX, letT, occurs_ex, occurs_sym, occurs_bnd, occurs_encX out a d k,
        occurs_encX out v d k, occurs_encX out b (d + 1) (k + 1)]
  | .lit l, d, k => by simp [encX, occurs_encLit]
  | .proj t i s, d, k => by
      simp [encX, projT, occurs_ex, occurs_sym, occurs_num, occurs_encName, occurs_encX out s d k]

/-! ## Contexts -/

theorem occurs_encCtxX {n : ℕ} : ∀ {ns : List ℕ} (Γ : List LocalDecl), n ∉ ns → ∀ k,
    occursAt (fvar n) k (encCtxX ns Γ) = false
  | [], _, _, k => by simp [encCtxX, nilT, occurs_ex, occurs_sym]
  | _ :: _, [], _, k => by simp [encCtxX, nilT, occurs_ex, occurs_sym]
  | m :: ns, .cdecl a :: Γ, out, k => by
      have ne : m ≠ n := fun h => out (h ▸ List.mem_cons_self)
      have out' : n ∉ ns := fun h => out (List.mem_cons_of_mem _ h)
      simp [encCtxX, snocT, occurs_ex, occurs_sym, occurs_fvar, ne, occurs_encCtxX Γ out' k,
        occurs_encX out' a 0 k]
  | m :: ns, .ldecl a v :: Γ, out, k => by
      have ne : m ≠ n := fun h => out (h ▸ List.mem_cons_self)
      have out' : n ∉ ns := fun h => out (List.mem_cons_of_mem _ h)
      simp [encCtxX, snocLetT, occurs_ex, occurs_sym, occurs_fvar, ne, occurs_encCtxX Γ out' k,
        occurs_encX out' a 0 k, occurs_encX out' v 0 k]

/-- **Every name of the context occurs in it.** -/
theorem occurs_encCtxX_mem {m : ℕ} : ∀ {ns : List ℕ} {Γ : List LocalDecl}, ns.length = Γ.length →
    m ∈ ns → occursAt (fvar m) 0 (encCtxX ns Γ) = true
  | [], _, _, h => by simp at h
  | _ :: _, [], len, _ => by simp at len
  | n :: ns, .cdecl a :: Γ, len, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [encCtxX, snocT, occurs_ex, List.any_cons, occurs_sym, occurs_fvar, Bool.false_or,
        List.any_nil, Bool.or_false]
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · rw [occurs_encCtxX_mem len h]
        simp
  | n :: ns, .ldecl a v :: Γ, len, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [encCtxX, snocLetT, occurs_ex, List.any_cons, occurs_sym, occurs_fvar, Bool.false_or,
        List.any_nil, Bool.or_false]
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · rw [occurs_encCtxX_mem len h]
        simp

/-- **A fresh name is absent from the context.** -/
theorem absent_encCtxX {n : ℕ} {ns : List ℕ} (Γ : List LocalDecl) (out : n ∉ ns) :
    absentOk (fvar n) (encCtxX ns Γ) = true := by
  simp [absentOk, occursIn, occurs_encCtxX Γ out 0]

/-- **A name absent from the context is fresh for it.** -/
theorem fresh_of_absentX {n : ℕ} {ns : List ℕ} {Γ : List LocalDecl} (len : ns.length = Γ.length)
    (h : absentOk (fvar n) (encCtxX ns Γ) = true) : n ∉ ns := by
  intro m
  have := occurs_encCtxX_mem len m
  simp [absentOk, occursIn, this] at h

/-! ## Application spines -/

theorem appsT_append (h : Tm) (as bs : List Tm) : appsT h (as ++ bs) = appsT (appsT h as) bs := by
  induction as generalizing h with
  | nil => rfl
  | cons a as ih => exact ih (appT h a)

/-- **An application spine encodes as a spine.** -/
theorem encX_appN (ns : List ℕ) (d : ℕ) : ∀ (e : Expr) (es : List Expr),
    encX ns d (e.appN es) = appsT (encX ns d e) (es.map (encX ns d))
  | _, [] => rfl
  | e, a :: as => by
      simp only [Expr.appN, List.map_cons, appsT]
      exact encX_appN ns d (e.app a) as

/-! ## Injectivity and inversion -/

/-- **In distinct names the encoding is injective.** -/
theorem encX_inj {ns : List ℕ} (nodup : ns.Nodup) {e₁ : Expr} :
    ∀ {e₂ : Expr} {d : ℕ}, encX ns d e₁ = encX ns d e₂ → e₁ = e₂ := by
  induction e₁ with
  | bvar i =>
      intro e₂ d h
      cases e₂ with
      | bvar j => rw [encVar_inj nodup h]
      | _ => exact absurd h (encVar_ne (by decide) _)
  | sort l =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case sort l' =>
        simp only [encX, sortT, ex_inj, List.cons.injEq, true_and, and_true] at h
        rw [encL_inj h]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | const c ls =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case const c' ls' =>
        simp only [encX, constT, ex_inj, List.cons.injEq, true_and, and_true] at h
        rw [encName_inj h.1, encL_list_inj h.2]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | app f a ihf iha =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case app f' a' =>
        simp only [encX, appT, ex_inj, List.cons.injEq, true_and, and_true] at h
        rw [ihf h.1, iha h.2]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | lam a b iha ihb =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case lam a' b' =>
        simp only [encX, lamT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
          Fields.cons.injEq] at h
        rw [iha h.1, ihb h.2]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | forallE a b iha ihb =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case forallE a' b' =>
        simp only [encX, piT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
          Fields.cons.injEq] at h
        rw [iha h.1, ihb h.2]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | letE a v b iha ihv ihb =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case letE a' v' b' =>
        simp only [encX, letT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
          Fields.cons.injEq] at h
        rw [ihv h.1, iha h.2.1, ihb h.2.2]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | lit l =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case lit l' =>
        simp only [encX, encLit, ex_inj, List.cons.injEq, true_and, and_true] at h
        rw [litVal_inj h]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h
  | proj t i s ihs =>
      intro e₂ d h
      cases e₂
      case bvar j => exact absurd h.symm (encVar_ne (by decide) _)
      case proj t' i' s' =>
        simp only [encX, projT, ex_inj, List.cons.injEq, true_and, and_true, num_inj] at h
        rw [encName_inj h.1, h.2.1, ihs h.2.2]
      all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h

/-- An encoded sort is the encoding of a sort. -/
theorem encX_eq_sortT {ns : List ℕ} {d : ℕ} {e : Expr} {L : Tm} (h : encX ns d e = sortT L) :
    ∃ l, e = .sort l ∧ L = encL l := by
  cases e
  case bvar i => exact absurd h (encVar_ne (by decide) _)
  case sort l =>
    simp only [encX, sortT, ex_inj, List.cons.injEq, true_and, and_true] at h
    exact ⟨l, rfl, h.symm⟩
  all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h

/-- An encoded product is the encoding of a product. -/
theorem encX_eq_piT {ns : List ℕ} {d : ℕ} {e : Expr} {A B : Tm} (h : encX ns d e = piT A B) :
    ∃ a b, e = .forallE a b ∧ A = encX ns d a ∧ B = encX ns (d + 1) b := by
  cases e
  case bvar i => exact absurd h (encVar_ne (by decide) _)
  case forallE a b =>
    simp only [encX, piT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
      Fields.cons.injEq] at h
    exact ⟨a, b, rfl, h.1.symm, h.2.symm⟩
  all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h

/-- An encoded application is the encoding of an application. -/
theorem encX_eq_appT {ns : List ℕ} {d : ℕ} {e : Expr} {F A : Tm} (h : encX ns d e = appT F A) :
    ∃ f a, e = .app f a ∧ F = encX ns d f ∧ A = encX ns d a := by
  cases e
  case bvar i => exact absurd h (encVar_ne (by decide) _)
  case app f a =>
    simp only [encX, appT, ex_inj, List.cons.injEq, true_and, and_true] at h
    exact ⟨f, a, rfl, h.1.symm, h.2.symm⟩
  all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h

/-- An encoded constant is the encoding of a constant; its level list is one value. -/
theorem encX_eq_const {ns : List ℕ} {d : ℕ} {e : Expr} {C L : Tm}
    (h : encX ns d e = ex [sym "lean:const", C, L]) :
    ∃ c ls, e = .const c ls ∧ C = encName c ∧ L = ex (ls.map encL) := by
  cases e
  case bvar i => exact absurd h (encVar_ne (by decide) _)
  case const c ls =>
    simp only [encX, constT, ex_inj, List.cons.injEq, true_and, and_true] at h
    exact ⟨c, ls, rfl, h.1.symm, h.2.symm⟩
  all_goals simp [encX, sortT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h

/-- An encoded projection is the encoding of a projection. -/
theorem encX_eq_projT {ns : List ℕ} {d : ℕ} {e : Expr} {C S : Tm} {i : ℕ} (h : encX ns d e = projT C i S) :
    ∃ t s, e = .proj t i s ∧ C = encName t ∧ S = encX ns d s := by
  cases e
  case bvar i => exact absurd h (encVar_ne (by decide) _)
  case proj t j s =>
    simp only [encX, projT, ex_inj, List.cons.injEq, true_and, and_true, num_inj] at h
    obtain ⟨h1, rfl, h3⟩ := h
    exact ⟨t, s, rfl, h1.symm, h3.symm⟩
  all_goals simp [encX, sortT, constT, appT, lamT, piT, letT, encLit, projT, ex_inj, sym_inj] at h

/-- **An encoded spine is the encoding of a spine.** -/
theorem encX_eq_appsT {ns : List ℕ} {d : ℕ} : ∀ {AS : List Tm} {H : Tm} {e : Expr},
    encX ns d e = appsT H AS → ∃ e₀ es, e = e₀.appN es ∧ H = encX ns d e₀ ∧ AS = es.map (encX ns d)
  | [], _, e, h => ⟨e, [], rfl, h.symm, rfl⟩
  | A :: AS, H, e, h => by
      obtain ⟨e₁, es, rfl, h₁, rfl⟩ := encX_eq_appsT (AS := AS) (H := appT H A) h
      obtain ⟨f, a, rfl, rfl, rfl⟩ := encX_eq_appT h₁.symm
      exact ⟨f, a :: es, rfl, rfl, rfl⟩

/-- An encoded spine of a constant at a level list. -/
theorem encX_eq_constSpine {ns : List ℕ} {d : ℕ} {e : Expr} {C L : Tm} {AS : List Tm}
    (h : encX ns d e = appsT (ex [sym "lean:const", C, L]) AS) :
    ∃ c ls es, e = (Expr.const c ls).appN es ∧ C = encName c ∧ L = ex (ls.map encL) ∧
      AS = es.map (encX ns d) := by
  obtain ⟨e₀, es, rfl, h₀, rfl⟩ := encX_eq_appsT h
  obtain ⟨c, ls, rfl, rfl, rfl⟩ := encX_eq_const h₀.symm
  exact ⟨c, ls, es, rfl, rfl, rfl, rfl⟩

/-! ## Patterns -/

theorem inst_appsP {σ : Subst ℕ Tm} : ∀ {ps : List Pat} {h : Pat} {H : Tm} {AS : List Tm},
    h.inst σ = some H → ps.mapM (TreePat.inst σ) = some AS → (appsP h ps).inst σ = some (appsT H AS)
  | [], h, H, AS, hh, hps => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hps
      subst hps
      exact hh
  | p :: ps, h, H, AS, hh, hps => by
      cases hp : p.inst σ with
      | none => simp [List.mapM_cons, hp] at hps
      | some P =>
          cases hq : ps.mapM (TreePat.inst σ) with
          | none => simp [List.mapM_cons, hp, hq] at hps
          | some AS' =>
              simp only [List.mapM_cons, hp, hq, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at hps
              subst hps
              exact inst_appsP (h := appP h p) (H := appT H P)
                (by simp [appP, inst_pex, inst_psym, hh, hp, appT]) hq

theorem inst_litP (σ : Subst ℕ Tm) (l : _root_.Lean.Literal) : (litP l).inst σ = some (encLit l) := by
  cases l <;> simp [litP, litValP, encLit, litVal, inst_pex, inst_psym, inst_pnum, inst_pstr]

/-- **A closed term of a declaration instantiates to the encoding of `Expr.instL`**, under the
binders it is read under. -/
theorem inst_patX {σ : Subst ℕ Tm} {off : ℕ} {ls : List VLevel} (args : LevelArgs σ off ls)
    (ns : List ℕ) : ∀ (e : Expr) (d : ℕ), e.ClosedN d →
      (patX off ls.length e).inst σ = some (encX ns d (e.instL ls))
  | .bvar i, d, h => by
      simp only [Expr.ClosedN] at h
      simp [patX, Expr.instL, encX, inst_idx, encVar_lt h]
  | .sort l, d, _ => by
      simp [patX, sortP, Expr.instL, encX, sortT, inst_pex, inst_psym, inst_patL args l]
  | .const c us, d, _ => by
      simp [patX, constP, Expr.instL, encX, constT, inst_pex, inst_psym, inst_nameP,
        inst_patL_map args us, List.map_map, Function.comp_def]
  | .app f a, d, h => by
      simp only [Expr.ClosedN] at h
      simp [patX, appP, Expr.instL, encX, appT, inst_pex, inst_psym, inst_patX args ns f d h.1,
        inst_patX args ns a d h.2]
  | .lam a b, d, h => by
      simp only [Expr.ClosedN] at h
      simp [patX, lamP, Expr.instL, encX, lamT, inst_pex, inst_psym, inst_pbnd,
        inst_patX args ns a d h.1, inst_patX args ns b (d + 1) h.2]
  | .forallE a b, d, h => by
      simp only [Expr.ClosedN] at h
      simp [patX, piP, Expr.instL, encX, piT, inst_pex, inst_psym, inst_pbnd,
        inst_patX args ns a d h.1, inst_patX args ns b (d + 1) h.2]
  | .letE a v b, d, h => by
      simp only [Expr.ClosedN] at h
      simp [patX, letP, Expr.instL, encX, letT, inst_pex, inst_psym, inst_pbnd,
        inst_patX args ns a d h.1, inst_patX args ns v d h.2.1, inst_patX args ns b (d + 1) h.2.2]
  | .lit l, d, _ => by simp [patX, Expr.instL, encX, inst_litP]
  | .proj t i s, d, h => by
      simp only [Expr.ClosedN] at h
      simp [patX, projP, Expr.instL, encX, projT, inst_pex, inst_psym, inst_pnum, inst_nameP,
        inst_patX args ns s d h]

/-- A closed term without universe parameters instantiates to its encoding. -/
theorem inst_patX_closed (σ : Subst ℕ Tm) (ns : List ℕ) {e : Expr} (h : e.ClosedN 0)
    (hl : e.instL [] = e) : (patX 0 0 e).inst σ = some (encX ns 0 e) := by
  have := inst_patX (σ := σ) (off := 0) (ls := []) (fun i hi => absurd hi (Nat.not_lt_zero _)) ns e 0 h
  rw [hl] at this
  exact this

theorem inst_vlookupJ_of {σ : Subst ℕ Tm} {g x v t : Pat} {G X V T : Tm} (hg : g.inst σ = some G)
    (hx : x.inst σ = some X) (hv : v.inst σ = some V) (ht : t.inst σ = some T) :
    (vlookupJ g x v t).inst σ = some (vlookupT G X V T) := by
  simp [vlookupJ, pjd, inst_pex, inst_psym, hg, hx, hv, ht, vlookupT, jd]

theorem inst_fstepJ_of {σ : Subst ℕ Tm} {g r p l : Pat} {G R P L : Tm} (hg : g.inst σ = some G)
    (hr : r.inst σ = some R) (hp : p.inst σ = some P) (hl : l.inst σ = some L) :
    (fstepJ g r p l).inst σ = some (fstepT G R P L) := by
  simp [fstepJ, pjd, inst_pex, inst_psym, hg, hr, hp, hl, fstepT, jd]

theorem inst_levelZeroJ_of {σ : Subst ℕ Tm} {l : Pat} {L : Tm} (hl : l.inst σ = some L) :
    (levelZeroJ l).inst σ = some (levelZeroT L) := by
  simp [levelZeroJ, pjd, inst_pex, inst_psym, hl, levelZeroT, jd]

theorem inst_neverPropJ_of {σ : Subst ℕ Tm} {l : Pat} {L : Tm} (hl : l.inst σ = some L) :
    (neverPropJ l).inst σ = some (neverPropT L) := by
  simp [neverPropJ, pjd, inst_pex, inst_psym, hl, neverPropT, jd]

theorem inst_projP_of {σ : Subst ℕ Tm} {c s : Pat} {C S : Tm} (i : ℕ) (hc : c.inst σ = some C)
    (hs : s.inst σ = some S) : (projP c i s).inst σ = some (projT C i S) := by
  simp [projP, inst_pex, inst_psym, inst_pnum, hc, hs, projT]

theorem inst_constLP_of {σ : Subst ℕ Tm} {c : Name} {l : Pat} {L : Tm} (hl : l.inst σ = some L) :
    (constLP (nameP c) l).inst σ = some (ex [sym "lean:const", encName c, L]) := by
  simp [constLP, inst_pex, inst_psym, inst_nameP, hl]

end Terms

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
