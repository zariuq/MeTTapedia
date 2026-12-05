module

public import Mettapedia.Logic.Relation.Normalization

/-!
# Polymorphic Beta/Eta Confluence (`β + tβ + η + tη`)

Shared untyped / type-erased confluence theory for two-binder λ-calculi with term
abstraction/application (`β`, `η`), type abstraction/application (`tβ`, `tη`), and
parametric passive constructors (atoms, unary/binary connectives, term/type binders).

Why this module lives alongside `Mettapedia.Logic.HOL.BetaEtaConfluence`:
`Mettapedia.Logic.HOL.BetaEtaConfluence` proves confluence for intrinsically simply-typed
Church HOL terms via Newman's lemma from strong normalization (`BetaEtaNormalization`).
Polymorphic / type-erased terms (such as Megalodon's erased kernel terms) admit untyped
non-terminating terms and two interacting binder spaces (`β + tβ + η + tη`), so strong
normalization does not hold globally. This module proves unconditional confluence by
Takahashi's complete-development method for parallel `β + tβ` reduction, reflexive-diamond
confluence for single-step `η + tη` contraction, and Hindley-Rosen commutation between them.

Any calculus instantiating `TypeOps Tp` (including `TypeOps.unit` for monomorphic / Church
HOL erasures and de Bruijn polymorphic type syntaxes such as Megalodon's `Tp`) inherits
the entire shifting/substitution algebra, Church-Rosser theorem, normal-form uniqueness,
and conversion congruence lemmas without duplicating confluence proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.PolymorphicBetaEtaConfluence

open _root_.Relation
open Mettapedia.Logic.Relation

universe u v w1 w2 w3 w4

/-! ## Section 1: Abstract Relation Commutation and Hindley-Rosen Confluence -/

/-- Generic strip lemma for commutation: if `R` and `S` satisfy the one-sided commutation
square `R u a → S u b → ∃ c, ReflTransGen S a c ∧ R b c`, then `ReflTransGen R` and
`ReflTransGen S` commute. -/
theorem commute_star {α : Type u} {R S : α → α → Prop}
    (hcomm : ∀ {u a b}, R u a → S u b → ∃ c, ReflTransGen S a c ∧ R b c) :
    ∀ {u a b}, ReflTransGen R u a → ReflTransGen S u b →
      ∃ c, ReflTransGen S a c ∧ ReflTransGen R b c := by
  have stripS : ∀ {u a b}, R u a → ReflTransGen S u b →
      ∃ c, ReflTransGen S a c ∧ R b c := by
    intro u a b hr hs
    induction hs generalizing a with
    | refl => exact ⟨a, .refl, hr⟩
    | tail _ hstep ih =>
      obtain ⟨c1, hc1s, hc1r⟩ := ih hr
      obtain ⟨c2, hc2s, hc2r⟩ := hcomm hc1r hstep
      exact ⟨c2, ReflTransGen.trans hc1s hc2s, hc2r⟩
  intro u a b hr hs
  induction hr generalizing b with
  | refl => exact ⟨b, hs, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨c1, hc1s, hc1r⟩ := ih hs
    obtain ⟨c2, hc2s, hc2r⟩ := stripS hstep hc1s
    exact ⟨c2, hc2s, .tail hc1r hc2r⟩

/-- A relation satisfying the reflexive diamond property is confluent. -/
theorem confluent_of_reflDiamond {α : Type u} {R : α → α → Prop}
    (hdiam : ∀ {u a b}, R u a → R u b → ∃ c, (a = c ∨ R a c) ∧ (b = c ∨ R b c)) :
    Confluent R := fun _ _ _ h1 h2 =>
  church_rosser (fun _ _ _ rab rac => by
    obtain ⟨c, hc1, hc2⟩ := hdiam rab rac
    exact ⟨c, hc1.elim (fun e => e ▸ .refl) .single, hc2.elim (fun e => e ▸ .refl) .single⟩) h1 h2

/-- Hindley-Rosen lemma: the union of two confluent relations whose reflexive-transitive
closures commute is confluent. -/
theorem hindley_rosen {α : Type u} {R S : α → α → Prop}
    (hR : Confluent R) (hS : Confluent S)
    (hComm : ∀ {x y z : α}, ReflTransGen R x y → ReflTransGen S x z →
      ∃ w, ReflTransGen S y w ∧ ReflTransGen R z w) :
    Confluent (fun x y => R x y ∨ S x y) := by
  intro u a b ha hb
  let U : α → α → Prop := fun x y => ReflTransGen R x y ∨ ReflTransGen S x y
  have hUDiam : ∀ x y z : α, U x y → U x z →
      ∃ w, ReflGen U y w ∧ ReflTransGen U z w := by
    intro x y z hxy hxz
    rcases hxy with hy | hy <;> rcases hxz with hz | hz
    · obtain ⟨w, h1, h2⟩ := hR x y z hy hz
      exact ⟨w, .single (Or.inl h1), .single (Or.inl h2)⟩
    · obtain ⟨w, h1, h2⟩ := hComm hy hz
      exact ⟨w, .single (Or.inr h1), .single (Or.inl h2)⟩
    · obtain ⟨w, h1, h2⟩ := hComm hz hy
      exact ⟨w, .single (Or.inl h2), .single (Or.inr h1)⟩
    · obtain ⟨w, h1, h2⟩ := hS x y z hy hz
      exact ⟨w, .single (Or.inr h1), .single (Or.inr h2)⟩
  have toU : ∀ {x y : α}, ReflTransGen (fun p q => R p q ∨ S p q) x y → ReflTransGen U x y :=
    fun h => ReflTransGen.mono
      (fun _ _ hs => hs.elim (fun h => Or.inl (.single h)) (fun h => Or.inr (.single h))) _ _ h
  have fromU : ∀ {x y : α}, ReflTransGen U x y → ReflTransGen (fun p q => R p q ∨ S p q) x y := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      rcases hstep with hr | hs
      · exact ReflTransGen.trans ih (ReflTransGen.mono (fun _ _ s => Or.inl s) _ _ hr)
      · exact ReflTransGen.trans ih (ReflTransGen.mono (fun _ _ s => Or.inr s) _ _ hs)
  obtain ⟨c, h1, h2⟩ := church_rosser hUDiam (toU ha) (toU hb)
  exact ⟨c, fromU h1, fromU h2⟩

/-- An element is reflexive-normal under `r` when every step out of it is reflexive.
This suits relations containing a reflexive parallel reduction alongside irreflexive steps. -/
def IsReflNormal {α : Type u} (r : α → α → Prop) (u : α) : Prop :=
  ∀ v, r u v → v = u

theorem isReflNormal_star_eq {α : Type u} {r : α → α → Prop} {u v : α}
    (hn : IsReflNormal r u) (h : ReflTransGen r u v) : v = u := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => subst ih; exact hn _ hstep

theorem eqvGen_reflNormal_eq {α : Type u} {r : α → α → Prop} (hconf : Confluent r)
    {a b : α} (hconv : EqvGen r a b) (ha : IsReflNormal r a) (hb : IsReflNormal r b) :
    a = b := by
  obtain ⟨c, hac, hbc⟩ := hconf.eqvGen_iff_join.mp hconv
  exact (isReflNormal_star_eq ha hac).symm.trans (isReflNormal_star_eq hb hbc)

/-! ## Section 2: Abstract De Bruijn Type Algebra (`TypeOps`) -/

/-- De Bruijn type shifting and instantiation algebra needed for `tβ` and `tη`. -/
structure TypeOps (Tp : Type v) where
  var0 : Tp
  shift : Nat → Nat → Tp → Tp
  inst : Nat → Tp → Tp → Tp
  shift_zero : ∀ c t, shift c 0 t = t
  shift_comm : ∀ {c1 c2 k1 k2}, c1 ≤ c2 → ∀ t,
    shift (c2 + k1) k2 (shift c1 k1 t) = shift c1 k1 (shift c2 k2 t)
  inst_shift_cancel : ∀ d u t, inst d u (shift d 1 t) = t
  inst_var0_shift1 : ∀ d t, inst d var0 (shift (d + 1) 1 t) = t
  shift_inst_ge : ∀ {c d k}, c ≤ d → ∀ u t,
    shift c k (inst d u t) = inst (d + k) u (shift c k t)
  shift_inst_le : ∀ {c d k}, d ≤ c → ∀ u t,
    shift c k (inst d u t) = inst d (shift (c - d) k u) (shift (c + 1) k t)
  inst_inst : ∀ {d1 d2}, d1 ≤ d2 → ∀ u v t,
    inst d2 u (inst d1 v t) = inst d1 (inst (d2 - d1) u v) (inst (d2 + 1) u t)
  shift_eq_shift_inv : ∀ {c1 c2 k2}, c1 ≤ c2 → ∀ {a b},
    shift c1 1 a = shift (c2 + 1) k2 b → ∃ t0, a = shift c2 k2 t0 ∧ b = shift c1 1 t0
  shift_var0_lt : ∀ c k, shift (c + 1) k var0 = var0
  shift_var0_eq : ∀ {c k t}, shift (c + 1) k t = var0 → t = var0
  inst_var0_gt : ∀ d u, inst (d + 1) u var0 = var0
  inst_var0_zero : ∀ u, inst 0 u var0 = u

/-- Degenerate `TypeOps` on `Unit`, for monomorphic / simply-typed calculi whose type
annotations are erased to `Unit`. -/
def TypeOps.unit : TypeOps Unit where
  var0 := ()
  shift := fun _ _ _ => ()
  inst := fun _ _ _ => ()
  shift_zero := fun _ _ => rfl
  shift_comm := fun _ _ => rfl
  inst_shift_cancel := fun _ _ _ => rfl
  inst_var0_shift1 := fun _ _ => rfl
  shift_inst_ge := fun _ _ _ => rfl
  shift_inst_le := fun _ _ _ => rfl
  inst_inst := fun _ _ _ _ => rfl
  shift_eq_shift_inv := by intro _ _ _ _ _ _ _; exact ⟨(), rfl, rfl⟩
  shift_var0_lt := fun _ _ => rfl
  shift_var0_eq := fun _ => rfl
  inst_var0_gt := fun _ _ => rfl
  inst_var0_zero := fun _ => rfl

/-! ## Section 3: Parametric Polymorphic Terms (`PolyTm`) and De Bruijn Algebra -/

/-- Parametric type-erased polymorphic terms supporting `β`, `tβ`, `η`, `tη`, and
arbitrary passive unary, binary, term-binding, and type-binding constructors. -/
inductive PolyTm (Atom : Type u) (Tp : Type v)
    (UnaryOp : Type w1) (BinOp : Type w2) (BindOp : Type w3) (TBindOp : Type w4)
  | db (i : Nat)
  | atom (a : Atom)
  | app (f x : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  | lam (b : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  | typeApp (f : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp) (a : Tp)
  | typeLam (b : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  | unary (op : UnaryOp) (p : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  | bin (op : BinOp) (p q : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  | bind (op : BindOp) (a : Tp) (b : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  | tbind (op : TBindOp) (b : PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp)
  deriving DecidableEq, Repr

section PolyAlgebra

variable {Atom : Type u} {Tp : Type v}
  {UnaryOp : Type w1} {BinOp : Type w2} {BindOp : Type w3} {TBindOp : Type w4}

local notation "PTm" => PolyTm Atom Tp UnaryOp BinOp BindOp TBindOp

/-- Shift free term de Bruijn indices `≥ c` up by `k`. -/
def pshift (c k : Nat) : PTm → PTm
  | .db i => .db (if i < c then i else k + i)
  | .atom a => .atom a
  | .app f x => .app (pshift c k f) (pshift c k x)
  | .lam b => .lam (pshift (c + 1) k b)
  | .typeApp f a => .typeApp (pshift c k f) a
  | .typeLam b => .typeLam (pshift c k b)
  | .unary op p => .unary op (pshift c k p)
  | .bin op p q => .bin op (pshift c k p) (pshift c k q)
  | .bind op a b => .bind op a (pshift (c + 1) k b)
  | .tbind op b => .tbind op (pshift c k b)

/-- Shift free type de Bruijn indices `≥ c` up by `k`. -/
def ptshift (T : TypeOps Tp) (c k : Nat) : PTm → PTm
  | .db i => .db i
  | .atom a => .atom a
  | .app f x => .app (ptshift T c k f) (ptshift T c k x)
  | .lam b => .lam (ptshift T c k b)
  | .typeApp f a => .typeApp (ptshift T c k f) (T.shift c k a)
  | .typeLam b => .typeLam (ptshift T (c + 1) k b)
  | .unary op p => .unary op (ptshift T c k p)
  | .bin op p q => .bin op (ptshift T c k p) (ptshift T c k q)
  | .bind op a b => .bind op (T.shift c k a) (ptshift T c k b)
  | .tbind op b => .tbind op (ptshift T (c + 1) k b)

/-- Instantiate term de Bruijn variable `d` with `n` (shifting `n` across type binders). -/
def pinst (T : TypeOps Tp) (d : Nat) (n : PTm) : PTm → PTm
  | .db i =>
    if i < d then .db i
    else if i = d then pshift 0 d n
    else .db (i - 1)
  | .atom a => .atom a
  | .app f x => .app (pinst T d n f) (pinst T d n x)
  | .lam b => .lam (pinst T (d + 1) n b)
  | .typeApp f a => .typeApp (pinst T d n f) a
  | .typeLam b => .typeLam (pinst T d (ptshift T 0 1 n) b)
  | .unary op p => .unary op (pinst T d n p)
  | .bin op p q => .bin op (pinst T d n p) (pinst T d n q)
  | .bind op a b => .bind op a (pinst T (d + 1) n b)
  | .tbind op b => .tbind op (pinst T d (ptshift T 0 1 n) b)

/-- Instantiate type de Bruijn variable `d` with `t`. -/
def ptinst (T : TypeOps Tp) (d : Nat) (t : Tp) : PTm → PTm
  | .db i => .db i
  | .atom a => .atom a
  | .app f x => .app (ptinst T d t f) (ptinst T d t x)
  | .lam b => .lam (ptinst T d t b)
  | .typeApp f a => .typeApp (ptinst T d t f) (T.inst d t a)
  | .typeLam b => .typeLam (ptinst T (d + 1) t b)
  | .unary op p => .unary op (ptinst T d t p)
  | .bin op p q => .bin op (ptinst T d t p) (ptinst T d t q)
  | .bind op a b => .bind op (T.inst d t a) (ptinst T d t b)
  | .tbind op b => .tbind op (ptinst T (d + 1) t b)

/-- Strict upper bound on free term de Bruijn variables. -/
def pfv : PTm → Nat
  | .db i => i + 1
  | .atom _ => 0
  | .app f x => max (pfv f) (pfv x)
  | .lam b => pfv b - 1
  | .typeApp f _ => pfv f
  | .typeLam b => pfv b
  | .unary _ p => pfv p
  | .bin _ p q => max (pfv p) (pfv q)
  | .bind _ _ b => pfv b - 1
  | .tbind _ b => pfv b

private theorem ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

theorem pinst_pfv_noop (T : TypeOps Tp) {d : Nat} {n m : PTm} (h : pfv m ≤ d) :
    pinst T d n m = m := by
  induction m generalizing d n with
  | db i =>
    simp only [pfv] at h
    have hlt : i < d := by omega
    simp [pinst, hlt]
  | atom _ => rfl
  | app f x ihf ihx =>
    simp only [pfv, Nat.max_le] at h
    simp [pinst, ihf h.1, ihx h.2]
  | lam b ih =>
    simp only [pfv] at h
    simp [pinst, ih (d := d + 1) (by omega)]
  | typeApp f _ ih =>
    simp only [pfv] at h
    simp [pinst, ih h]
  | typeLam b ih =>
    simp only [pfv] at h
    simp [pinst, ih h]
  | unary _ p ih =>
    simp only [pfv] at h
    simp [pinst, ih h]
  | bin _ p q ihp ihq =>
    simp only [pfv, Nat.max_le] at h
    simp [pinst, ihp h.1, ihq h.2]
  | bind _ _ b ih =>
    simp only [pfv] at h
    simp [pinst, ih (d := d + 1) (by omega)]
  | tbind _ b ih =>
    simp only [pfv] at h
    simp [pinst, ih h]

@[simp] theorem pshift_zero (c : Nat) (m : PTm) : pshift c 0 m = m := by
  induction m generalizing c with
  | db i =>
    simp only [pshift]
    split <;> simp
  | _ => simp [pshift, *]

@[simp] theorem ptshift_zero (T : TypeOps Tp) (c : Nat) (m : PTm) : ptshift T c 0 m = m := by
  induction m generalizing c <;> simp [ptshift, T.shift_zero, *]

theorem pshift_le_add {c1 c2 k1 k2 : Nat} (h1 : c1 ≤ c2) (h2 : c2 ≤ c1 + k1) (m : PTm) :
    pshift c2 k2 (pshift c1 k1 m) = pshift c1 (k1 + k2) m := by
  induction m generalizing c1 c2 with
  | db i =>
    simp only [pshift]
    by_cases hi : i < c1
    · have hi2 : i < c2 := by omega
      simp [hi, hi2]
    · have hi2 : ¬ k1 + i < c2 := by omega
      simp only [hi, hi2, ite_false]
      exact congrArg PolyTm.db (by omega)
  | lam b ih =>
    simp only [pshift, PolyTm.lam.injEq]
    exact ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) (by omega)
  | bind op a b ih =>
    simp only [pshift, PolyTm.bind.injEq, true_and]
    exact ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) (by omega)
  | _ => simp [pshift, *]

theorem pshift_comm {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (m : PTm) :
    pshift (c2 + k1) k2 (pshift c1 k1 m) = pshift c1 k1 (pshift c2 k2 m) := by
  induction m generalizing c1 c2 with
  | db i =>
    simp only [pshift]
    by_cases h1 : i < c1
    · have h2 : i < c2 := by omega
      have h3 : i < c2 + k1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : i < c2
      · have h3 : k1 + i < c2 + k1 := by omega
        rw [ite_eq_right h1, ite_eq_left h3, ite_eq_left h2, ite_eq_right h1]
      · have h3 : ¬ k1 + i < c2 + k1 := by omega
        have h4 : ¬ k2 + i < c1 := by omega
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h2, ite_eq_right h4]
        exact congrArg PolyTm.db (by omega)
  | lam b ih =>
    simp only [pshift, PolyTm.lam.injEq]
    simpa [Nat.add_right_comm] using ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
  | bind op a b ih =>
    simp only [pshift, PolyTm.bind.injEq, true_and]
    simpa [Nat.add_right_comm] using ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
  | _ => simp [pshift, *]

theorem pshift_ptshift (T : TypeOps Tp) (c1 k1 c2 k2 : Nat) (m : PTm) :
    pshift c1 k1 (ptshift T c2 k2 m) = ptshift T c2 k2 (pshift c1 k1 m) := by
  induction m generalizing c1 c2 with
  | db i => simp only [pshift, ptshift]
  | _ => simp [pshift, ptshift, *]

theorem pinst_pshift_cancel (T : TypeOps Tp) (d : Nat) (n m : PTm) :
    pinst T d n (pshift d 1 m) = m := by
  induction m generalizing d n with
  | db i =>
    simp only [pshift, pinst]
    by_cases h1 : i < d
    · simp [h1]
    · have h2 : ¬ 1 + i < d := by omega
      have h3 : ¬ 1 + i = d := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      exact congrArg PolyTm.db (by omega)
  | _ => simp [pshift, pinst, *]

theorem pshift0_injective (T : TypeOps Tp) {a b : PTm} (h : pshift 0 1 a = pshift 0 1 b) : a = b := by
  have := congrArg (pinst T 0 (.db 0)) h
  simpa [pinst_pshift_cancel] using this

theorem pinst_db0_pshift1_gen (T : TypeOps Tp) (d : Nat) (m : PTm) :
    pinst T d (.db 0) (pshift (d + 1) 1 m) = m := by
  induction m generalizing d with
  | db i =>
    simp only [pshift, pinst]
    by_cases h1 : i < d
    · have h2 : i < d + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i = d
      · have h3 : i < d + 1 := by omega
        rw [ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]
        simp only [Nat.not_lt_zero, ite_false]
        exact congrArg PolyTm.db (by omega)
      · have h3 : ¬ i < d + 1 := by omega
        have h4 : ¬ 1 + i < d := by omega
        have h5 : ¬ 1 + i = d := by omega
        rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
        exact congrArg PolyTm.db (by omega)
  | typeLam b ih =>
    simp only [pshift, pinst, ptshift]
    exact congrArg PolyTm.typeLam (ih d)
  | tbind op b ih =>
    simp only [pshift, pinst, ptshift]
    exact congrArg (PolyTm.tbind op) (ih d)
  | _ => simp [pshift, pinst, *]

theorem pshift_pinst_ge (T : TypeOps Tp) {c d k : Nat} (hle : c ≤ d) (n m : PTm) :
    pshift c k (pinst T d n m) = pinst T (d + k) n (pshift c k m) := by
  induction m generalizing c d n with
  | db i =>
    simp only [pshift, pinst]
    by_cases h1 : i < c
    · have h2 : i < d := by omega
      have h3 : i < d + k := by omega
      simp [h1, h2, h3, pshift]
    · by_cases h2 : i < d
      · have h3 : k + i < d + k := by omega
        simp [h1, h2, h3, pshift]
      · by_cases h3 : i = d
        · have h4 : ¬ k + i < d + k := by omega
          have h5 : k + i = d + k := by omega
          rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right h1]
          simp only [ite_eq_right h4, ite_eq_left h5]
          exact pshift_le_add (c1 := 0) (c2 := c) (k1 := d) (k2 := k) (Nat.zero_le c) (by omega) n
        · have h4 : ¬ i - 1 < c := by omega
          have h5 : ¬ k + i < d + k := by omega
          have h6 : ¬ k + i = d + k := by omega
          rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h1]
          simp only [pshift, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          exact congrArg PolyTm.db (by omega)
  | lam b ih =>
    simp only [pshift, pinst, PolyTm.lam.injEq]
    simpa [Nat.add_right_comm] using ih (c := c + 1) (d := d + 1) (by omega) n
  | bind op a b ih =>
    simp only [pshift, pinst, PolyTm.bind.injEq, true_and]
    simpa [Nat.add_right_comm] using ih (c := c + 1) (d := d + 1) (by omega) n
  | typeLam b ih => simp [pshift, pinst, ih hle]
  | tbind op b ih => simp [pshift, pinst, ih hle]
  | _ => simp [pshift, pinst, *]

theorem pshift_pinst_le (T : TypeOps Tp) {c d k : Nat} (hle : d ≤ c) (n m : PTm) :
    pshift c k (pinst T d n m) = pinst T d (pshift (c - d) k n) (pshift (c + 1) k m) := by
  induction m generalizing c d n with
  | db i =>
    simp only [pshift, pinst]
    by_cases h1 : i < d
    · have h2 : i < c := by omega
      have h3 : i < c + 1 := by omega
      simp [h1, h2, h3, pshift]
    · by_cases h2 : i = d
      · have h3 : i < c + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]
        have := pshift_comm (c1 := 0) (c2 := c - d) (k1 := d) (k2 := k) (Nat.zero_le _) n
        have hcd : c - d + d = c := Nat.sub_add_cancel hle
        rw [hcd] at this
        exact this
      · by_cases h3 : i < c + 1
        · have h4 : i - 1 < c := by omega
          simp [h1, h2, h3, h4, pshift]
        · have h4 : ¬ i - 1 < c := by omega
          have h5 : ¬ k + i < d := by omega
          have h6 : ¬ k + i = d := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          simp only [pshift, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
          exact congrArg PolyTm.db (by omega)
  | lam b ih =>
    simp only [pshift, pinst, PolyTm.lam.injEq]
    simpa [Nat.succ_sub_succ] using ih (c := c + 1) (d := d + 1) (by omega) n
  | bind op a b ih =>
    simp only [pshift, pinst, PolyTm.bind.injEq, true_and]
    simpa [Nat.succ_sub_succ] using ih (c := c + 1) (d := d + 1) (by omega) n
  | typeLam b ih =>
    simp only [pshift, pinst, PolyTm.typeLam.injEq]
    rw [ih hle (ptshift T 0 1 n), pshift_ptshift]
  | tbind op b ih =>
    simp only [pshift, pinst, PolyTm.tbind.injEq, true_and]
    rw [ih hle (ptshift T 0 1 n), pshift_ptshift]
  | _ => simp [pshift, pinst, *]

theorem ptshift_comm (T : TypeOps Tp) {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) (m : PTm) :
    ptshift T (c2 + k1) k2 (ptshift T c1 k1 m) = ptshift T c1 k1 (ptshift T c2 k2 m) := by
  induction m generalizing c1 c2 with
  | bind op a b ih => simp [ptshift, T.shift_comm hle, ih hle]
  | typeApp f a ih => simp [ptshift, T.shift_comm hle, ih hle]
  | typeLam b ih =>
    simp only [ptshift, PolyTm.typeLam.injEq]
    simpa [Nat.add_right_comm] using ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
  | tbind op b ih =>
    simp only [ptshift, PolyTm.tbind.injEq, true_and]
    simpa [Nat.add_right_comm] using ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega)
  | _ => simp [ptshift, *]

theorem ptinst_ptshift_cancel (T : TypeOps Tp) (d : Nat) (t : Tp) (m : PTm) :
    ptinst T d t (ptshift T d 1 m) = m := by
  induction m generalizing d <;> simp [ptshift, ptinst, T.inst_shift_cancel, *]

theorem ptshift0_injective (T : TypeOps Tp) {a b : PTm} (h : ptshift T 0 1 a = ptshift T 0 1 b) :
    a = b := by
  have := congrArg (ptinst T 0 T.var0) h
  simpa [ptinst_ptshift_cancel] using this

theorem ptinst_var0_ptshift1_gen (T : TypeOps Tp) (d : Nat) (m : PTm) :
    ptinst T d T.var0 (ptshift T (d + 1) 1 m) = m := by
  induction m generalizing d <;> simp [ptshift, ptinst, T.inst_var0_shift1, *]

theorem ptshift_ptinst_ge (T : TypeOps Tp) {c d k : Nat} (hle : c ≤ d) (t : Tp) (m : PTm) :
    ptshift T c k (ptinst T d t m) = ptinst T (d + k) t (ptshift T c k m) := by
  induction m generalizing c d with
  | bind op a b ih => simp [ptshift, ptinst, T.shift_inst_ge hle, ih hle]
  | typeApp f a ih => simp [ptshift, ptinst, T.shift_inst_ge hle, ih hle]
  | typeLam b ih =>
    simp only [ptshift, ptinst, PolyTm.typeLam.injEq]
    simpa [Nat.add_right_comm] using ih (c := c + 1) (d := d + 1) (by omega)
  | tbind op b ih =>
    simp only [ptshift, ptinst, PolyTm.tbind.injEq, true_and]
    simpa [Nat.add_right_comm] using ih (c := c + 1) (d := d + 1) (by omega)
  | _ => simp [ptshift, ptinst, *]

theorem ptshift_ptinst_le (T : TypeOps Tp) {c d k : Nat} (hle : d ≤ c) (t : Tp) (m : PTm) :
    ptshift T c k (ptinst T d t m) = ptinst T d (T.shift (c - d) k t) (ptshift T (c + 1) k m) := by
  induction m generalizing c d with
  | bind op a b ih => simp [ptshift, ptinst, T.shift_inst_le hle, ih hle]
  | typeApp f a ih => simp [ptshift, ptinst, T.shift_inst_le hle, ih hle]
  | typeLam b ih =>
    simp only [ptshift, ptinst, PolyTm.typeLam.injEq]
    simpa [Nat.succ_sub_succ] using ih (c := c + 1) (d := d + 1) (by omega)
  | tbind op b ih =>
    simp only [ptshift, ptinst, PolyTm.tbind.injEq, true_and]
    simpa [Nat.succ_sub_succ] using ih (c := c + 1) (d := d + 1) (by omega)
  | _ => simp [ptshift, ptinst, *]

theorem ptinst_ptinst (T : TypeOps Tp) {d1 d2 : Nat} (hle : d1 ≤ d2) (u v : Tp) (m : PTm) :
    ptinst T d2 u (ptinst T d1 v m) = ptinst T d1 (T.inst (d2 - d1) u v) (ptinst T (d2 + 1) u m) := by
  induction m generalizing d1 d2 with
  | bind op a b ih => simp [ptinst, T.inst_inst hle, ih hle]
  | typeApp f a ih => simp [ptinst, T.inst_inst hle, ih hle]
  | typeLam b ih =>
    simp only [ptinst, PolyTm.typeLam.injEq]
    simpa [Nat.succ_sub_succ] using ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
  | tbind op b ih =>
    simp only [ptinst, PolyTm.tbind.injEq, true_and]
    simpa [Nat.succ_sub_succ] using ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega)
  | _ => simp [ptinst, *]

theorem ptshift_pinst (T : TypeOps Tp) (c k d : Nat) (n m : PTm) :
    ptshift T c k (pinst T d n m) = pinst T d (ptshift T c k n) (ptshift T c k m) := by
  induction m generalizing c d n with
  | db i =>
    simp only [pinst, ptshift]
    by_cases h1 : i < d
    · simp [h1, ptshift]
    · by_cases h2 : i = d
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
        exact (pshift_ptshift T 0 d c k n).symm
      · simp [h1, h2, ptshift]
  | typeLam b ih =>
    simp only [pinst, ptshift, PolyTm.typeLam.injEq]
    rw [ih (c := c + 1) (d := d) (ptshift T 0 1 n)]
    have hcomm := ptshift_comm T (c1 := 0) (c2 := c) (k1 := 1) (k2 := k) (Nat.zero_le c) n
    rw [hcomm]
  | tbind op b ih =>
    simp only [pinst, ptshift, PolyTm.tbind.injEq, true_and]
    rw [ih (c := c + 1) (d := d) (ptshift T 0 1 n)]
    have hcomm := ptshift_comm T (c1 := 0) (c2 := c) (k1 := 1) (k2 := k) (Nat.zero_le c) n
    rw [hcomm]
  | _ => simp [pinst, ptshift, *]

theorem pshift_ptinst (T : TypeOps Tp) (c k d : Nat) (t : Tp) (m : PTm) :
    pshift c k (ptinst T d t m) = ptinst T d t (pshift c k m) := by
  induction m generalizing c d with
  | db i => simp only [pshift, ptinst]
  | _ => simp [pshift, ptinst, *]

theorem ptinst_pinst (T : TypeOps Tp) (dt : Nat) (t : Tp) (d : Nat) (n m : PTm) :
    ptinst T dt t (pinst T d n m) = pinst T d (ptinst T dt t n) (ptinst T dt t m) := by
  induction m generalizing dt d n with
  | db i =>
    simp only [pinst, ptinst]
    by_cases h1 : i < d
    · simp [h1, ptinst]
    · by_cases h2 : i = d
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
        exact (pshift_ptinst T 0 d dt t n).symm
      · simp [h1, h2, ptinst]
  | typeLam b ih =>
    simp only [pinst, ptinst, PolyTm.typeLam.injEq]
    rw [ih (dt := dt + 1) (d := d) (ptshift T 0 1 n)]
    rw [ptshift_ptinst_ge T (c := 0) (d := dt) (k := 1) (Nat.zero_le dt) t n]
  | tbind op b ih =>
    simp only [pinst, ptinst, PolyTm.tbind.injEq, true_and]
    rw [ih (dt := dt + 1) (d := d) (ptshift T 0 1 n)]
    rw [ptshift_ptinst_ge T (c := 0) (d := dt) (k := 1) (Nat.zero_le dt) t n]
  | _ => simp [pinst, ptinst, *]

theorem pinst_pinst (T : TypeOps Tp) {d1 d2 : Nat} (hle : d1 ≤ d2) (u v m : PTm) :
    pinst T d2 u (pinst T d1 v m) =
      pinst T d1 (pinst T (d2 - d1) u v) (pinst T (d2 + 1) u m) := by
  induction m generalizing d1 d2 u v with
  | db i =>
    simp only [pinst]
    by_cases h1 : i < d1
    · have h2 : i < d2 := by omega
      have h3 : i < d2 + 1 := by omega
      simp [h1, h2, h3, pinst]
    · by_cases h2 : i = d1
      · have h3 : i < d2 + 1 := by omega
        simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, pinst]
        have hcomm := pshift_pinst_ge T (c := 0) (d := d2 - d1) (k := d1) (Nat.zero_le _) u v
        have hdd : d2 - d1 + d1 = d2 := Nat.sub_add_cancel hle
        rw [hdd] at hcomm
        exact hcomm.symm
      · by_cases h3 : i < d2 + 1
        · have h4 : i - 1 < d2 := by omega
          simp [h1, h2, h3, h4, pinst]
        · by_cases h4 : i = d2 + 1
          · have h5 : ¬ i - 1 < d2 := by omega
            have h6 : i - 1 = d2 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
            simp only [pinst, ite_eq_right h5, ite_eq_left h6]
            have hsh : pshift 0 (d2 + 1) u = pshift d1 1 (pshift 0 d2 u) :=
              (pshift_le_add (c1 := 0) (c2 := d1) (k1 := d2) (k2 := 1) (Nat.zero_le _) (by omega) u).symm
            rw [hsh, pinst_pshift_cancel]
          · have h5 : ¬ i - 1 < d2 := by omega
            have h6 : ¬ i - 1 = d2 := by omega
            have h7 : ¬ i - 1 < d1 := by omega
            have h8 : ¬ i - 1 = d1 := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
            simp only [pinst, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8]
  | lam b ih =>
    simp only [pinst, PolyTm.lam.injEq]
    simpa [Nat.succ_sub_succ] using ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega) u v
  | bind op a b ih =>
    simp only [pinst, PolyTm.bind.injEq, true_and]
    simpa [Nat.succ_sub_succ] using ih (d1 := d1 + 1) (d2 := d2 + 1) (by omega) u v
  | typeLam b ih =>
    simp only [pinst, PolyTm.typeLam.injEq]
    rw [ih hle (ptshift T 0 1 u) (ptshift T 0 1 v), ptshift_pinst]
  | tbind op b ih =>
    simp only [pinst, PolyTm.tbind.injEq, true_and]
    rw [ih hle (ptshift T 0 1 u) (ptshift T 0 1 v), ptshift_pinst]
  | _ => simp [pinst, *]

theorem pshift_eq_pshift_inv {c1 c2 k1 k2 : Nat} (hle : c1 ≤ c2) {a b : PTm}
    (h : pshift c1 k1 a = pshift (c2 + k1) k2 b) :
    ∃ m0, a = pshift c2 k2 m0 ∧ b = pshift c1 k1 m0 := by
  induction a generalizing c1 c2 b with
  | db i =>
    cases b with
    | db j =>
      simp only [pshift, PolyTm.db.injEq] at h
      by_cases hi : i < c1
      · have hj : j < c2 + k1 := by
          by_cases h1 : j < c2 + k1
          · exact h1
          · simp only [hi, h1, ite_true, ite_false] at h; omega
        simp only [hi, hj, ite_true] at h
        subst h
        exact ⟨.db i, by simp [pshift, show i < c2 by omega], by simp [pshift, hi]⟩
      · by_cases hj : j < c2 + k1
        · simp only [hi, hj, ite_true, ite_false] at h
          have hij : j = k1 + i := h.symm
          exact ⟨.db i, by simp [pshift, show i < c2 by omega],
            by simp [pshift, hi, hij]⟩
        · simp only [hi, hj, ite_false] at h
          have hi2 : ¬ i < c2 := by omega
          have hj1 : ¬ j < c1 := by omega
          have hk2i : k2 ≤ i := by omega
          have hk1j : k1 ≤ j := by omega
          have hsub : i - k2 = j - k1 := by omega
          refine ⟨.db (i - k2), ?_, ?_⟩
          · have h1 : ¬ i - k2 < c2 := by omega
            simp only [pshift, h1, ite_false]
            exact congrArg PolyTm.db (by omega)
          · have h2 : ¬ i - k2 < c1 := by omega
            simp only [pshift, h2, ite_false]
            exact congrArg PolyTm.db (by omega)
    | _ => simp [pshift] at h
  | atom x =>
    cases b with
    | atom y =>
      simp only [pshift, PolyTm.atom.injEq] at h
      subst h; exact ⟨.atom x, rfl, rfl⟩
    | _ => simp [pshift] at h
  | app f x ihf ihx =>
    cases b with
    | app g y =>
      simp only [pshift, PolyTm.app.injEq] at h
      obtain ⟨f0, rfl, rfl⟩ := ihf hle h.1
      obtain ⟨x0, rfl, rfl⟩ := ihx hle h.2
      exact ⟨.app f0 x0, rfl, rfl⟩
    | _ => simp [pshift] at h
  | lam m ih =>
    cases b with
    | lam n =>
      simp only [pshift, PolyTm.lam.injEq] at h
      have h' : pshift (c1 + 1) k1 m = pshift ((c2 + 1) + k1) k2 n := by
        simpa [Nat.add_right_comm] using h
      obtain ⟨m0, rfl, rfl⟩ := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) h'
      exact ⟨.lam m0, rfl, rfl⟩
    | _ => simp [pshift] at h
  | typeApp f x ih =>
    cases b with
    | typeApp g y =>
      simp only [pshift, PolyTm.typeApp.injEq] at h
      obtain ⟨hf, rfl⟩ := h
      obtain ⟨f0, rfl, rfl⟩ := ih hle hf
      exact ⟨.typeApp f0 x, rfl, rfl⟩
    | _ => simp [pshift] at h
  | typeLam m ih =>
    cases b with
    | typeLam n =>
      simp only [pshift, PolyTm.typeLam.injEq] at h
      obtain ⟨m0, rfl, rfl⟩ := ih hle h
      exact ⟨.typeLam m0, rfl, rfl⟩
    | _ => simp [pshift] at h
  | unary op p ih =>
    cases b with
    | unary op' q =>
      simp only [pshift, PolyTm.unary.injEq] at h
      obtain ⟨rfl, hp⟩ := h
      obtain ⟨p0, rfl, rfl⟩ := ih hle hp
      exact ⟨.unary op p0, rfl, rfl⟩
    | _ => simp [pshift] at h
  | bin op p q ihp ihq =>
    cases b with
    | bin op' u v =>
      simp only [pshift, PolyTm.bin.injEq] at h
      obtain ⟨rfl, hp, hq⟩ := h
      obtain ⟨p0, rfl, rfl⟩ := ihp hle hp
      obtain ⟨q0, rfl, rfl⟩ := ihq hle hq
      exact ⟨.bin op p0 q0, rfl, rfl⟩
    | _ => simp [pshift] at h
  | bind op x m ih =>
    cases b with
    | bind op' y n =>
      simp only [pshift, PolyTm.bind.injEq] at h
      obtain ⟨rfl, rfl, hm⟩ := h
      have h' : pshift (c1 + 1) k1 m = pshift ((c2 + 1) + k1) k2 n := by
        simpa [Nat.add_right_comm] using hm
      obtain ⟨m0, rfl, rfl⟩ := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) h'
      exact ⟨.bind op x m0, rfl, rfl⟩
    | _ => simp [pshift] at h
  | tbind op m ih =>
    cases b with
    | tbind op' n =>
      simp only [pshift, PolyTm.tbind.injEq] at h
      obtain ⟨rfl, hm⟩ := h
      obtain ⟨m0, rfl, rfl⟩ := ih hle hm
      exact ⟨.tbind op m0, rfl, rfl⟩
    | _ => simp [pshift] at h

theorem ptshift_eq_ptshift_inv (T : TypeOps Tp) {c1 c2 k2 : Nat} (hle : c1 ≤ c2) {a b : PTm}
    (h : ptshift T c1 1 a = ptshift T (c2 + 1) k2 b) :
    ∃ m0, a = ptshift T c2 k2 m0 ∧ b = ptshift T c1 1 m0 := by
  induction a generalizing c1 c2 b with
  | db i =>
    cases b with
    | db j => simp only [ptshift, PolyTm.db.injEq] at h; subst h; exact ⟨.db i, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | atom x =>
    cases b with
    | atom y => simp only [ptshift, PolyTm.atom.injEq] at h; subst h; exact ⟨.atom x, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | app f x ihf ihx =>
    cases b with
    | app g y =>
      simp only [ptshift, PolyTm.app.injEq] at h
      obtain ⟨f0, rfl, rfl⟩ := ihf hle h.1
      obtain ⟨x0, rfl, rfl⟩ := ihx hle h.2
      exact ⟨.app f0 x0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | lam m ih =>
    cases b with
    | lam n =>
      simp only [ptshift, PolyTm.lam.injEq] at h
      obtain ⟨m0, rfl, rfl⟩ := ih hle h
      exact ⟨.lam m0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | typeApp f x ih =>
    cases b with
    | typeApp g y =>
      simp only [ptshift, PolyTm.typeApp.injEq] at h
      obtain ⟨f0, rfl, rfl⟩ := ih hle h.1
      obtain ⟨t0, rfl, rfl⟩ := T.shift_eq_shift_inv hle h.2
      exact ⟨.typeApp f0 t0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | typeLam m ih =>
    cases b with
    | typeLam n =>
      simp only [ptshift, PolyTm.typeLam.injEq] at h
      have h' : ptshift T (c1 + 1) 1 m = ptshift T ((c2 + 1) + 1) k2 n := h
      obtain ⟨m0, rfl, rfl⟩ := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) h'
      exact ⟨.typeLam m0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | unary op p ih =>
    cases b with
    | unary op' q =>
      simp only [ptshift, PolyTm.unary.injEq] at h
      obtain ⟨rfl, hp⟩ := h
      obtain ⟨p0, rfl, rfl⟩ := ih hle hp
      exact ⟨.unary op p0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | bin op p q ihp ihq =>
    cases b with
    | bin op' u v =>
      simp only [ptshift, PolyTm.bin.injEq] at h
      obtain ⟨rfl, hp, hq⟩ := h
      obtain ⟨p0, rfl, rfl⟩ := ihp hle hp
      obtain ⟨q0, rfl, rfl⟩ := ihq hle hq
      exact ⟨.bin op p0 q0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | bind op x m ih =>
    cases b with
    | bind op' y n =>
      simp only [ptshift, PolyTm.bind.injEq] at h
      obtain ⟨rfl, hx, hm⟩ := h
      obtain ⟨t0, rfl, rfl⟩ := T.shift_eq_shift_inv hle hx
      obtain ⟨m0, rfl, rfl⟩ := ih hle hm
      exact ⟨.bind op t0 m0, rfl, rfl⟩
    | _ => simp [ptshift] at h
  | tbind op m ih =>
    cases b with
    | tbind op' n =>
      simp only [ptshift, PolyTm.tbind.injEq] at h
      obtain ⟨rfl, hm⟩ := h
      have h' : ptshift T (c1 + 1) 1 m = ptshift T ((c2 + 1) + 1) k2 n := hm
      obtain ⟨m0, rfl, rfl⟩ := ih (c1 := c1 + 1) (c2 := c2 + 1) (by omega) h'
      exact ⟨.tbind op m0, rfl, rfl⟩
    | _ => simp [ptshift] at h

theorem pshift_eq_ptshift_inv (T : TypeOps Tp) {c1 k1 c2 k2 : Nat} {a b : PTm}
    (h : pshift c1 k1 a = ptshift T c2 k2 b) :
    ∃ m0, a = ptshift T c2 k2 m0 ∧ b = pshift c1 k1 m0 := by
  induction a generalizing c1 c2 b with
  | db i =>
    cases b with
    | db j =>
      simp only [pshift, ptshift, PolyTm.db.injEq] at h
      exact ⟨.db i, rfl, by simp [pshift, h]⟩
    | _ => simp [pshift, ptshift] at h
  | atom x =>
    cases b with
    | atom y =>
      simp only [pshift, ptshift, PolyTm.atom.injEq] at h
      subst h; exact ⟨.atom x, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | app f x ihf ihx =>
    cases b with
    | app g y =>
      simp only [pshift, ptshift, PolyTm.app.injEq] at h
      obtain ⟨f0, rfl, rfl⟩ := ihf h.1
      obtain ⟨x0, rfl, rfl⟩ := ihx h.2
      exact ⟨.app f0 x0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | lam m ih =>
    cases b with
    | lam n =>
      simp only [pshift, ptshift, PolyTm.lam.injEq] at h
      obtain ⟨m0, rfl, rfl⟩ := ih h
      exact ⟨.lam m0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | typeApp f x ih =>
    cases b with
    | typeApp g y =>
      simp only [pshift, ptshift, PolyTm.typeApp.injEq] at h
      obtain ⟨hf, rfl⟩ := h
      obtain ⟨f0, rfl, rfl⟩ := ih hf
      exact ⟨.typeApp f0 y, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | typeLam m ih =>
    cases b with
    | typeLam n =>
      simp only [pshift, ptshift, PolyTm.typeLam.injEq] at h
      obtain ⟨m0, rfl, rfl⟩ := ih h
      exact ⟨.typeLam m0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | unary op p ih =>
    cases b with
    | unary op' q =>
      simp only [pshift, ptshift, PolyTm.unary.injEq] at h
      obtain ⟨rfl, hp⟩ := h
      obtain ⟨p0, rfl, rfl⟩ := ih hp
      exact ⟨.unary op p0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | bin op p q ihp ihq =>
    cases b with
    | bin op' u v =>
      simp only [pshift, ptshift, PolyTm.bin.injEq] at h
      obtain ⟨rfl, hp, hq⟩ := h
      obtain ⟨p0, rfl, rfl⟩ := ihp hp
      obtain ⟨q0, rfl, rfl⟩ := ihq hq
      exact ⟨.bin op p0 q0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | bind op x m ih =>
    cases b with
    | bind op' y n =>
      simp only [pshift, ptshift, PolyTm.bind.injEq] at h
      obtain ⟨rfl, rfl, hm⟩ := h
      obtain ⟨m0, rfl, rfl⟩ := ih hm
      exact ⟨.bind op y m0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h
  | tbind op m ih =>
    cases b with
    | tbind op' n =>
      simp only [pshift, ptshift, PolyTm.tbind.injEq] at h
      obtain ⟨rfl, hm⟩ := h
      obtain ⟨m0, rfl, rfl⟩ := ih hm
      exact ⟨.tbind op m0, rfl, rfl⟩
    | _ => simp [pshift, ptshift] at h

/-! ## Section 4: Parallel `β + tβ` Reduction and Takahashi Complete Development -/

/-- Parallel `β + tβ` reduction on `PolyTm`. -/
inductive ParBeta (T : TypeOps Tp) : PTm → PTm → Prop
  | db {i : Nat} : ParBeta T (.db i) (.db i)
  | atom {a : Atom} : ParBeta T (.atom a) (.atom a)
  | app {f f' x x' : PTm} : ParBeta T f f' → ParBeta T x x' → ParBeta T (.app f x) (.app f' x')
  | lam {b b' : PTm} : ParBeta T b b' → ParBeta T (.lam b) (.lam b')
  | typeApp {f f' : PTm} {a : Tp} : ParBeta T f f' → ParBeta T (.typeApp f a) (.typeApp f' a)
  | typeLam {b b' : PTm} : ParBeta T b b' → ParBeta T (.typeLam b) (.typeLam b')
  | unary {op : UnaryOp} {p p' : PTm} : ParBeta T p p' → ParBeta T (.unary op p) (.unary op p')
  | bin {op : BinOp} {p p' q q' : PTm} :
      ParBeta T p p' → ParBeta T q q' → ParBeta T (.bin op p q) (.bin op p' q')
  | bind {op : BindOp} {a : Tp} {b b' : PTm} :
      ParBeta T b b' → ParBeta T (.bind op a b) (.bind op a b')
  | tbind {op : TBindOp} {b b' : PTm} :
      ParBeta T b b' → ParBeta T (.tbind op b) (.tbind op b')
  | beta {b b' x x' : PTm} :
      ParBeta T b b' → ParBeta T x x' → ParBeta T (.app (.lam b) x) (pinst T 0 x' b')
  | tbeta {b b' : PTm} {a : Tp} :
      ParBeta T b b' → ParBeta T (.typeApp (.typeLam b) a) (ptinst T 0 a b')

theorem parBeta_refl (T : TypeOps Tp) : ∀ m : PTm, ParBeta T m m
  | .db _ => .db
  | .atom _ => .atom
  | .app f x => .app (parBeta_refl T f) (parBeta_refl T x)
  | .lam b => .lam (parBeta_refl T b)
  | .typeApp f _ => .typeApp (parBeta_refl T f)
  | .typeLam b => .typeLam (parBeta_refl T b)
  | .unary _ p => .unary (parBeta_refl T p)
  | .bin _ p q => .bin (parBeta_refl T p) (parBeta_refl T q)
  | .bind _ _ b => .bind (parBeta_refl T b)
  | .tbind _ b => .tbind (parBeta_refl T b)

theorem parBeta_pshift {T : TypeOps Tp} {c k : Nat} {u v : PTm} (h : ParBeta T u v) :
    ParBeta T (pshift c k u) (pshift c k v) := by
  induction h generalizing c with
  | db => exact .db
  | atom => exact .atom
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | bin _ _ ihp ihq => exact .bin ihp ihq
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih
  | beta _ _ ihb ihx =>
    rw [pshift_pinst_le T (Nat.zero_le c), Nat.sub_zero]
    exact .beta (ihb (c := c + 1)) (ihx (c := c))
  | tbeta _ ih =>
    rw [pshift_ptinst]
    exact .tbeta (ih (c := c))

theorem parBeta_ptshift {T : TypeOps Tp} {c k : Nat} {u v : PTm} (h : ParBeta T u v) :
    ParBeta T (ptshift T c k u) (ptshift T c k v) := by
  induction h generalizing c with
  | db => exact .db
  | atom => exact .atom
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | bin _ _ ihp ihq => exact .bin ihp ihq
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih
  | beta _ _ ihb ihx =>
    rw [ptshift_pinst]
    exact .beta (ihb (c := c)) (ihx (c := c))
  | tbeta _ ih =>
    rw [ptshift_ptinst_le T (Nat.zero_le c), Nat.sub_zero]
    exact .tbeta (ih (c := c + 1))

theorem parBeta_pinst {T : TypeOps Tp} {d : Nat} {n n' u v : PTm}
    (hn : ParBeta T n n') (hu : ParBeta T u v) :
    ParBeta T (pinst T d n u) (pinst T d n' v) := by
  induction hu generalizing d n n' with
  | db =>
    simp only [pinst]
    split
    · exact .db
    · split
      · exact parBeta_pshift hn
      · exact .db
  | atom => exact .atom
  | app _ _ ihf ihx => exact .app (ihf hn) (ihx hn)
  | lam _ ih => exact .lam (ih hn)
  | typeApp _ ih => exact .typeApp (ih hn)
  | typeLam _ ih => exact .typeLam (ih (parBeta_ptshift hn))
  | unary _ ih => exact .unary (ih hn)
  | bin _ _ ihp ihq => exact .bin (ihp hn) (ihq hn)
  | bind _ ih => exact .bind (ih hn)
  | tbind _ ih => exact .tbind (ih (parBeta_ptshift hn))
  | beta _ _ ihb ihx =>
    rw [pinst_pinst T (Nat.zero_le d), Nat.sub_zero]
    exact .beta (ihb (d := d + 1) hn) (ihx (d := d) hn)
  | @tbeta b b' a _ ih =>
    simp only [pinst]
    have hcomm : pinst T d n' (ptinst T 0 a b') = ptinst T 0 a (pinst T d (ptshift T 0 1 n') b') := by
      rw [ptinst_pinst, ptinst_ptshift_cancel]
    rw [hcomm]
    exact .tbeta (ih (d := d) (parBeta_ptshift hn))

theorem parBeta_ptinst {T : TypeOps Tp} {d : Nat} {t : Tp} {u v : PTm} (hu : ParBeta T u v) :
    ParBeta T (ptinst T d t u) (ptinst T d t v) := by
  induction hu generalizing d with
  | db => exact .db
  | atom => exact .atom
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | bin _ _ ihp ihq => exact .bin ihp ihq
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih
  | beta _ _ ihb ihx =>
    rw [ptinst_pinst]
    exact .beta (ihb (d := d)) (ihx (d := d))
  | tbeta _ ih =>
    rw [ptinst_ptinst T (Nat.zero_le d), Nat.sub_zero]
    exact .tbeta (ih (d := d + 1))

/-- Takahashi complete development for `β + tβ`. -/
def devBeta (T : TypeOps Tp) : PTm → PTm
  | .db i => .db i
  | .atom a => .atom a
  | .app (.lam b) x => pinst T 0 (devBeta T x) (devBeta T b)
  | .app f x => .app (devBeta T f) (devBeta T x)
  | .lam b => .lam (devBeta T b)
  | .typeApp (.typeLam b) a => ptinst T 0 a (devBeta T b)
  | .typeApp f a => .typeApp (devBeta T f) a
  | .typeLam b => .typeLam (devBeta T b)
  | .unary op p => .unary op (devBeta T p)
  | .bin op p q => .bin op (devBeta T p) (devBeta T q)
  | .bind op a b => .bind op a (devBeta T b)
  | .tbind op b => .tbind op (devBeta T b)

theorem parBeta_triangle {T : TypeOps Tp} {u v : PTm} (h : ParBeta T u v) :
    ParBeta T v (devBeta T u) := by
  induction h with
  | db => exact .db
  | atom => exact .atom
  | @app f f' x x' hf hx ihf ihx =>
    cases hf with
    | lam hb =>
      cases ihf with
      | lam ihb => exact .beta ihb ihx
    | _ => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | @typeApp f f' a hf ihf =>
    cases hf with
    | typeLam hb =>
      cases ihf with
      | typeLam ihb => exact .tbeta ihb
    | _ => exact .typeApp ihf
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | bin _ _ ihp ihq => exact .bin ihp ihq
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih
  | beta _ _ ihb ihx => exact parBeta_pinst ihx ihb
  | tbeta _ ih => exact parBeta_ptinst ih

theorem parBeta_diamond {T : TypeOps Tp} {u a b : PTm} (ha : ParBeta T u a) (hb : ParBeta T u b) :
    ∃ c, ParBeta T a c ∧ ParBeta T b c :=
  ⟨devBeta T u, parBeta_triangle ha, parBeta_triangle hb⟩

/-! ## Section 5: Single-Step `η + tη` Reduction, Reflexive Diamond, and Commutation -/

/-- Single-step `η + tη` contraction on `PolyTm`. -/
inductive Eta1 (T : TypeOps Tp) : PTm → PTm → Prop
  | eta {f : PTm} : Eta1 T (.lam (.app (pshift 0 1 f) (.db 0))) f
  | teta {f : PTm} : Eta1 T (.typeLam (.typeApp (ptshift T 0 1 f) T.var0)) f
  | appL {f f' x : PTm} : Eta1 T f f' → Eta1 T (.app f x) (.app f' x)
  | appR {f x x' : PTm} : Eta1 T x x' → Eta1 T (.app f x) (.app f x')
  | lam {b b' : PTm} : Eta1 T b b' → Eta1 T (.lam b) (.lam b')
  | typeApp {f f' : PTm} {a : Tp} : Eta1 T f f' → Eta1 T (.typeApp f a) (.typeApp f' a)
  | typeLam {b b' : PTm} : Eta1 T b b' → Eta1 T (.typeLam b) (.typeLam b')
  | unary {op : UnaryOp} {p p' : PTm} : Eta1 T p p' → Eta1 T (.unary op p) (.unary op p')
  | binL {op : BinOp} {p p' q : PTm} : Eta1 T p p' → Eta1 T (.bin op p q) (.bin op p' q)
  | binR {op : BinOp} {p q q' : PTm} : Eta1 T q q' → Eta1 T (.bin op p q) (.bin op p q')
  | bind {op : BindOp} {a : Tp} {b b' : PTm} :
      Eta1 T b b' → Eta1 T (.bind op a b) (.bind op a b')
  | tbind {op : TBindOp} {b b' : PTm} :
      Eta1 T b b' → Eta1 T (.tbind op b) (.tbind op b')

theorem eta1_pshift {T : TypeOps Tp} {c k : Nat} {u v : PTm} (h : Eta1 T u v) :
    Eta1 T (pshift c k u) (pshift c k v) := by
  induction h generalizing c with
  | @eta f =>
    simp only [pshift, Nat.zero_lt_succ, ite_true]
    rw [pshift_comm (c1 := 0) (c2 := c) (k1 := 1) (k2 := k) (Nat.zero_le c) f]
    exact .eta
  | @teta f =>
    simp only [pshift]
    rw [pshift_ptshift]
    exact .teta
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | binL _ ih => exact .binL ih
  | binR _ ih => exact .binR ih
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih

theorem eta1_ptshift {T : TypeOps Tp} {c k : Nat} {u v : PTm} (h : Eta1 T u v) :
    Eta1 T (ptshift T c k u) (ptshift T c k v) := by
  induction h generalizing c with
  | @eta f =>
    simp only [ptshift]
    rw [← pshift_ptshift]
    exact .eta
  | @teta f =>
    simp only [ptshift, T.shift_var0_lt]
    rw [ptshift_comm T (c1 := 0) (c2 := c) (k1 := 1) (k2 := k) (Nat.zero_le c) f]
    exact .teta
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | binL _ ih => exact .binL ih
  | binR _ ih => exact .binR ih
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih

theorem eta1_pinst_body {T : TypeOps Tp} {d : Nat} {n u v : PTm} (h : Eta1 T u v) :
    Eta1 T (pinst T d n u) (pinst T d n v) := by
  induction h generalizing d n with
  | @eta f =>
    simp only [pinst, Nat.zero_lt_succ, ite_true]
    rw [← pshift_pinst_ge T (c := 0) (d := d) (k := 1) (Nat.zero_le d) n f]
    exact .eta
  | @teta f =>
    simp only [pinst]
    rw [← ptshift_pinst]
    exact .teta
  | appL _ ih => exact .appL (ih (n := n))
  | appR _ ih => exact .appR (ih (n := n))
  | lam _ ih => exact .lam (ih (n := n))
  | typeApp _ ih => exact .typeApp (ih (n := n))
  | typeLam _ ih => exact .typeLam (ih (n := ptshift T 0 1 n))
  | unary _ ih => exact .unary (ih (n := n))
  | binL _ ih => exact .binL (ih (n := n))
  | binR _ ih => exact .binR (ih (n := n))
  | bind _ ih => exact .bind (ih (n := n))
  | tbind _ ih => exact .tbind (ih (n := ptshift T 0 1 n))

theorem eta1_ptinst {T : TypeOps Tp} {d : Nat} {t : Tp} {u v : PTm} (h : Eta1 T u v) :
    Eta1 T (ptinst T d t u) (ptinst T d t v) := by
  induction h generalizing d with
  | @eta f =>
    simp only [ptinst]
    rw [← pshift_ptinst]
    exact .eta
  | @teta f =>
    simp only [ptinst, T.inst_var0_gt]
    rw [← ptshift_ptinst_ge T (c := 0) (d := d) (k := 1) (Nat.zero_le d) t f]
    exact .teta
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | lam _ ih => exact .lam ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | unary _ ih => exact .unary ih
  | binL _ ih => exact .binL ih
  | binR _ ih => exact .binR ih
  | bind _ ih => exact .bind ih
  | tbind _ ih => exact .tbind ih

theorem eta1_star_pinst_arg {T : TypeOps Tp} {d : Nat} {n n' : PTm} (hn : Eta1 T n n') (m : PTm) :
    ReflTransGen (Eta1 T) (pinst T d n m) (pinst T d n' m) := by
  induction m generalizing d n n' with
  | db i =>
    simp only [pinst]
    split
    · exact .refl
    · split
      · exact .single (eta1_pshift hn)
      · exact .refl
  | atom _ => exact .refl
  | app f x ihf ihx =>
    exact ReflTransGen.trans
      ((ihf hn).lift (fun u => PolyTm.app u _) (fun _ _ h => Eta1.appL h))
      ((ihx hn).lift (fun u => PolyTm.app _ u) (fun _ _ h => Eta1.appR h))
  | lam b ih => exact (ih hn).lift PolyTm.lam (fun _ _ h => Eta1.lam h)
  | typeApp f a ih => exact (ih hn).lift (fun u => PolyTm.typeApp u a) (fun _ _ h => Eta1.typeApp h)
  | typeLam b ih => exact (ih (eta1_ptshift hn)).lift PolyTm.typeLam (fun _ _ h => Eta1.typeLam h)
  | unary op p ih => exact (ih hn).lift (PolyTm.unary op) (fun _ _ h => Eta1.unary h)
  | bin op p q ihp ihq =>
    exact ReflTransGen.trans
      ((ihp hn).lift (fun u => PolyTm.bin op u _) (fun _ _ h => Eta1.binL h))
      ((ihq hn).lift (fun u => PolyTm.bin op _ u) (fun _ _ h => Eta1.binR h))
  | bind op a b ih => exact (ih hn).lift (PolyTm.bind op a) (fun _ _ h => Eta1.bind h)
  | tbind op b ih => exact (ih (eta1_ptshift hn)).lift (PolyTm.tbind op) (fun _ _ h => Eta1.tbind h)

theorem eta1_pshift_inv {T : TypeOps Tp} {c k : Nat} {u v' : PTm} (h : Eta1 T (pshift c k u) v') :
    ∃ v, Eta1 T u v ∧ v' = pshift c k v := by
  generalize he : pshift c k u = u' at h
  induction h generalizing c u with
  | @eta f =>
    cases u with
    | lam b =>
      cases b with
      | app g arg =>
        cases arg with
        | db i =>
          simp only [pshift, PolyTm.lam.injEq, PolyTm.app.injEq, PolyTm.db.injEq] at he
          obtain ⟨hg, hi⟩ := he
          have hiz : i = 0 := by
            by_cases hlt : i < c + 1
            · simp only [hlt, ite_true] at hi; exact hi
            · simp only [hlt, ite_false] at hi; omega
          subst hiz
          obtain ⟨g0, rfl, rfl⟩ := pshift_eq_pshift_inv (Nat.zero_le c) hg.symm
          exact ⟨g0, .eta, rfl⟩
        | _ => simp [pshift] at he
      | _ => simp [pshift] at he
    | _ => simp [pshift] at he
  | @teta f =>
    cases u with
    | typeLam b =>
      cases b with
      | typeApp g a =>
        simp only [pshift, PolyTm.typeLam.injEq, PolyTm.typeApp.injEq] at he
        obtain ⟨hg, rfl⟩ := he
        obtain ⟨g0, rfl, rfl⟩ := pshift_eq_ptshift_inv T hg
        exact ⟨g0, .teta, rfl⟩
      | _ => simp [pshift] at he
    | _ => simp [pshift] at he
  | appL _ ih =>
    cases u with
    | app f x =>
      simp only [pshift, PolyTm.app.injEq] at he
      obtain ⟨f', hf', rfl⟩ := ih he.1
      exact ⟨.app f' x, .appL hf', by simp [pshift, he.2]⟩
    | _ => simp [pshift] at he
  | appR _ ih =>
    cases u with
    | app f x =>
      simp only [pshift, PolyTm.app.injEq] at he
      obtain ⟨x', hx', rfl⟩ := ih he.2
      exact ⟨.app f x', .appR hx', by simp [pshift, he.1]⟩
    | _ => simp [pshift] at he
  | lam _ ih =>
    cases u with
    | lam b =>
      simp only [pshift, PolyTm.lam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.lam b', .lam hb', rfl⟩
    | _ => simp [pshift] at he
  | typeApp _ ih =>
    cases u with
    | typeApp f a =>
      simp only [pshift, PolyTm.typeApp.injEq] at he
      obtain ⟨hf, rfl⟩ := he
      obtain ⟨f', hf', rfl⟩ := ih hf
      exact ⟨.typeApp f' a, .typeApp hf', rfl⟩
    | _ => simp [pshift] at he
  | typeLam _ ih =>
    cases u with
    | typeLam b =>
      simp only [pshift, PolyTm.typeLam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.typeLam b', .typeLam hb', rfl⟩
    | _ => simp [pshift] at he
  | unary _ ih =>
    cases u with
    | unary op p =>
      simp only [pshift, PolyTm.unary.injEq] at he
      obtain ⟨rfl, hp⟩ := he
      obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨.unary op p', .unary hp', rfl⟩
    | _ => simp [pshift] at he
  | binL _ ih =>
    cases u with
    | bin op p q =>
      simp only [pshift, PolyTm.bin.injEq] at he
      obtain ⟨rfl, hp, hq⟩ := he
      obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨.bin op p' q, .binL hp', by simp [pshift, hq]⟩
    | _ => simp [pshift] at he
  | binR _ ih =>
    cases u with
    | bin op p q =>
      simp only [pshift, PolyTm.bin.injEq] at he
      obtain ⟨rfl, hp, hq⟩ := he
      obtain ⟨q', hq', rfl⟩ := ih hq
      exact ⟨.bin op p q', .binR hq', by simp [pshift, hp]⟩
    | _ => simp [pshift] at he
  | bind _ ih =>
    cases u with
    | bind op a b =>
      simp only [pshift, PolyTm.bind.injEq] at he
      obtain ⟨rfl, rfl, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.bind op a b', .bind hb', rfl⟩
    | _ => simp [pshift] at he
  | tbind _ ih =>
    cases u with
    | tbind op b =>
      simp only [pshift, PolyTm.tbind.injEq] at he
      obtain ⟨rfl, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.tbind op b', .tbind hb', rfl⟩
    | _ => simp [pshift] at he

theorem eta1_ptshift_inv {T : TypeOps Tp} {c k : Nat} {u v' : PTm}
    (h : Eta1 T (ptshift T c k u) v') :
    ∃ v, Eta1 T u v ∧ v' = ptshift T c k v := by
  generalize he : ptshift T c k u = u' at h
  induction h generalizing c u with
  | @eta f =>
    cases u with
    | lam b =>
      cases b with
      | app g arg =>
        cases arg with
        | db i =>
          simp only [ptshift, PolyTm.lam.injEq, PolyTm.app.injEq, PolyTm.db.injEq] at he
          obtain ⟨hg, rfl⟩ := he
          obtain ⟨g0, rfl, rfl⟩ := pshift_eq_ptshift_inv T hg.symm
          exact ⟨g0, .eta, rfl⟩
        | _ => simp [ptshift] at he
      | _ => simp [ptshift] at he
    | _ => simp [ptshift] at he
  | @teta f =>
    cases u with
    | typeLam b =>
      cases b with
      | typeApp g a =>
        simp only [ptshift, PolyTm.typeLam.injEq, PolyTm.typeApp.injEq] at he
        obtain ⟨hg, ha⟩ := he
        have haz : a = T.var0 := T.shift_var0_eq ha
        subst haz
        obtain ⟨g0, rfl, rfl⟩ := ptshift_eq_ptshift_inv T (Nat.zero_le c) hg.symm
        exact ⟨g0, .teta, rfl⟩
      | _ => simp [ptshift] at he
    | _ => simp [ptshift] at he
  | appL _ ih =>
    cases u with
    | app f x =>
      simp only [ptshift, PolyTm.app.injEq] at he
      obtain ⟨f', hf', rfl⟩ := ih he.1
      exact ⟨.app f' x, .appL hf', by simp [ptshift, he.2]⟩
    | _ => simp [ptshift] at he
  | appR _ ih =>
    cases u with
    | app f x =>
      simp only [ptshift, PolyTm.app.injEq] at he
      obtain ⟨x', hx', rfl⟩ := ih he.2
      exact ⟨.app f x', .appR hx', by simp [ptshift, he.1]⟩
    | _ => simp [ptshift] at he
  | lam _ ih =>
    cases u with
    | lam b =>
      simp only [ptshift, PolyTm.lam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.lam b', .lam hb', rfl⟩
    | _ => simp [ptshift] at he
  | typeApp _ ih =>
    cases u with
    | typeApp f a =>
      simp only [ptshift, PolyTm.typeApp.injEq] at he
      obtain ⟨f', hf', rfl⟩ := ih he.1
      exact ⟨.typeApp f' a, .typeApp hf', by simp [ptshift, he.2]⟩
    | _ => simp [ptshift] at he
  | typeLam _ ih =>
    cases u with
    | typeLam b =>
      simp only [ptshift, PolyTm.typeLam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.typeLam b', .typeLam hb', rfl⟩
    | _ => simp [ptshift] at he
  | unary _ ih =>
    cases u with
    | unary op p =>
      simp only [ptshift, PolyTm.unary.injEq] at he
      obtain ⟨rfl, hp⟩ := he
      obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨.unary op p', .unary hp', rfl⟩
    | _ => simp [ptshift] at he
  | binL _ ih =>
    cases u with
    | bin op p q =>
      simp only [ptshift, PolyTm.bin.injEq] at he
      obtain ⟨rfl, hp, hq⟩ := he
      obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨.bin op p' q, .binL hp', by simp [ptshift, hq]⟩
    | _ => simp [ptshift] at he
  | binR _ ih =>
    cases u with
    | bin op p q =>
      simp only [ptshift, PolyTm.bin.injEq] at he
      obtain ⟨rfl, hp, hq⟩ := he
      obtain ⟨q', hq', rfl⟩ := ih hq
      exact ⟨.bin op p q', .binR hq', by simp [ptshift, hp]⟩
    | _ => simp [ptshift] at he
  | bind _ ih =>
    cases u with
    | bind op a b =>
      simp only [ptshift, PolyTm.bind.injEq] at he
      obtain ⟨rfl, ha, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.bind op a b', .bind hb', by simp [ptshift, ha]⟩
    | _ => simp [ptshift] at he
  | tbind _ ih =>
    cases u with
    | tbind op b =>
      simp only [ptshift, PolyTm.tbind.injEq] at he
      obtain ⟨rfl, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.tbind op b', .tbind hb', rfl⟩
    | _ => simp [ptshift] at he

theorem parBeta_pshift_inv {T : TypeOps Tp} {c k : Nat} {u v' : PTm}
    (h : ParBeta T (pshift c k u) v') :
    ∃ v, ParBeta T u v ∧ v' = pshift c k v := by
  generalize he : pshift c k u = u' at h
  induction h generalizing c u with
  | db => cases u <;> simp [pshift] at he; exact ⟨.db _, .db, by simp [pshift, he]⟩
  | atom => cases u <;> simp [pshift] at he; subst he; exact ⟨.atom _, .atom, rfl⟩
  | app _ _ ihf ihx =>
    cases u with
    | app f x =>
      simp only [pshift, PolyTm.app.injEq] at he
      obtain ⟨f', hf', rfl⟩ := ihf he.1
      obtain ⟨x', hx', rfl⟩ := ihx he.2
      exact ⟨.app f' x', .app hf' hx', rfl⟩
    | _ => simp [pshift] at he
  | lam _ ih =>
    cases u with
    | lam b =>
      simp only [pshift, PolyTm.lam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.lam b', .lam hb', rfl⟩
    | _ => simp [pshift] at he
  | typeApp _ ih =>
    cases u with
    | typeApp f a =>
      simp only [pshift, PolyTm.typeApp.injEq] at he
      obtain ⟨hf, rfl⟩ := he
      obtain ⟨f', hf', rfl⟩ := ih hf
      exact ⟨.typeApp f' a, .typeApp hf', rfl⟩
    | _ => simp [pshift] at he
  | typeLam _ ih =>
    cases u with
    | typeLam b =>
      simp only [pshift, PolyTm.typeLam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.typeLam b', .typeLam hb', rfl⟩
    | _ => simp [pshift] at he
  | unary _ ih =>
    cases u with
    | unary op p =>
      simp only [pshift, PolyTm.unary.injEq] at he
      obtain ⟨rfl, hp⟩ := he
      obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨.unary op p', .unary hp', rfl⟩
    | _ => simp [pshift] at he
  | bin _ _ ihp ihq =>
    cases u with
    | bin op p q =>
      simp only [pshift, PolyTm.bin.injEq] at he
      obtain ⟨rfl, hp, hq⟩ := he
      obtain ⟨p', hp', rfl⟩ := ihp hp
      obtain ⟨q', hq', rfl⟩ := ihq hq
      exact ⟨.bin op p' q', .bin hp' hq', rfl⟩
    | _ => simp [pshift] at he
  | bind _ ih =>
    cases u with
    | bind op a b =>
      simp only [pshift, PolyTm.bind.injEq] at he
      obtain ⟨rfl, rfl, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.bind op a b', .bind hb', rfl⟩
    | _ => simp [pshift] at he
  | tbind _ ih =>
    cases u with
    | tbind op b =>
      simp only [pshift, PolyTm.tbind.injEq] at he
      obtain ⟨rfl, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.tbind op b', .tbind hb', rfl⟩
    | _ => simp [pshift] at he
  | beta _ _ ihb ihx =>
    cases u with
    | app f x =>
      cases f with
      | lam b =>
        simp only [pshift, PolyTm.app.injEq, PolyTm.lam.injEq] at he
        obtain ⟨b', hb', rfl⟩ := ihb he.1
        obtain ⟨x', hx', rfl⟩ := ihx he.2
        refine ⟨pinst T 0 x' b', .beta hb' hx', ?_⟩
        rw [pshift_pinst_le T (Nat.zero_le c), Nat.sub_zero]
      | _ => simp [pshift] at he
    | _ => simp [pshift] at he
  | tbeta _ ih =>
    cases u with
    | typeApp f a =>
      cases f with
      | typeLam b =>
        simp only [pshift, PolyTm.typeApp.injEq, PolyTm.typeLam.injEq] at he
        obtain ⟨hb, rfl⟩ := he
        obtain ⟨b', hb', rfl⟩ := ih hb
        refine ⟨ptinst T 0 a b', .tbeta hb', ?_⟩
        rw [pshift_ptinst]
      | _ => simp [pshift] at he
    | _ => simp [pshift] at he

theorem parBeta_ptshift_inv {T : TypeOps Tp} {c k : Nat} {u v' : PTm}
    (h : ParBeta T (ptshift T c k u) v') :
    ∃ v, ParBeta T u v ∧ v' = ptshift T c k v := by
  generalize he : ptshift T c k u = u' at h
  induction h generalizing c u with
  | db => cases u <;> simp [ptshift] at he; subst he; exact ⟨.db _, .db, rfl⟩
  | atom => cases u <;> simp [ptshift] at he; subst he; exact ⟨.atom _, .atom, rfl⟩
  | app _ _ ihf ihx =>
    cases u with
    | app f x =>
      simp only [ptshift, PolyTm.app.injEq] at he
      obtain ⟨f', hf', rfl⟩ := ihf he.1
      obtain ⟨x', hx', rfl⟩ := ihx he.2
      exact ⟨.app f' x', .app hf' hx', rfl⟩
    | _ => simp [ptshift] at he
  | lam _ ih =>
    cases u with
    | lam b =>
      simp only [ptshift, PolyTm.lam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.lam b', .lam hb', rfl⟩
    | _ => simp [ptshift] at he
  | typeApp _ ih =>
    cases u with
    | typeApp f a =>
      simp only [ptshift, PolyTm.typeApp.injEq] at he
      obtain ⟨f', hf', rfl⟩ := ih he.1
      exact ⟨.typeApp f' a, .typeApp hf', by simp [ptshift, he.2]⟩
    | _ => simp [ptshift] at he
  | typeLam _ ih =>
    cases u with
    | typeLam b =>
      simp only [ptshift, PolyTm.typeLam.injEq] at he
      obtain ⟨b', hb', rfl⟩ := ih he
      exact ⟨.typeLam b', .typeLam hb', rfl⟩
    | _ => simp [ptshift] at he
  | unary _ ih =>
    cases u with
    | unary op p =>
      simp only [ptshift, PolyTm.unary.injEq] at he
      obtain ⟨rfl, hp⟩ := he
      obtain ⟨p', hp', rfl⟩ := ih hp
      exact ⟨.unary op p', .unary hp', rfl⟩
    | _ => simp [ptshift] at he
  | bin _ _ ihp ihq =>
    cases u with
    | bin op p q =>
      simp only [ptshift, PolyTm.bin.injEq] at he
      obtain ⟨rfl, hp, hq⟩ := he
      obtain ⟨p', hp', rfl⟩ := ihp hp
      obtain ⟨q', hq', rfl⟩ := ihq hq
      exact ⟨.bin op p' q', .bin hp' hq', rfl⟩
    | _ => simp [ptshift] at he
  | bind _ ih =>
    cases u with
    | bind op a b =>
      simp only [ptshift, PolyTm.bind.injEq] at he
      obtain ⟨rfl, ha, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.bind op a b', .bind hb', by simp [ptshift, ha]⟩
    | _ => simp [ptshift] at he
  | tbind _ ih =>
    cases u with
    | tbind op b =>
      simp only [ptshift, PolyTm.tbind.injEq] at he
      obtain ⟨rfl, hb⟩ := he
      obtain ⟨b', hb', rfl⟩ := ih hb
      exact ⟨.tbind op b', .tbind hb', rfl⟩
    | _ => simp [ptshift] at he
  | beta _ _ ihb ihx =>
    cases u with
    | app f x =>
      cases f with
      | lam b =>
        simp only [ptshift, PolyTm.app.injEq, PolyTm.lam.injEq] at he
        obtain ⟨b', hb', rfl⟩ := ihb he.1
        obtain ⟨x', hx', rfl⟩ := ihx he.2
        refine ⟨pinst T 0 x' b', .beta hb' hx', ?_⟩
        rw [ptshift_pinst]
      | _ => simp [ptshift] at he
    | _ => simp [ptshift] at he
  | tbeta _ ih =>
    cases u with
    | typeApp f a =>
      cases f with
      | typeLam b =>
        simp only [ptshift, PolyTm.typeApp.injEq, PolyTm.typeLam.injEq] at he
        obtain ⟨b', hb', rfl⟩ := ih he.1
        refine ⟨ptinst T 0 a b', .tbeta hb', ?_⟩
        rw [ptshift_ptinst_le T (Nat.zero_le c), Nat.sub_zero, ← he.2]
      | _ => simp [ptshift] at he
    | _ => simp [ptshift] at he

/-- Direct 1-step (reflexive) diamond for `Eta1`. -/
theorem eta1_reflDiamond {T : TypeOps Tp} {u a b : PTm} (ha : Eta1 T u a) (hb : Eta1 T u b) :
    ∃ c, (a = c ∨ Eta1 T a c) ∧ (b = c ∨ Eta1 T b c) := by
  induction ha generalizing b with
  | @eta f =>
    generalize hu : PolyTm.lam (.app (pshift 0 1 f) (.db 0)) = u0 at hb
    cases hb with
    | eta =>
      simp only [PolyTm.lam.injEq, PolyTm.app.injEq, and_true] at hu
      have hf := pshift0_injective T hu
      subst hf; exact ⟨f, Or.inl rfl, Or.inl rfl⟩
    | lam hb' =>
      simp only [PolyTm.lam.injEq] at hu
      cases hb' with
      | appL hf =>
        simp only [PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨f', hf', rfl⟩ := eta1_pshift_inv hf
        exact ⟨f', Or.inr hf', Or.inr .eta⟩
      | appR hx =>
        simp only [PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        cases hx
      | _ => cases hu
    | _ => cases hu
  | @teta f =>
    generalize hu : PolyTm.typeLam (.typeApp (ptshift T 0 1 f) T.var0) = u0 at hb
    cases hb with
    | teta =>
      simp only [PolyTm.typeLam.injEq, PolyTm.typeApp.injEq, and_true] at hu
      have hf := ptshift0_injective T hu
      subst hf; exact ⟨f, Or.inl rfl, Or.inl rfl⟩
    | typeLam hb' =>
      simp only [PolyTm.typeLam.injEq] at hu
      cases hb' with
      | typeApp hf =>
        simp only [PolyTm.typeApp.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨f', hf', rfl⟩ := eta1_ptshift_inv hf
        exact ⟨f', Or.inr hf', Or.inr .teta⟩
      | _ => cases hu
    | _ => cases hu
  | appL _ ih =>
    cases hb with
    | appL hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.app c _, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.appL h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.appL h))⟩
    | appR hx' => exact ⟨.app _ _, Or.inr (.appR hx'), Or.inr (.appL ‹_›)⟩
  | appR _ ih =>
    cases hb with
    | appL hf' => exact ⟨.app _ _, Or.inr (.appL hf'), Or.inr (.appR ‹_›)⟩
    | appR hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.app _ c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.appR h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.appR h))⟩
  | lam ha' ih =>
    generalize hu : PolyTm.lam _ = u0 at hb
    cases hb with
    | eta =>
      simp only [PolyTm.lam.injEq] at hu
      cases ha' with
      | appL hf =>
        simp only [PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨f', hf', rfl⟩ := eta1_pshift_inv hf
        exact ⟨f', Or.inr .eta, Or.inr hf'⟩
      | appR hx =>
        simp only [PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        cases hx
      | _ => cases hu
    | lam hb' =>
      simp only [PolyTm.lam.injEq] at hu; subst hu
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.lam c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.lam h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.lam h))⟩
    | _ => cases hu
  | typeApp _ ih =>
    cases hb with
    | typeApp hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.typeApp c _, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.typeApp h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.typeApp h))⟩
  | typeLam ha' ih =>
    generalize hu : PolyTm.typeLam _ = u0 at hb
    cases hb with
    | teta =>
      simp only [PolyTm.typeLam.injEq] at hu
      cases ha' with
      | typeApp hf =>
        simp only [PolyTm.typeApp.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨f', hf', rfl⟩ := eta1_ptshift_inv hf
        exact ⟨f', Or.inr .teta, Or.inr hf'⟩
      | _ => cases hu
    | typeLam hb' =>
      simp only [PolyTm.typeLam.injEq] at hu; subst hu
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.typeLam c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.typeLam h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.typeLam h))⟩
    | _ => cases hu
  | unary _ ih =>
    cases hb with
    | unary hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.unary _ c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.unary h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.unary h))⟩
  | binL _ ih =>
    cases hb with
    | binL hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.bin _ c _, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.binL h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.binL h))⟩
    | binR hq' => exact ⟨.bin _ _ _, Or.inr (.binR hq'), Or.inr (.binL ‹_›)⟩
  | binR _ ih =>
    cases hb with
    | binL hp' => exact ⟨.bin _ _ _, Or.inr (.binL hp'), Or.inr (.binR ‹_›)⟩
    | binR hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.bin _ _ c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.binR h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.binR h))⟩
  | bind _ ih =>
    cases hb with
    | bind hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.bind _ _ c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.bind h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.bind h))⟩
  | tbind _ ih =>
    cases hb with
    | tbind hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.tbind _ c, h1.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.tbind h)),
        h2.elim (fun e => Or.inl (by subst e; rfl)) (fun h => Or.inr (.tbind h))⟩

/-- Commutation of parallel `β + tβ` with single-step `η + tη`. -/
theorem parBeta_eta1_commute {T : TypeOps Tp} {u a b : PTm}
    (ha : ParBeta T u a) (hb : Eta1 T u b) :
    ∃ c, ReflTransGen (Eta1 T) a c ∧ ParBeta T b c := by
  induction ha generalizing b with
  | db => cases hb
  | atom => cases hb
  | app hf hx ihf ihx =>
    cases hb with
    | appL hb' =>
      obtain ⟨c, h1, h2⟩ := ihf hb'
      exact ⟨.app c _, h1.lift (fun u => PolyTm.app u _) (fun _ _ h => Eta1.appL h), .app h2 hx⟩
    | appR hb' =>
      obtain ⟨c, h1, h2⟩ := ihx hb'
      exact ⟨.app _ c, h1.lift (fun u => PolyTm.app _ u) (fun _ _ h => Eta1.appR h), .app hf h2⟩
  | lam hbody ih =>
    generalize hu : PolyTm.lam _ = u0 at hb
    cases hb with
    | eta =>
      simp only [PolyTm.lam.injEq] at hu
      cases hbody with
      | app hf hdb =>
        simp only [PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        cases hdb with
        | db =>
          obtain ⟨f', hf', rfl⟩ := parBeta_pshift_inv hf
          exact ⟨f', .single .eta, hf'⟩
      | @beta g g' x x' hg hx =>
        simp only [PolyTm.app.injEq] at hu; obtain ⟨hf, rfl⟩ := hu
        cases hx with
        | db =>
          cases b with
          | lam f0 =>
            simp only [pshift, PolyTm.lam.injEq] at hf; subst hf
            obtain ⟨f0', hf0', rfl⟩ := parBeta_pshift_inv hg
            rw [pinst_db0_pshift1_gen T 0 f0']
            exact ⟨.lam f0', .refl, .lam hf0'⟩
          | _ => simp [pshift] at hf
      | _ => cases hu
    | lam hb' =>
      simp only [PolyTm.lam.injEq] at hu; subst hu
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.lam c, h1.lift PolyTm.lam (fun _ _ h => Eta1.lam h), .lam h2⟩
    | _ => cases hu
  | typeApp hf ih =>
    cases hb with
    | typeApp hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.typeApp c _, h1.lift (fun u => PolyTm.typeApp u _) (fun _ _ h => Eta1.typeApp h),
        .typeApp h2⟩
  | typeLam hbody ih =>
    generalize hu : PolyTm.typeLam _ = u0 at hb
    cases hb with
    | teta =>
      simp only [PolyTm.typeLam.injEq] at hu
      cases hbody with
      | typeApp hf =>
        simp only [PolyTm.typeApp.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨f', hf', rfl⟩ := parBeta_ptshift_inv hf
        exact ⟨f', .single .teta, hf'⟩
      | @tbeta g g' a hg =>
        simp only [PolyTm.typeApp.injEq] at hu; obtain ⟨hf, rfl⟩ := hu
        cases b with
        | typeLam f0 =>
          simp only [ptshift, PolyTm.typeLam.injEq] at hf; subst hf
          obtain ⟨f0', hf0', rfl⟩ := parBeta_ptshift_inv hg
          rw [ptinst_var0_ptshift1_gen T 0 f0']
          exact ⟨.typeLam f0', .refl, .typeLam hf0'⟩
        | _ => simp [ptshift] at hf
      | _ => cases hu
    | typeLam hb' =>
      simp only [PolyTm.typeLam.injEq] at hu; subst hu
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.typeLam c, h1.lift PolyTm.typeLam (fun _ _ h => Eta1.typeLam h), .typeLam h2⟩
    | _ => cases hu
  | unary _ ih =>
    cases hb with
    | unary hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.unary _ c, h1.lift (PolyTm.unary _) (fun _ _ h => Eta1.unary h), .unary h2⟩
  | bin hp hq ihp ihq =>
    cases hb with
    | binL hb' =>
      obtain ⟨c, h1, h2⟩ := ihp hb'
      exact ⟨.bin _ c _, h1.lift (fun u => PolyTm.bin _ u _) (fun _ _ h => Eta1.binL h), .bin h2 hq⟩
    | binR hb' =>
      obtain ⟨c, h1, h2⟩ := ihq hb'
      exact ⟨.bin _ _ c, h1.lift (fun u => PolyTm.bin _ _ u) (fun _ _ h => Eta1.binR h), .bin hp h2⟩
  | bind _ ih =>
    cases hb with
    | bind hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.bind _ _ c, h1.lift (PolyTm.bind _ _) (fun _ _ h => Eta1.bind h), .bind h2⟩
  | tbind _ ih =>
    cases hb with
    | tbind hb' =>
      obtain ⟨c, h1, h2⟩ := ih hb'
      exact ⟨.tbind _ c, h1.lift (PolyTm.tbind _) (fun _ _ h => Eta1.tbind h), .tbind h2⟩
  | @beta b b' x x' hbody hx ihb ihx =>
    cases hb with
    | @appL _ f _ hlam =>
      generalize hu : PolyTm.lam b = u0 at hlam
      cases hlam with
      | eta =>
        simp only [PolyTm.lam.injEq] at hu
        cases hbody with
        | app hf hdb =>
          simp only [PolyTm.app.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
          cases hdb with
          | db =>
            obtain ⟨f', hf', rfl⟩ := parBeta_pshift_inv hf
            simp only [pinst, Nat.not_lt_zero, ite_false, ite_true, pshift_zero,
              pinst_pshift_cancel]
            exact ⟨.app f' x', .refl, .app hf' hx⟩
        | @beta g g' y y' hg hy =>
          simp only [PolyTm.app.injEq] at hu; obtain ⟨hf, rfl⟩ := hu
          cases hy with
          | db =>
            cases f with
            | lam f0 =>
              simp only [pshift, PolyTm.lam.injEq] at hf; subst hf
              obtain ⟨f0', hf0', rfl⟩ := parBeta_pshift_inv hg
              rw [pinst_db0_pshift1_gen T 0 f0']
              exact ⟨pinst T 0 x' f0', .refl, .beta hf0' hx⟩
            | _ => simp [pshift] at hf
        | _ => cases hu
      | lam hb' =>
        simp only [PolyTm.lam.injEq] at hu; subst hu
        obtain ⟨c, h1, h2⟩ := ihb hb'
        exact ⟨pinst T 0 x' c, h1.lift (pinst T 0 x') (fun _ _ h => eta1_pinst_body h), .beta h2 hx⟩
      | _ => cases hu
    | appR hx' =>
      obtain ⟨c, h1, h2⟩ := ihx hx'
      have hsub : ReflTransGen (Eta1 T) (pinst T 0 x' b') (pinst T 0 c b') := by
        clear h2
        induction h1 with
        | refl => exact .refl
        | tail _ hstep ih => exact ReflTransGen.trans ih (eta1_star_pinst_arg hstep b')
      exact ⟨pinst T 0 c b', hsub, .beta hbody h2⟩
  | @tbeta b b' a hbody ihb =>
    cases hb with
    | @typeApp _ f _ htlam =>
      generalize hu : PolyTm.typeLam b = u0 at htlam
      cases htlam with
      | teta =>
        simp only [PolyTm.typeLam.injEq] at hu
        cases hbody with
        | typeApp hf =>
          simp only [PolyTm.typeApp.injEq] at hu; obtain ⟨rfl, rfl⟩ := hu
          obtain ⟨f', hf', rfl⟩ := parBeta_ptshift_inv hf
          simp only [ptinst, T.inst_var0_zero, ptinst_ptshift_cancel]
          exact ⟨.typeApp f' a, .refl, .typeApp hf'⟩
        | @tbeta g g' a0 hg =>
          simp only [PolyTm.typeApp.injEq] at hu; obtain ⟨hf, rfl⟩ := hu
          cases f with
          | typeLam f0 =>
            simp only [ptshift, PolyTm.typeLam.injEq] at hf; subst hf
            obtain ⟨f0', hf0', rfl⟩ := parBeta_ptshift_inv hg
            rw [ptinst_var0_ptshift1_gen T 0 f0']
            exact ⟨ptinst T 0 a f0', .refl, .tbeta hf0'⟩
          | _ => simp [ptshift] at hf
        | _ => cases hu
      | typeLam hb' =>
        simp only [PolyTm.typeLam.injEq] at hu; subst hu
        obtain ⟨c, h1, h2⟩ := ihb hb'
        exact ⟨ptinst T 0 a c, h1.lift (ptinst T 0 a) (fun _ _ h => eta1_ptinst h), .tbeta h2⟩
      | _ => cases hu

/-! ## Section 6: Combined `β + tβ + η + tη` Step, Confluence, Church-Rosser, and Congruences -/

/-- Combined polymorphic reduction step: parallel `β + tβ` or single-step `η + tη`. -/
def Step (T : TypeOps Tp) (u v : PTm) : Prop := ParBeta T u v ∨ Eta1 T u v

/-- Reflexive-transitive-symmetric closure (`β + tβ + η + tη` convertibility). -/
inductive Conv (T : TypeOps Tp) : PTm → PTm → Prop
  | refl {a : PTm} : Conv T a a
  | step {a b : PTm} : Step T a b → Conv T a b
  | symm {a b : PTm} : Conv T a b → Conv T b a
  | trans {a b c : PTm} : Conv T a b → Conv T b c → Conv T a c

theorem conv_of_star {T : TypeOps Tp} {a b : PTm} (h : ReflTransGen (Step T) a b) : Conv T a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .trans ih (.step hstep)

theorem conv_to_eqvGen {T : TypeOps Tp} {a b : PTm} (h : Conv T a b) : EqvGen (Step T) a b := by
  induction h with
  | refl => exact .refl _
  | step hs => exact .rel _ _ hs
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem conv_of_eqvGen {T : TypeOps Tp} {a b : PTm} (h : EqvGen (Step T) a b) : Conv T a b := by
  induction h with
  | rel _ _ hs => exact .step hs
  | refl _ => exact .refl
  | symm _ _ _ ih => exact .symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2

/-- **Main Confluence Theorem:** `Step T` (`β + tβ + η + tη`) is unconditionally confluent
for every `TypeOps Tp`, via Takahashi's complete development, reflexive diamond for `η + tη`,
and Hindley-Rosen commutation. -/
theorem step_confluent (T : TypeOps Tp) :
    Confluent (Step (Atom := Atom) (UnaryOp := UnaryOp) (BinOp := BinOp)
      (BindOp := BindOp) (TBindOp := TBindOp) T) :=
  hindley_rosen
    (confluent_of_reflDiamond (fun h1 h2 => by
      obtain ⟨c, hc1, hc2⟩ := parBeta_diamond h1 h2
      exact ⟨c, Or.inr hc1, Or.inr hc2⟩))
    (confluent_of_reflDiamond eta1_reflDiamond)
    (commute_star parBeta_eta1_commute)

/-- **Church-Rosser Theorem** for polymorphic `β + tβ + η + tη` convertibility. -/
theorem conv_church_rosser {T : TypeOps Tp} {a b : PTm} (h : Conv T a b) :
    ∃ c, ReflTransGen (Step T) a c ∧ ReflTransGen (Step T) b c :=
  (step_confluent T).eqvGen_iff_join.mp (conv_to_eqvGen h)

/-- Convertibility coincides with joinability under `Step T`. -/
theorem conv_iff_join {T : TypeOps Tp} {a b : PTm} :
    Conv T a b ↔ Join (ReflTransGen (Step T)) a b :=
  ⟨conv_church_rosser, fun ⟨_, ha, hb⟩ => .trans (conv_of_star ha) (.symm (conv_of_star hb))⟩

/-- **Uniqueness of Normal Forms:** convertible reflexive-normal terms are identical. -/
theorem conv_normal_eq {T : TypeOps Tp} {a b : PTm} (hconv : Conv T a b)
    (ha : IsReflNormal (Step T) a) (hb : IsReflNormal (Step T) b) : a = b :=
  eqvGen_reflNormal_eq (step_confluent T) (conv_to_eqvGen hconv) ha hb

/-! ### Congruence lemmas for `Conv` -/

theorem conv_app {T : TypeOps Tp} {f f' x x' : PTm} (hf : Conv T f f') (hx : Conv T x x') :
    Conv T (.app f x) (.app f' x') := by
  have hL : Conv T (.app f x) (.app f' x) := by
    clear hx
    induction hf with
    | refl => exact .refl
    | step hs => exact .step (hs.elim (fun h => Or.inl (.app h (parBeta_refl T x))) (fun h => Or.inr (.appL h)))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have hR : Conv T (.app f' x) (.app f' x') := by
    clear hL hf
    induction hx with
    | refl => exact .refl
    | step hs => exact .step (hs.elim (fun h => Or.inl (.app (parBeta_refl T f') h)) (fun h => Or.inr (.appR h)))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans hL hR

theorem conv_lam {T : TypeOps Tp} {b b' : PTm} (hb : Conv T b b') :
    Conv T (.lam b) (.lam b') := by
  induction hb with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (.lam h)) (fun h => Or.inr (.lam h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_typeApp {T : TypeOps Tp} {f f' : PTm} {a : Tp} (hf : Conv T f f') :
    Conv T (.typeApp f a) (.typeApp f' a) := by
  induction hf with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (.typeApp h)) (fun h => Or.inr (.typeApp h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_typeLam {T : TypeOps Tp} {b b' : PTm} (hb : Conv T b b') :
    Conv T (.typeLam b) (.typeLam b') := by
  induction hb with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (.typeLam h)) (fun h => Or.inr (.typeLam h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_unary {T : TypeOps Tp} {op : UnaryOp} {p p' : PTm} (hp : Conv T p p') :
    Conv T (.unary op p) (.unary op p') := by
  induction hp with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (.unary h)) (fun h => Or.inr (.unary h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_bin {T : TypeOps Tp} {op : BinOp} {p p' q q' : PTm}
    (hp : Conv T p p') (hq : Conv T q q') :
    Conv T (.bin op p q) (.bin op p' q') := by
  have hL : Conv T (.bin op p q) (.bin op p' q) := by
    clear hq
    induction hp with
    | refl => exact .refl
    | step hs => exact .step (hs.elim (fun h => Or.inl (.bin h (parBeta_refl T q))) (fun h => Or.inr (.binL h)))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have hR : Conv T (.bin op p' q) (.bin op p' q') := by
    clear hL hp
    induction hq with
    | refl => exact .refl
    | step hs => exact .step (hs.elim (fun h => Or.inl (.bin (parBeta_refl T p') h)) (fun h => Or.inr (.binR h)))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans hL hR

theorem conv_bind {T : TypeOps Tp} {op : BindOp} {a : Tp} {b b' : PTm} (hb : Conv T b b') :
    Conv T (.bind op a b) (.bind op a b') := by
  induction hb with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (.bind h)) (fun h => Or.inr (.bind h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_tbind {T : TypeOps Tp} {op : TBindOp} {b b' : PTm} (hb : Conv T b b') :
    Conv T (.tbind op b) (.tbind op b') := by
  induction hb with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (.tbind h)) (fun h => Or.inr (.tbind h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_pshift {T : TypeOps Tp} {c k : Nat} {u v : PTm} (h : Conv T u v) :
    Conv T (pshift c k u) (pshift c k v) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (parBeta_pshift h)) (fun h => Or.inr (eta1_pshift h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_ptshift {T : TypeOps Tp} {c k : Nat} {u v : PTm} (h : Conv T u v) :
    Conv T (ptshift T c k u) (ptshift T c k v) := by
  induction h with
  | refl => exact .refl
  | step hs => exact .step (hs.elim (fun h => Or.inl (parBeta_ptshift h)) (fun h => Or.inr (eta1_ptshift h)))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem conv_pinst {T : TypeOps Tp} {d : Nat} {n n' m m' : PTm}
    (hn : Conv T n n') (hm : Conv T m m') :
    Conv T (pinst T d n m) (pinst T d n' m') := by
  have h1 : Conv T (pinst T d n m) (pinst T d n' m) := by
    clear hm
    induction hn with
    | refl => exact .refl
    | step hs =>
      rcases hs with hpb | he
      · exact .step (Or.inl (parBeta_pinst hpb (parBeta_refl T m)))
      · exact conv_of_star (ReflTransGen.mono (fun _ _ s => Or.inr s) _ _ (eta1_star_pinst_arg he m))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  have h2 : Conv T (pinst T d n' m) (pinst T d n' m') := by
    clear h1 hn
    induction hm with
    | refl => exact .refl
    | step hs =>
      rcases hs with hpb | he
      · exact .step (Or.inl (parBeta_pinst (parBeta_refl T n') hpb))
      · exact .step (Or.inr (eta1_pinst_body he))
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  exact .trans h1 h2

theorem conv_ptinst {T : TypeOps Tp} {d : Nat} {t : Tp} {m m' : PTm} (hm : Conv T m m') :
    Conv T (ptinst T d t m) (ptinst T d t m') := by
  induction hm with
  | refl => exact .refl
  | step hs =>
    rcases hs with hpb | he
    · exact .step (Or.inl (parBeta_ptinst hpb))
    · exact .step (Or.inr (eta1_ptinst he))
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-! ### Free-variable preservation under `ParBeta`, `Eta1`, and `Step` -/

@[simp] theorem pfv_ptshift (T : TypeOps Tp) (c k : Nat) (m : PTm) :
    pfv (ptshift T c k m) = pfv m := by
  induction m generalizing c <;> simp [ptshift, pfv, *]

@[simp] theorem pfv_ptinst (T : TypeOps Tp) (d : Nat) (t : Tp) (m : PTm) :
    pfv (ptinst T d t m) = pfv m := by
  induction m generalizing d <;> simp [ptinst, pfv, *]

theorem pfv_pshift_le (c k : Nat) (m : PTm) : pfv (pshift c k m) ≤ pfv m + k := by
  induction m generalizing c with
  | db i => simp only [pshift]; split <;> simp [pfv]; omega
  | atom _ => simp [pshift, pfv]
  | app f x ihf ihx => simp only [pshift, pfv]; have := ihf c; have := ihx c; omega
  | lam b ih => simp only [pshift, pfv]; have := ih (c + 1); omega
  | typeApp f _ ih => exact ih c
  | typeLam b ih => exact ih c
  | unary _ p ih => exact ih c
  | bin _ p q ihp ihq => simp only [pshift, pfv]; have := ihp c; have := ihq c; omega
  | bind _ _ b ih => simp only [pshift, pfv]; have := ih (c + 1); omega
  | tbind _ b ih => exact ih c

theorem pfv_le_of_pshift_le {c m : Nat} {w : PTm}
    (hw : pfv (pshift c 1 w) ≤ m + 1) (hcm : c ≤ m) : pfv w ≤ m := by
  induction w generalizing c m with
  | db i =>
    simp only [pshift] at hw
    split at hw <;> simp only [pfv] at hw ⊢ <;> omega
  | atom _ => exact Nat.zero_le _
  | app f x ihf ihx =>
    simp only [pshift, pfv, Nat.max_le] at hw
    exact Nat.max_le.mpr ⟨ihf hw.1 hcm, ihx hw.2 hcm⟩
  | lam b ih =>
    simp only [pshift, pfv] at hw ⊢
    have := ih (c := c + 1) (m := m + 1) (by omega) (by omega); omega
  | typeApp f _ ih => exact ih hw hcm
  | typeLam b ih => exact ih hw hcm
  | unary _ p ih => exact ih hw hcm
  | bin _ p q ihp ihq =>
    simp only [pshift, pfv, Nat.max_le] at hw
    exact Nat.max_le.mpr ⟨ihp hw.1 hcm, ihq hw.2 hcm⟩
  | bind _ _ b ih =>
    simp only [pshift, pfv] at hw ⊢
    have := ih (c := c + 1) (m := m + 1) (by omega) (by omega); omega
  | tbind _ b ih => exact ih hw hcm

theorem pfv_pinst_le (T : TypeOps Tp) (d : Nat) (n m : PTm) :
    pfv (pinst T d n m) ≤ max (pfv m - 1) (pfv n + d) := by
  induction m generalizing d n with
  | db i =>
    simp only [pinst]
    split
    · simp only [pfv]; omega
    · split
      · have := pfv_pshift_le 0 d n; omega
      · simp only [pfv]; omega
  | atom _ => simp [pinst, pfv]
  | app f x ihf ihx => simp only [pinst, pfv]; have := ihf d n; have := ihx d n; omega
  | lam b ih => simp only [pinst, pfv]; have := ih (d + 1) n; omega
  | typeApp f _ ih => exact ih d n
  | typeLam b ih =>
    simp only [pinst, pfv]
    have := ih d (ptshift T 0 1 n); rwa [pfv_ptshift] at this
  | unary _ p ih => exact ih d n
  | bin _ p q ihp ihq => simp only [pinst, pfv]; have := ihp d n; have := ihq d n; omega
  | bind _ _ b ih => simp only [pinst, pfv]; have := ih (d + 1) n; omega
  | tbind _ b ih =>
    simp only [pinst, pfv]
    have := ih d (ptshift T 0 1 n); rwa [pfv_ptshift] at this

theorem pfv_parBeta_le {T : TypeOps Tp} {u v : PTm} (h : ParBeta T u v) : pfv v ≤ pfv u := by
  induction h with
  | db | atom => exact Nat.le_refl _
  | app _ _ ihf ihx => simp only [pfv]; omega
  | lam _ ih => simp only [pfv]; omega
  | typeApp _ ih => exact ih
  | typeLam _ ih => exact ih
  | unary _ ih => exact ih
  | bin _ _ ihp ihq => simp only [pfv]; omega
  | bind _ ih => simp only [pfv]; omega
  | tbind _ ih => exact ih
  | @beta b b' x x' _ _ ihb ihx =>
    simp only [pfv] at ihb ihx ⊢
    have := pfv_pinst_le T 0 x' b'; omega
  | @tbeta b b' a _ ih =>
    simp only [pfv, pfv_ptinst]; exact ih

theorem pfv_eta1_le {T : TypeOps Tp} {u v : PTm} (h : Eta1 T u v) : pfv v ≤ pfv u := by
  induction h with
  | @eta f =>
    simp only [pfv]
    exact pfv_le_of_pshift_le (c := 0) (m := max (pfv (pshift 0 1 f)) 1 - 1) (by omega) (Nat.zero_le _)
  | @teta f => simp [pfv]
  | appL _ ih | appR _ ih => simp only [pfv]; omega
  | lam _ ih => simp only [pfv]; omega
  | typeApp _ ih => exact ih
  | typeLam _ ih => exact ih
  | unary _ ih => exact ih
  | binL _ ih | binR _ ih => simp only [pfv]; omega
  | bind _ ih => simp only [pfv]; omega
  | tbind _ ih => exact ih

theorem pfv_step_star_le {T : TypeOps Tp} {u v : PTm} (h : ReflTransGen (Step T) u v) :
    pfv v ≤ pfv u := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih =>
    rcases hstep with hpb | heta
    · exact Nat.le_trans (pfv_parBeta_le hpb) ih
    · exact Nat.le_trans (pfv_eta1_le heta) ih

end PolyAlgebra

/-! ## Section 7: Positive and Negative Controls -/

section Controls

private abbrev MonoTm := PolyTm Bool Unit PEmpty.{1} PEmpty.{1} PEmpty.{1} PEmpty.{1}

/-- Positive control 1: combined `tβ` + `η` convertibility joins. -/
example : Conv TypeOps.unit
    (.typeApp (.typeLam (.lam (.app (.atom true) (.db 0)))) () : MonoTm)
    (.atom true) :=
  .trans (b := .lam (.app (.atom true) (.db 0)))
    (.step (Or.inl (.tbeta (parBeta_refl TypeOps.unit _))))
    (.step (Or.inr (.eta (f := .atom true))))

/-- Negative control 1: distinct atoms are reflexive-normal and therefore non-convertible. -/
example : ¬ Conv TypeOps.unit (.atom true : MonoTm) (.atom false) := by
  intro h
  have hn : ∀ b : Bool, IsReflNormal (Step TypeOps.unit) (.atom b : MonoTm) := by
    intro b v hv
    rcases hv with hpb | he
    · cases hpb; rfl
    · cases he
  have heq := conv_normal_eq h (hn true) (hn false)
  cases heq

/-- Negative control 2: distinct de Bruijn variables are non-convertible. -/
example : ¬ Conv TypeOps.unit (.db 0 : MonoTm) (.db 1) := by
  intro h
  have hn : ∀ i : Nat, IsReflNormal (Step TypeOps.unit) (.db i : MonoTm) := by
    intro i v hv
    rcases hv with hpb | he
    · cases hpb; rfl
    · cases he
  have heq := conv_normal_eq h (hn 0) (hn 1)
  cases heq

end Controls

#print axioms commute_star
#print axioms confluent_of_reflDiamond
#print axioms hindley_rosen
#print axioms step_confluent
#print axioms conv_church_rosser
#print axioms conv_normal_eq

end Mettapedia.Logic.PolymorphicBetaEtaConfluence
