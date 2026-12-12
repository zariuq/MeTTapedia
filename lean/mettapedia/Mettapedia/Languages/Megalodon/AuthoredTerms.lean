module

public import Mettapedia.Languages.Megalodon.RuleModuleLazyConv
public import Mettapedia.OSLF.MeTTaIL.Substitution

/-!
# Megalodon's terms in the notation of an authored presentation

The kernel counts the binders of terms and those of types apart. An authored presentation counts all binders together, as
every `Pattern` does. `termOf` writes a kernel term as such a pattern, given the place of every variable of the two
sorts.

* Substitution under the two betas is the instantiation of the pattern (`instantiate_term`, `instantiate_type`). For
  terms, no type binder of the body may capture a term variable (`tmBindClosed`), as everywhere in the kernel.
* The shifts of the two etas are the lifting of the pattern (`lift_term`, `lift_type`).
* Different terms are written differently (`termOf_injective`), and a closed term is written the same everywhere
  (`termOf_closed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.AuthoredTerms

open Mettapedia.Languages.Megalodon.RuleModuleBindings (UNat Name Tp Tm)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar instantiateBVarAt)

/-- The names of constants and the numbers of primitives, as free variables. -/
structure Spelling where
  /-- A constant. -/
  name : Name → String
  /-- A primitive or a base type. -/
  index : UNat → String
  /-- Different constants have different names. -/
  name_injective : Function.Injective name
  /-- So have primitives. -/
  index_injective : Function.Injective index

/-- The places of the variables under a binder of their own sort, whose variable is the nearest one. -/
def under (place : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => place i + 1

/-- The places of the variables under a binder of the other sort. -/
def past (place : ℕ → ℕ) (i : ℕ) : ℕ := place i + 1

variable (s : Spelling)

/-- A type. -/
def typeOf (τ : ℕ → ℕ) : Tp → Pattern
  | .var i => .bvar (τ i.toNat)
  | .prop => .apply "Prop" []
  | .base i => .apply "Base" [.fvar (s.index i)]
  | .arr a b => .apply "Arr" [typeOf τ a, typeOf τ b]
  | .all a => .apply "Forall" [.lambda none (typeOf (under τ) a)]

/-- **A term**, its term variables at the places `ρ` and its type variables at the places `τ`. -/
def termOf (ρ τ : ℕ → ℕ) : Tm → Pattern
  | .db i => .bvar (ρ i.toNat)
  | .named n => .apply "Named" [.fvar (s.name n)]
  | .prim i => .apply "Prim" [.fvar (s.index i)]
  | .app f x => .apply "App" [termOf ρ τ f, termOf ρ τ x]
  | .lam a b => .apply "Lam" [typeOf s τ a, .lambda none (termOf (under ρ) (past τ) b)]
  | .imp p q => .apply "Imp" [termOf ρ τ p, termOf ρ τ q]
  | .all a b => .apply "All" [typeOf s τ a, .lambda none (termOf (under ρ) (past τ) b)]
  | .typeApp f a => .apply "TypeApp" [termOf ρ τ f, typeOf s τ a]
  | .typeLam b => .apply "TypeLam" [.lambda none (termOf (past ρ) (under τ) b)]
  | .typeAll b => .apply "TypeAll" [.lambda none (termOf (past ρ) (under τ) b)]

variable {s} {ρ ρ' τ τ' τ₀ : ℕ → ℕ}

/-! ## Lifting -/

theorem under_lift (c k : ℕ) (place : ℕ → ℕ) :
    (fun i => if c + 1 ≤ under place i then under place i + k else under place i) =
      under fun i => if c ≤ place i then place i + k else place i := by
  funext i
  cases i with
  | zero => simp [under]
  | succ i => simp only [under, Nat.add_le_add_iff_right]; split <;> omega

theorem past_lift (c k : ℕ) (place : ℕ → ℕ) :
    (fun i => if c + 1 ≤ past place i then past place i + k else past place i) =
      past fun i => if c ≤ place i then place i + k else place i := by
  funext i
  simp only [past, Nat.add_le_add_iff_right]
  split <;> omega

theorem lift_typeOf (c k : ℕ) (a : Tp) :
    liftBVars c k (typeOf s τ a) = typeOf s (fun i => if c ≤ τ i then τ i + k else τ i) a := by
  induction a generalizing c τ with
  | var i => simp only [typeOf, liftBVars, ge_iff_le]; split <;> rfl
  | all a ih => simp only [typeOf, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList, ih, under_lift]
  | _ => simp_all [typeOf, liftBVars]

theorem lift_termOf (c k : ℕ) (t : Tm) : liftBVars c k (termOf s ρ τ t) =
    termOf s (fun i => if c ≤ ρ i then ρ i + k else ρ i) (fun i => if c ≤ τ i then τ i + k else τ i) t := by
  induction t generalizing c ρ τ with
  | db i => simp only [termOf, liftBVars, ge_iff_le]; split <;> rfl
  | lam a b ih | all a b ih => simp [termOf, liftBVars, lift_typeOf, ih, under_lift, past_lift]
  | typeLam b ih | typeAll b ih => simp [termOf, liftBVars, ih, under_lift, past_lift]
  | typeApp f a ih => simp [termOf, liftBVars, lift_typeOf, ih]
  | _ => simp_all [termOf, liftBVars]

theorem under_shift (c k : ℕ) (place : ℕ → ℕ) :
    (fun i => under place (if i < c + 1 then i else k + i)) = under fun i => place (if i < c then i else k + i) := by
  funext i
  cases i with
  | zero => simp [under]
  | succ i => by_cases h : i < c <;> simp [h, under, ← Nat.add_assoc]

theorem typeOf_shift (c k : ℕ) (a : Tp) :
    typeOf s τ (tpShift c k a) = typeOf s (fun i => τ (if i < c then i else k + i)) a := by
  induction a generalizing c τ with
  | var i => simp only [typeOf, tpShift]; split <;> simp [UNat.toNat_ofNat]
  | all a ih => simp only [typeOf, tpShift, ih, under_shift]
  | _ => simp_all [typeOf, tpShift]

theorem termOf_shift (c k : ℕ) (t : Tm) :
    termOf s ρ τ (tmShift c k t) = termOf s (fun i => ρ (if i < c then i else k + i)) τ t := by
  induction t generalizing c ρ τ with
  | db i => simp only [termOf, tmShift]; split <;> simp [UNat.toNat_ofNat]
  | lam a b ih | all a b ih => simp only [termOf, tmShift, ih, under_shift]
  | typeLam b ih | typeAll b ih => simp only [termOf, tmShift, ih]; rfl
  | _ => simp_all [termOf, tmShift]

theorem termOf_tshift (c k : ℕ) (t : Tm) :
    termOf s ρ τ (tmTShift c k t) = termOf s ρ (fun i => τ (if i < c then i else k + i)) t := by
  induction t generalizing c ρ τ with
  | lam a b ih | all a b ih => simp only [termOf, tmTShift, ih, typeOf_shift]; rfl
  | typeLam b ih | typeAll b ih => simp only [termOf, tmTShift, ih, under_shift]
  | typeApp f a ih => simp only [termOf, tmTShift, ih, typeOf_shift]
  | _ => simp_all [termOf, tmTShift]

/-- **Under an abstraction over terms, a term is lifted.** -/
theorem lift_term (t : Tm) :
    liftBVars 0 1 (termOf s ρ τ t) = termOf s (under ρ) (past τ) (tmShift 0 1 t) := by
  rw [lift_termOf, termOf_shift]
  congr 1
  funext i
  simp [under, Nat.add_comm 1 i]

/-- **Under an abstraction over types, a term is lifted.** -/
theorem lift_type (t : Tm) :
    liftBVars 0 1 (termOf s ρ τ t) = termOf s (past ρ) (under τ) (tmTShift 0 1 t) := by
  rw [lift_termOf, termOf_tshift]
  congr 1
  funext i
  simp [under, Nat.add_comm 1 i]

/-! ## Instantiation -/

/-- A place, once the one at `k` is gone. -/
def drop (k p : ℕ) : ℕ := if p < k then p else p - 1

/-- The places `τ` avoid `k`, and they are `τ'` once `k` is gone. -/
def Avoids (k : ℕ) (τ τ' : ℕ → ℕ) (i : ℕ) : Prop := τ i ≠ k ∧ τ' i = drop k (τ i)

theorem avoids_above {k i : ℕ} (lt : k < τ i) (eq : τ' i + 1 = τ i) : Avoids k τ τ' i :=
  ⟨by omega, by simp only [drop, show ¬τ i < k by omega, ite_false]; omega⟩

theorem Avoids.under {k n : ℕ} (avoids : ∀ i < n, Avoids k τ τ' i) :
    ∀ i < n + 1, Avoids (k + 1) (under τ) (under τ') i := by
  intro i lt
  cases i with
  | zero => exact ⟨by simp [AuthoredTerms.under], by simp [AuthoredTerms.under, drop]⟩
  | succ i =>
      obtain ⟨ne, eq⟩ := avoids i (by omega)
      refine ⟨by simpa [AuthoredTerms.under] using ne, ?_⟩
      simp only [AuthoredTerms.under, eq, drop, Nat.add_lt_add_iff_right]
      split <;> omega

theorem Avoids.past {k i : ℕ} (avoids : Avoids k τ τ' i) : Avoids (k + 1) (past τ) (past τ') i := by
  obtain ⟨ne, eq⟩ := avoids
  refine ⟨by simpa [AuthoredTerms.past] using ne, ?_⟩
  simp only [AuthoredTerms.past, eq, drop, Nat.add_lt_add_iff_right]
  split <;> omega

theorem instantiate_place {k p : ℕ} {v : Pattern} (ne : p ≠ k) : instantiateBVarAt k v (.bvar p) = .bvar (drop k p) := by
  simp only [instantiateBVarAt, drop, ne, ite_false]
  split <;> rfl

theorem instantiate_typeOf_avoiding {k n : ℕ} {v : Pattern} {a : Tp} (bound : tpFtv a ≤ n)
    (avoids : ∀ i < n, Avoids k τ τ' i) : instantiateBVarAt k v (typeOf s τ a) = typeOf s τ' a := by
  induction a generalizing k n τ τ' with
  | var i =>
      obtain ⟨ne, eq⟩ := avoids i.toNat (by simp only [tpFtv] at bound; omega)
      simp only [typeOf, instantiate_place ne, eq]
  | all a ih =>
      simp only [typeOf, instantiateBVarAt, List.map_cons, List.map_nil]
      rw [ih (n := n + 1) (by simp only [tpFtv] at bound; omega) (Avoids.under avoids)]
  | arr a b iha ihb =>
      simp only [tpFtv, Nat.max_le] at bound
      simp only [typeOf, instantiateBVarAt, List.map_cons, List.map_nil, iha bound.1 avoids, ihb bound.2 avoids]
  | _ => simp [typeOf, instantiateBVarAt]

theorem instantiate_typeOf_all {k : ℕ} {v : Pattern} (a : Tp) (avoids : ∀ i, Avoids k τ τ' i) :
    instantiateBVarAt k v (typeOf s τ a) = typeOf s τ' a :=
  instantiate_typeOf_avoiding (le_refl _) fun i _ => avoids i

/-- A term whose free variables avoid the place is only renumbered. -/
theorem instantiate_termOf_avoiding {k n : ℕ} {v : Pattern} {b : Tm} (bound : tmFv b ≤ n)
    (terms : ∀ i < n, Avoids k ρ ρ' i) (types : ∀ i, Avoids k τ τ' i) :
    instantiateBVarAt k v (termOf s ρ τ b) = termOf s ρ' τ' b := by
  induction b generalizing k n ρ ρ' τ τ' with
  | db i =>
      obtain ⟨ne, eq⟩ := terms i.toNat (by simp only [tmFv] at bound; omega)
      simp only [termOf, instantiate_place ne, eq]
  | app f x ihf ihx | imp f x ihf ihx =>
      simp only [tmFv, Nat.max_le] at bound
      simp only [termOf, instantiateBVarAt, List.map_cons, List.map_nil, ihf bound.1 terms types,
        ihx bound.2 terms types]
  | lam a b ih | all a b ih =>
      simp only [termOf, instantiateBVarAt, List.map_cons, List.map_nil, instantiate_typeOf_all a types]
      rw [ih (n := n + 1) (by simp only [tmFv] at bound; omega) (Avoids.under terms) fun i => (types i).past]
  | typeApp f a ih =>
      simp only [termOf, instantiateBVarAt, List.map_cons, List.map_nil, instantiate_typeOf_all a types,
        ih bound terms types]
  | typeLam b ih | typeAll b ih =>
      simp only [termOf, instantiateBVarAt, List.map_cons, List.map_nil]
      rw [ih bound (fun i lt => (terms i lt).past) fun i => Avoids.under (n := i + 1) (fun j _ => types j) i (by omega)]
  | _ => simp [termOf, instantiateBVarAt]

/-- The places under `d` binders of terms. -/
def within (d : ℕ) (place : ℕ → ℕ) (i : ℕ) : ℕ := if i < d then i else place (i - d) + d

theorem under_within (d : ℕ) (place : ℕ → ℕ) : under (within d place) = within (d + 1) place := by
  funext i
  cases i with
  | zero => simp [under, within]
  | succ i =>
      simp only [under, within, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      split <;> omega

theorem types_avoid (d i : ℕ) : Avoids d (fun i => past τ i + d) (fun i => τ i + d) i :=
  avoids_above (by simp only [past]; omega) (by simp only [past]; omega)

theorem instantiate_termOf {d : ℕ} {x b : Tm} (closed : tmBindClosed b = true) :
    instantiateBVarAt d (termOf s ρ τ x) (termOf s (within d (under ρ)) (fun i => past τ i + d) b) =
      termOf s (within d ρ) (fun i => τ i + d) (tmInst d x b) := by
  induction b generalizing d with
  | db i =>
      simp only [termOf, tmInst]
      by_cases inner : i.toNat < d
      · simp [instantiateBVarAt, termOf, within, inner]
      · by_cases here : i.toNat = d
        · simp only [instantiateBVarAt, within, here, lt_irrefl, ite_false, Nat.sub_self, under, Nat.zero_add, ite_true,
            lift_termOf, termOf_shift]
          exact congrArg₂ (fun ρ τ => termOf s ρ τ x) (funext fun i => by simp) (funext fun i => by simp)
        · obtain ⟨m, eq⟩ : ∃ m, i.toNat = d + 1 + m := ⟨i.toNat - d - 1, by omega⟩
          have place : within d (under ρ) i.toNat = ρ m + 1 + d := by
            simp [within, inner, show i.toNat - d = m + 1 by omega, under]
          simp only [inner, here, ite_false, termOf, place, UNat.toNat_ofNat]
          rw [instantiate_place (by omega)]
          simp [drop, within, show ¬ρ m + 1 + d < d by omega, show ¬i.toNat - 1 < d by omega,
            show i.toNat - 1 - d = m by omega]
  | app f x ihf ihx | imp f x ihf ihx =>
      simp only [tmBindClosed, Bool.and_eq_true] at closed
      simp only [termOf, tmInst, instantiateBVarAt, List.map_cons, List.map_nil, ihf closed.1, ihx closed.2]
  | lam a b ih | all a b ih =>
      simp only [termOf, tmInst, instantiateBVarAt, List.map_cons, List.map_nil,
        instantiate_typeOf_all a (types_avoid (τ := τ) d), under_within]
      exact congrArg (fun body => Pattern.apply _ [_, .lambda none body]) (ih (d := d + 1) closed)
  | typeApp f a ih =>
      simp only [termOf, tmInst, instantiateBVarAt, List.map_cons, List.map_nil, ih closed,
        instantiate_typeOf_all a (types_avoid (τ := τ) d)]
  | typeLam b _ | typeAll b _ =>
      simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at closed
      simp only [termOf, tmInst, instantiateBVarAt, List.map_cons, List.map_nil, tmInst_fv_noop (show tmFv b ≤ d by omega)]
      rw [instantiate_termOf_avoiding (n := 0) (by omega) (fun i lt => by omega)
        fun i => Avoids.under (n := i + 1) (fun j _ => types_avoid d j) i (by omega)]
  | _ => simp [termOf, tmInst, instantiateBVarAt]

/-- **The beta of terms is the instantiation of the pattern.** -/
theorem instantiate_term {x b : Tm} (closed : tmBindClosed b = true) :
    instantiateBVar (termOf s ρ τ x) (termOf s (under ρ) (past τ) b) = termOf s ρ τ (tmInst 0 x b) := by
  have := instantiate_termOf (s := s) (ρ := ρ) (τ := τ) (d := 0) (x := x) closed
  simpa [instantiateBVar, show within 0 (under ρ) = under ρ from funext fun i => by simp [within],
    show within 0 ρ = ρ from funext fun i => by simp [within]] using this

/-- The places of the type variables `τ`, with the variable `d` at the place `k`, and `τ'` once it is replaced by a type
whose variables stood at the places `τ₀`. -/
structure Replaces (d k : ℕ) (τ₀ τ τ' : ℕ → ℕ) : Prop where
  /-- The variables bound further in. -/
  inner : ∀ i < d, τ i < k ∧ τ' i = τ i
  /-- The variable replaced. -/
  here : τ d = k
  /-- The variables bound further out. -/
  outer : ∀ i, τ (d + 1 + i) = τ₀ i + k + 1 ∧ τ' (d + i) = τ₀ i + k

theorem Replaces.under {d k : ℕ} (r : Replaces d k τ₀ τ τ') : Replaces (d + 1) (k + 1) τ₀ (under τ) (under τ') where
  inner i lt := by
    cases i with
    | zero => exact ⟨by simp [AuthoredTerms.under], rfl⟩
    | succ i =>
        obtain ⟨lt, eq⟩ := r.inner i (by omega)
        exact ⟨by simpa [AuthoredTerms.under] using lt, by simp [AuthoredTerms.under, eq]⟩
  here := by simp [AuthoredTerms.under, r.here]
  outer i := by
    obtain ⟨one, two⟩ := r.outer i
    rw [show d + 1 + 1 + i = d + 1 + i + 1 by omega, show d + 1 + i = d + i + 1 by omega]
    exact ⟨by simp only [AuthoredTerms.under, show d + i + 1 = d + 1 + i by omega, one]; omega,
      by simp only [AuthoredTerms.under, two]; omega⟩

theorem Replaces.past {d k : ℕ} (r : Replaces d k τ₀ τ τ') : Replaces d (k + 1) τ₀ (past τ) (past τ') where
  inner i lt := by
    obtain ⟨lt, eq⟩ := r.inner i lt
    exact ⟨by simpa [AuthoredTerms.past] using lt, by simp [AuthoredTerms.past, eq]⟩
  here := by simp [AuthoredTerms.past, r.here]
  outer i := by
    obtain ⟨one, two⟩ := r.outer i
    exact ⟨by simp only [AuthoredTerms.past, one]; omega, by simp only [AuthoredTerms.past, two]; omega⟩

theorem instantiate_type_typeOf {d k : ℕ} {t a : Tp} (r : Replaces d k τ₀ τ τ') :
    instantiateBVarAt k (typeOf s τ₀ t) (typeOf s τ a) = typeOf s τ' (tpInst d t a) := by
  induction a generalizing d k τ τ' with
  | var i =>
      simp only [typeOf, tpInst]
      by_cases inner : i.toNat < d
      · obtain ⟨lt, eq⟩ := r.inner _ inner
        simp [instantiateBVarAt, inner, lt, typeOf, eq]
      · by_cases here : i.toNat = d
        · simp only [instantiateBVarAt, here, r.here, lt_irrefl, ite_false, ite_true, lift_typeOf, typeOf_shift]
          congr 1
          funext i
          simp [(r.outer i).2]
        · obtain ⟨m, eq⟩ : ∃ m, i.toNat = d + 1 + m := ⟨i.toNat - d - 1, by omega⟩
          have outer := r.outer m
          simp only [inner, here, ite_false, typeOf, UNat.toNat_ofNat]
          rw [eq, outer.1, instantiate_place (by omega), show d + 1 + m - 1 = d + m by omega, outer.2]
          simp [drop, show ¬τ₀ m + k + 1 < k by omega]
  | all a ih => simp only [typeOf, tpInst, instantiateBVarAt, List.map_cons, List.map_nil, ih r.under]
  | arr a b iha ihb => simp only [typeOf, tpInst, instantiateBVarAt, List.map_cons, List.map_nil, iha r, ihb r]
  | _ => simp [typeOf, tpInst, instantiateBVarAt]

theorem instantiate_type_termOf {d k : ℕ} {t : Tp} {b : Tm} (r : Replaces d k τ₀ τ τ')
    (terms : ∀ i, Avoids k ρ ρ' i) :
    instantiateBVarAt k (typeOf s τ₀ t) (termOf s ρ τ b) = termOf s ρ' τ' (tmTInst d t b) := by
  induction b generalizing d k ρ ρ' τ τ' with
  | db i =>
      obtain ⟨ne, eq⟩ := terms i.toNat
      simp only [termOf, tmTInst, instantiate_place ne, eq]
  | app f x ihf ihx | imp f x ihf ihx =>
      simp only [termOf, tmTInst, instantiateBVarAt, List.map_cons, List.map_nil, ihf r terms, ihx r terms]
  | lam a b ih | all a b ih =>
      simp only [termOf, tmTInst, instantiateBVarAt, List.map_cons, List.map_nil, instantiate_type_typeOf r]
      rw [ih r.past fun i => Avoids.under (n := i + 1) (fun j _ => terms j) i (by omega)]
  | typeApp f a ih =>
      simp only [termOf, tmTInst, instantiateBVarAt, List.map_cons, List.map_nil, instantiate_type_typeOf r, ih r terms]
  | typeLam b ih | typeAll b ih =>
      simp only [termOf, tmTInst, instantiateBVarAt, List.map_cons, List.map_nil]
      rw [ih r.under fun i => (terms i).past]
  | _ => simp [termOf, tmTInst, instantiateBVarAt]

/-- **The beta of types is the instantiation of the pattern.** -/
theorem instantiate_type (a : Tp) (b : Tm) :
    instantiateBVar (typeOf s τ a) (termOf s (past ρ) (under τ) b) = termOf s ρ τ (tmTInst 0 a b) :=
  instantiate_type_termOf
    { inner := fun i lt => by omega
      here := rfl
      outer := fun i => ⟨by simp [Nat.add_comm 1 i, under], by simp⟩ }
    fun i => ⟨by simp [past], by simp [past, drop]⟩

/-! ## Different terms, and closed ones -/

theorem under_injective (injective : Function.Injective τ) : Function.Injective (under τ) := by
  intro i j eq
  cases i <;> cases j <;> simp_all [under, injective.eq_iff]

theorem past_injective (injective : Function.Injective τ) : Function.Injective (past τ) :=
  fun _ _ eq => injective (Nat.succ.inj eq)

theorem typeOf_injective (injective : Function.Injective τ) : Function.Injective (typeOf s τ) := by
  intro a
  induction a generalizing τ with
  | var i =>
      intro b eq
      cases b <;> simp [typeOf] at eq
      exact congrArg _ (UNat.toNat_injective (injective eq))
  | prop => intro b eq; cases b <;> simp_all [typeOf]
  | base i =>
      intro b eq
      cases b <;> simp [typeOf] at eq
      exact congrArg _ (s.index_injective eq)
  | arr a b iha ihb =>
      intro c eq
      cases c <;> simp [typeOf] at eq
      rw [iha injective eq.1, ihb injective eq.2]
  | all a ih =>
      intro b eq
      cases b <;> simp [typeOf] at eq
      rw [ih (under_injective injective) eq]

/-- **Different terms are written differently.** -/
theorem termOf_injective (terms : Function.Injective ρ) (types : Function.Injective τ) :
    Function.Injective (termOf s ρ τ) := by
  intro a
  induction a generalizing ρ τ with
  | db i =>
      intro b eq
      cases b <;> simp [termOf] at eq
      exact congrArg _ (UNat.toNat_injective (terms eq))
  | named n =>
      intro b eq
      cases b <;> simp [termOf] at eq
      exact congrArg _ (s.name_injective eq)
  | prim i =>
      intro b eq
      cases b <;> simp [termOf] at eq
      exact congrArg _ (s.index_injective eq)
  | app f x ihf ihx | imp f x ihf ihx =>
      intro b eq
      cases b <;> simp [termOf] at eq
      rw [ihf terms types eq.1, ihx terms types eq.2]
  | lam a b ih | all a b ih =>
      intro c eq
      cases c <;> simp [termOf] at eq
      rw [typeOf_injective types eq.1, ih (under_injective terms) (past_injective types) eq.2]
  | typeApp f a ih =>
      intro c eq
      cases c <;> simp [termOf] at eq
      rw [ih terms types eq.1, typeOf_injective types eq.2]
  | typeLam b ih | typeAll b ih =>
      intro c eq
      cases c <;> simp [termOf] at eq
      rw [ih (past_injective terms) (under_injective types) eq]

theorem under_agree {n m : ℕ} (le : n ≤ m + 1) (agree : ∀ i < m, τ i = τ' i) : ∀ i < n, under τ i = under τ' i := by
  intro i lt
  cases i with
  | zero => rfl
  | succ i => simp only [under, agree i (by omega)]

theorem past_agree {n : ℕ} (agree : ∀ i < n, τ i = τ' i) : ∀ i < n, past τ i = past τ' i :=
  fun i lt => congrArg (· + 1) (agree i lt)

theorem typeOf_agree {a : Tp} (agree : ∀ i < tpFtv a, τ i = τ' i) : typeOf s τ a = typeOf s τ' a := by
  induction a generalizing τ τ' with
  | var i => simp only [typeOf, agree i.toNat (by simp [tpFtv])]
  | arr a b iha ihb =>
      simp only [typeOf, iha fun i lt => agree i (by simp only [tpFtv]; omega),
        ihb fun i lt => agree i (by simp only [tpFtv]; omega)]
  | all a ih => simp only [typeOf, ih (under_agree (by simp only [tpFtv]; omega) agree)]
  | _ => rfl

theorem termOf_agree {t : Tm} (terms : ∀ i < tmFv t, ρ i = ρ' i) (types : ∀ i < tmFtv t, τ i = τ' i) :
    termOf s ρ τ t = termOf s ρ' τ' t := by
  induction t generalizing ρ ρ' τ τ' with
  | db i => simp only [termOf, terms i.toNat (by simp [tmFv])]
  | app f x ihf ihx | imp f x ihf ihx =>
      simp only [termOf, ihf (fun i lt => terms i (by simp only [tmFv]; omega))
        (fun i lt => types i (by simp only [tmFtv]; omega)), ihx (fun i lt => terms i (by simp only [tmFv]; omega))
        fun i lt => types i (by simp only [tmFtv]; omega)]
  | lam a b ih | all a b ih =>
      simp only [termOf, typeOf_agree (a := a) fun i lt => types i (by simp only [tmFtv]; omega),
        ih (under_agree (by simp only [tmFv]; omega) terms)
          (past_agree fun i lt => types i (by simp only [tmFtv]; omega))]
  | typeApp f a ih =>
      simp only [termOf, ih terms fun i lt => types i (by simp only [tmFtv]; omega),
        typeOf_agree (a := a) fun i lt => types i (by simp only [tmFtv]; omega)]
  | typeLam b ih | typeAll b ih =>
      simp only [termOf, ih (past_agree terms) (under_agree (by simp only [tmFtv]; omega) types)]
  | _ => rfl

/-- **A closed term is written the same everywhere.** -/
theorem termOf_closed {t : Tm} (terms : tmFv t = 0) (types : tmFtv t = 0) : termOf s ρ τ t = termOf s ρ' τ' t :=
  termOf_agree (fun i lt => by omega) fun i lt => by omega

end Mettapedia.Languages.Megalodon.AuthoredTerms
