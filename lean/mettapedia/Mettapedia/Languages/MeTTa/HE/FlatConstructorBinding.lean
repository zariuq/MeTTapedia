module

public import Mettapedia.Languages.MeTTa.HE.Matching

/-!
# Flat Linear Constructor Patterns in HE Matching

A flat linear constructor pattern `(c $v₁ ... $vₖ)` with pairwise-distinct
variables `$v₁, ..., $vₖ` disjoint from a value expression `(c a₁ ... aₖ)`
matches in one unitary step without binding any variable occurring inside
`a₁, ..., aₖ` and without equating any two distinct value variables.

This justifies admitting `(let (c $v₁ ... $vₖ) value body)` over open query
values whenever `c` is an inert constructor and every non-empty, non-error
output of `value` has root constructor `(c ...)`.

Positive and negative examples show that every side-condition is necessary:
- matching against a bare variable `$z` mutates `$z` and exposes pattern names;
- a repeated pattern variable `(both $a $a)` binds inside the value;
- a literal subpattern `(both 1 $b)` binds inside the value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.FlatConstructorBinding

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (vars)

/-- A binding set represents a one-way projection from fresh pattern variables
`P` into value terms whose variables lie outside `P`. Every assignment assigns
a variable in `P` to a term over variables outside `P`; every equality links a
distinct unassigned variable in `P` to a variable outside `P`. -/
structure FlatProjectionInv (P : List String) (b : Bindings) : Prop where
  assignKeysIn : ∀ e ∈ b.assignments, e.1 ∈ P
  assignKeysNodup : (b.assignments.map Prod.fst).Nodup
  assignValsDisjoint : ∀ e ∈ b.assignments, ∀ x ∈ vars e.2, x ∉ P
  eqLeftIn : ∀ p ∈ b.equalities, p.1 ∈ P
  eqRightOut : ∀ p ∈ b.equalities, p.2 ∉ P
  eqLeftNodup : (b.equalities.map Prod.fst).Nodup
  assignEqDisjoint : ∀ e ∈ b.assignments, ∀ p ∈ b.equalities, e.1 ≠ p.1

theorem flatProjectionInv_empty (P : List String) : FlatProjectionInv P Bindings.empty where
  assignKeysIn _ h := by cases h
  assignKeysNodup := List.nodup_nil
  assignValsDisjoint _ h := by cases h
  eqLeftIn _ h := by cases h
  eqRightOut _ h := by cases h
  eqLeftNodup := List.nodup_nil
  assignEqDisjoint _ h := by cases h

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) :
    (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i hEq
      have hk : k = hd.1 := beq_iff_eq.mp hEq
      have hv : hd.2 = v := Option.some.inj h
      cases hd
      simp only at hk hv
      subst hk; subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem nodup_fst_eq_snd {α β : Type} {l : List (α × β)}
    (hNodup : (l.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => cases h₁
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNodup
    rcases List.mem_cons.mp h₁ with h1 | h1
    · rcases List.mem_cons.mp h₂ with h2 | h2
      · rw [← h1] at h2; exact (Prod.mk.inj h2).2.symm
      · exfalso; apply hNodup.1; exact ⟨(a, b₂), h2, by rw [← h1]⟩
    · rcases List.mem_cons.mp h₂ with h2 | h2
      · exfalso; apply hNodup.1; exact ⟨(a, b₁), h1, by rw [← h2]⟩
      · exact ih hNodup.2 h1 h2

private theorem mem_eqStep_of_mem {eqs : List (String × String)} {x : String}
    {acc : List String} (hx : x ∈ acc) :
    x ∈ Bindings.eqStep eqs acc := by
  unfold Bindings.eqStep
  induction eqs generalizing acc with
  | nil => exact hx
  | cons p ps ih =>
    apply ih
    dsimp only
    split_ifs <;> simp [hx]

private theorem mem_eqClassAux_of_mem {eqs : List (String × String)} {x : String}
    {n : Nat} {acc : List String} (hx : x ∈ acc) :
    x ∈ Bindings.eqClassAux eqs n acc := by
  induction n generalizing acc with
  | zero => exact hx
  | succ k ih => exact ih (mem_eqStep_of_mem hx)

private theorem mem_eqClass_self (b : Bindings) (v : String) :
    v ∈ b.eqClass v :=
  mem_eqClassAux_of_mem List.mem_cons_self

private theorem mem_eqClass_of_mem_eqClassOrdered {b : Bindings} {v x : String}
    (hx : x ∈ b.eqClassOrdered v) : x ∈ b.eqClass v := by
  unfold Bindings.eqClassOrdered at hx
  cases hFilt : b.eqVarsInOrder.filter (fun w => (b.eqClass v).contains w) with
  | nil =>
    rw [hFilt] at hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ mem_eqClass_self b v
  | cons hd tl =>
    rw [hFilt] at hx
    have hIn : x ∈ b.eqVarsInOrder.filter (fun w => (b.eqClass v).contains w) :=
      hFilt.symm ▸ hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hIn).2

/-- One equality saturation step preserves any subset closed under the
equalities' edges. -/
private theorem eqStep_subset_of_closed {eqs : List (String × String)}
    {S : String → Prop}
    (hClosed : ∀ p ∈ eqs, (S p.1 → S p.2) ∧ (S p.2 → S p.1))
    {acc : List String} (hAcc : ∀ x ∈ acc, S x) :
    ∀ x ∈ Bindings.eqStep eqs acc, S x := by
  unfold Bindings.eqStep
  induction eqs generalizing acc with
  | nil => exact hAcc
  | cons p ps ih =>
    have hp := hClosed p List.mem_cons_self
    have hps : ∀ q ∈ ps, (S q.1 → S q.2) ∧ (S q.2 → S q.1) :=
      fun q hq => hClosed q (List.mem_cons_of_mem _ hq)
    apply ih hps
    intro x hx
    dsimp only at hx
    by_cases h1 : acc.contains p.1 && !acc.contains p.2
    · simp only [h1, ite_true] at hx
      have hSp1 : S p.1 := hAcc p.1 (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp h1).1)
      have hSp2 : S p.2 := hp.1 hSp1
      have hAcc' : ∀ y ∈ acc ++ [p.2], S y := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hAcc y hy
        · simp only [List.mem_singleton] at hy; exact hy ▸ hSp2
      by_cases h2 : (acc ++ [p.2]).contains p.2 && !(acc ++ [p.2]).contains p.1
      · simp only [h2, ite_true] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hAcc' x hx
        · simp only [List.mem_singleton] at hx; exact hx ▸ hSp1
      · simp only [h2, Bool.false_eq_true, ite_false] at hx
        exact hAcc' x hx
    · simp only [h1, Bool.false_eq_true, ite_false] at hx
      by_cases h2 : acc.contains p.2 && !acc.contains p.1
      · simp only [h2, ite_true] at hx
        have hSp2 : S p.2 := hAcc p.2 (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp h2).1)
        have hSp1 : S p.1 := hp.2 hSp2
        rcases List.mem_append.mp hx with hx | hx
        · exact hAcc x hx
        · simp only [List.mem_singleton] at hx; exact hx ▸ hSp1
      · simp only [h2, Bool.false_eq_true, ite_false] at hx
        exact hAcc x hx

private theorem eqClassAux_subset_of_closed {eqs : List (String × String)}
    {S : String → Prop}
    (hClosed : ∀ p ∈ eqs, (S p.1 → S p.2) ∧ (S p.2 → S p.1))
    {n : Nat} {acc : List String} (hAcc : ∀ x ∈ acc, S x) :
    ∀ x ∈ Bindings.eqClassAux eqs n acc, S x := by
  induction n generalizing acc with
  | zero => exact hAcc
  | succ k ih => exact ih (eqStep_subset_of_closed hClosed hAcc)

theorem eqClass_subset_of_closed {b : Bindings} {S : String → Prop}
    (hClosed : ∀ p ∈ b.equalities, (S p.1 → S p.2) ∧ (S p.2 → S p.1))
    {v : String} (hv : S v) :
    ∀ x ∈ b.eqClass v, S x :=
  eqClassAux_subset_of_closed hClosed
    (by intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ hv)

/-- If a variable `v` appears in no equality edge of `b`, its equality class
contains only `v`. -/
theorem eqClass_mem_eq_of_isolated {b : Bindings} {v : String}
    (hIso : ∀ p ∈ b.equalities, p.1 ≠ v ∧ p.2 ≠ v) :
    ∀ x ∈ b.eqClass v, x = v := by
  apply eqClass_subset_of_closed (S := fun x => x = v) _ rfl
  intro p hp
  have ⟨h1, h2⟩ := hIso p hp
  exact ⟨fun heq => absurd heq h1, fun heq => absurd heq h2⟩

/-- In a `FlatProjectionInv`, every assigned variable is isolated from the
equality graph. -/
theorem FlatProjectionInv.assign_eqClass_mem {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {k : String} {v : Atom}
    (hk : (k, v) ∈ b.assignments) :
    ∀ x ∈ b.eqClass k, x = k := by
  apply eqClass_mem_eq_of_isolated
  intro p hp
  refine ⟨(inv.assignEqDisjoint (k, v) hk p hp).symm, ?_⟩
  intro hEq
  exact inv.eqRightOut p hp (hEq ▸ inv.assignKeysIn (k, v) hk)

/-- In a `FlatProjectionInv`, the equality class of any variable `seed` in the
star around an outside variable `w ∉ P` consists solely of `w` and `P`-variables
directly equated to `w`. -/
private theorem FlatProjectionInv.star_eqClass {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w : String} (hw : w ∉ P) {seed : String}
    (hSeed : seed = w ∨ (seed ∈ P ∧ (seed, w) ∈ b.equalities)) :
    ∀ x ∈ b.eqClass seed, x = w ∨ (x ∈ P ∧ (x, w) ∈ b.equalities) := by
  apply eqClass_subset_of_closed
    (S := fun x => x = w ∨ (x ∈ P ∧ (x, w) ∈ b.equalities)) _ hSeed
  intro p hp
  constructor
  · intro hp1
    rcases hp1 with hEq | ⟨_, hp1w⟩
    · exact absurd (inv.eqLeftIn p hp) (hEq ▸ hw)
    · exact Or.inl (nodup_fst_eq_snd inv.eqLeftNodup hp hp1w)
  · intro hp2
    rcases hp2 with hEq | ⟨hInP, _⟩
    · exact Or.inr ⟨inv.eqLeftIn p hp, hEq ▸ hp⟩
    · exact absurd hInP (inv.eqRightOut p hp)

/-- In a `FlatProjectionInv`, every variable outside `P` sits in a star centered
at itself. -/
theorem FlatProjectionInv.outside_eqClass_star {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w : String} (hw : w ∉ P) :
    ∀ x ∈ b.eqClass w, x = w ∨ (x ∈ P ∧ (x, w) ∈ b.equalities) :=
  inv.star_eqClass hw (Or.inl rfl)

/-- No two distinct variables outside `P` are ever equated by a `FlatProjectionInv`. -/
theorem FlatProjectionInv.outside_no_cross_eq {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w₁ w₂ : String}
    (hw₁ : w₁ ∉ P) (hw₂ : w₂ ∉ P) (hMem : w₂ ∈ b.eqClass w₁) :
    w₂ = w₁ := by
  rcases inv.outside_eqClass_star hw₁ w₂ hMem with rfl | ⟨hInP, _⟩
  · rfl
  · exact absurd hInP hw₂

/-- Every member of an outside-centered star has `lookup = none`. -/
private theorem FlatProjectionInv.star_lookup_none {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w : String} (hw : w ∉ P) {seed : String}
    (hSeed : seed = w ∨ (seed ∈ P ∧ (seed, w) ∈ b.equalities))
    {x : String} (hx : x ∈ b.eqClass seed) :
    b.lookup x = none := by
  cases hLook : b.lookup x with
  | none => rfl
  | some val =>
    have hMem : (x, val) ∈ b.assignments := mem_of_lookup_eq_some hLook
    rcases inv.star_eqClass hw hSeed x hx with rfl | ⟨_, hEq⟩
    · exact absurd (inv.assignKeysIn (x, val) hMem) hw
    · exact absurd rfl (inv.assignEqDisjoint (x, val) hMem (x, w) hEq)

/-- Every variable in an outside-centered star has empty `classValues`. -/
private theorem FlatProjectionInv.star_classValues_nil {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w : String} (hw : w ∉ P) {seed : String}
    (hSeed : seed = w ∨ (seed ∈ P ∧ (seed, w) ∈ b.equalities)) :
    b.classValues seed = [] := by
  unfold Bindings.classValues
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  exact inv.star_lookup_none hw hSeed (mem_eqClass_of_mem_eqClassOrdered hx)

/-- Every variable outside `P` has empty `classValues` (it is never bound). -/
theorem FlatProjectionInv.outside_classValues_nil {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w : String} (hw : w ∉ P) :
    b.classValues w = [] :=
  inv.star_classValues_nil hw (Or.inl rfl)

/-- Every variable outside `P` is left completely untouched by `b.lookup`. -/
theorem FlatProjectionInv.outside_lookup_none {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) {w : String} (hw : w ∉ P) :
    b.lookup w = none := by
  cases h : b.lookup w with
  | none => rfl
  | some a => exact absurd (inv.assignKeysIn (w, a) (mem_of_lookup_eq_some h)) hw

/-- `FlatProjectionInv` guarantees zero dependency cycles (`b.hasLoop = false`). -/
theorem FlatProjectionInv.hasLoop_false {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) :
    b.hasLoop = false := by
  rw [← Bool.not_eq_true, Bindings.hasLoop_eq_true_iff_dependency_cycle]
  rintro ⟨name, cycle⟩
  have hNoOut : ∀ s t, t ∈ b.dependencyTargets s → ∀ u, u ∉ b.dependencyTargets t := by
    intro s t ht u hu
    simp only [Bindings.dependencyTargets, List.mem_eraseDups, List.mem_flatMap] at ht hu
    obtain ⟨⟨k₁, v₁⟩, hk₁, ht₁⟩ := ht
    obtain ⟨⟨k₂, v₂⟩, hk₂, hu₂⟩ := hu
    split at ht₁
    · rename_i hsIn
      simp only [List.mem_flatMap] at ht₁
      obtain ⟨d, hdVars, htClass⟩ := ht₁
      split at htClass
      · cases htClass
      · have hdOut : d ∉ P := inv.assignValsDisjoint (k₁, v₁) hk₁ d hdVars
        split at hu₂
        · rename_i htIn
          have htk₂ : t = k₂ := inv.assign_eqClass_mem hk₂ t htIn
          rcases inv.outside_eqClass_star hdOut t htClass with rfl | ⟨_, hEq⟩
          · exact hdOut (htk₂ ▸ inv.assignKeysIn (k₂, v₂) hk₂)
          · exact inv.assignEqDisjoint (k₂, v₂) hk₂ (t, d) hEq htk₂.symm
        · cases hu₂
    · cases ht₁
  cases cycle with
  | single edge =>
    exact hNoOut name name edge.2 name edge.2
  | tail rest edge =>
    cases rest with
    | single e₁ => exact hNoOut name _ e₁.2 name edge.2
    | tail _ e₂ => exact hNoOut _ _ e₂.2 name edge.2

private theorem mem_vars_expression_of_mem {a : Atom} {es : List Atom}
    (ha : a ∈ es) {x : String} (hx : x ∈ vars a) :
    x ∈ vars (.expression es) := by
  change x ∈ vars.varsList es
  induction es with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [vars.varsList, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Or.inl hx
    · exact Or.inr (ih htl)

/-- Applying a `FlatProjectionInv` binding set to any atom whose variables lie
outside `P` leaves that atom completely unchanged. -/
theorem FlatProjectionInv.apply_disjoint {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b) (t : Atom) (fuel : Nat)
    (hDisj : ∀ x ∈ vars t, x ∉ P) :
    b.apply t fuel = t := by
  induction fuel generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | symbol s => rfl
    | grounded g => rfl
    | var v =>
      have hv : v ∉ P := hDisj v (by simp [vars])
      have hNone : b.lookup v = none := inv.outside_lookup_none hv
      simp [Bindings.apply, Bindings.resolve, hNone]
    | expression es =>
      simp only [Bindings.apply, Atom.expression.injEq]
      induction es with
      | nil => rfl
      | cons hd tl ihEs =>
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨ih hd fun x hx => hDisj x (mem_vars_expression_of_mem List.mem_cons_self hx), ?_⟩
        apply ihEs
        intro x hx
        exact hDisj x (by
          change x ∈ vars.varsList (hd :: tl)
          simp only [vars.varsList, List.mem_append]
          exact Or.inr hx)

/-- A fresh pattern variable `v` not yet in `b.assignments` or `b.equalities`
has empty `classValues` in `b`. -/
private theorem fresh_var_classValues_nil {b : Bindings} {v : String}
    (hNoAssign : ∀ e ∈ b.assignments, e.1 ≠ v)
    (hNoEq : ∀ p ∈ b.equalities, p.1 ≠ v ∧ p.2 ≠ v) :
    b.classValues v = [] := by
  unfold Bindings.classValues
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  have hxEq : x = v := eqClass_mem_eq_of_isolated hNoEq x (mem_eqClass_of_mem_eqClassOrdered hx)
  subst hxEq
  cases hLook : b.lookup x with
  | none => rfl
  | some a => exact absurd rfl (hNoAssign (x, a) (mem_of_lookup_eq_some hLook))

/-- One step of matching a fresh pattern variable `.var v` against an arbitrary
argument atom `arg` preserves `FlatProjectionInv`, produces a single binding
set, and records either `(v, arg)` (for non-variable `arg`) or equality `(v, w)`
(for `arg = .var w`). -/
theorem step_fresh_var {P : List String} {b : Bindings}
    (inv : FlatProjectionInv P b)
    {v : String} {arg : Atom} {fuel : Nat}
    (hvIn : v ∈ P)
    (hFreshAssign : ∀ e ∈ b.assignments, e.1 ≠ v)
    (hFreshEq : ∀ p ∈ b.equalities, p.1 ≠ v)
    (hArgDisj : ∀ x ∈ vars arg, x ∉ P) :
    ∃ b',
      (matchAtoms (.var v) arg (fuel + 2)).flatMap (fun m => mergeBindings b m (fuel + 2)) = [b'] ∧
      FlatProjectionInv P b' ∧
      (∀ e ∈ b.assignments, e ∈ b'.assignments) ∧
      (∀ p ∈ b.equalities, p ∈ b'.equalities) ∧
      (∀ e ∈ b'.assignments, e ∈ b.assignments ∨ e.1 = v) ∧
      (∀ p ∈ b'.equalities, p ∈ b.equalities ∨ p.1 = v) := by
  have hIsoV : ∀ p ∈ b.equalities, p.1 ≠ v ∧ p.2 ≠ v := by
    intro p hp
    refine ⟨hFreshEq p hp, ?_⟩
    intro hEq
    exact inv.eqRightOut p hp (hEq ▸ hvIn)
  have hCvNil : b.classValues v = [] := fresh_var_classValues_nil hFreshAssign hIsoV
  have hNotBound : b.isBound v = false := by
    simp only [Bindings.isBound]
    cases h : b.lookup v with
    | none => rfl
    | some a => exact absurd rfl (hFreshAssign (v, a) (mem_of_lookup_eq_some h))
  cases arg with
  | var w =>
    have hwOut : w ∉ P := hArgDisj w (by simp [vars])
    have hInvSingle : FlatProjectionInv P (Bindings.empty.addEquality v w) := {
      assignKeysIn := fun _ h => by cases h
      assignKeysNodup := List.nodup_nil
      assignValsDisjoint := fun _ h => by cases h
      eqLeftIn := fun p hp => by simp [Bindings.empty, Bindings.addEquality] at hp; subst hp; exact hvIn
      eqRightOut := fun p hp => by simp [Bindings.empty, Bindings.addEquality] at hp; subst hp; exact hwOut
      eqLeftNodup := by simp [Bindings.empty, Bindings.addEquality]
      assignEqDisjoint := fun _ h => by cases h
    }
    have hNoLoop : (Bindings.empty.addEquality v w).hasLoop = false := hInvSingle.hasLoop_false
    have hSub : matchAtoms (.var v) (.var w) (fuel + 2) = [Bindings.empty.addEquality v w] := by
      simp [matchAtoms, getMetaType, Atom.variableType, hNoLoop]
    have hInv' : FlatProjectionInv P (b.addEquality v w) := {
      assignKeysIn := inv.assignKeysIn
      assignKeysNodup := inv.assignKeysNodup
      assignValsDisjoint := inv.assignValsDisjoint
      eqLeftIn := fun p hp => by
        simp only [Bindings.addEquality, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact inv.eqLeftIn p hp
        · exact hvIn
      eqRightOut := fun p hp => by
        simp only [Bindings.addEquality, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact inv.eqRightOut p hp
        · exact hwOut
      eqLeftNodup := by
        simp only [Bindings.addEquality, List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨inv.eqLeftNodup, List.nodup_singleton v, ?_⟩
        intro x hx y hy hEq
        simp only [List.mem_singleton] at hy
        subst hy; subst hEq
        simp only [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact hFreshEq p hp rfl
      assignEqDisjoint := fun e he p hp => by
        simp only [Bindings.addEquality, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact inv.assignEqDisjoint e he p hp
        · exact hFreshAssign e he
    }
    have hCvW : (b.addEquality v w).classValues v = [] :=
      hInv'.star_classValues_nil hwOut (Or.inr ⟨hvIn, by simp [Bindings.addEquality]⟩)
    refine ⟨b.addEquality v w, ?_, hInv',
      fun e he => he,
      fun p hp => by simp [Bindings.addEquality, hp],
      fun e he => Or.inl he,
      fun p hp => by
        simp only [Bindings.addEquality, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact Or.inl hp
        · exact Or.inr rfl⟩
    rw [hSub]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      mergeBindings, Bindings.empty, Bindings.addEquality, List.nil_append,
      List.foldl_nil, List.foldl_cons, addVarEquality]
    change (if Bindings.valuesConsistent ((b.addEquality v w).classValues v) then
      [b.addEquality v w] else _) = [b.addEquality v w]
    rw [hCvW]
    rfl
  | symbol s =>
    have hInvSingle : FlatProjectionInv P (Bindings.empty.assign v (.symbol s)) := {
      assignKeysIn := fun e he => by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup] at he; subst he; exact hvIn
      assignKeysNodup := by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup]
      assignValsDisjoint := fun e he x hx => by
        simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup] at he
        subst he; simp [vars] at hx
      eqLeftIn := fun _ h => by cases h
      eqRightOut := fun _ h => by cases h
      eqLeftNodup := List.nodup_nil
      assignEqDisjoint := fun _ _ _ h => by cases h
    }
    have hNoLoop := hInvSingle.hasLoop_false
    have hSub : matchAtoms (.var v) (.symbol s) (fuel + 2) = [Bindings.empty.assign v (.symbol s)] := by
      simp [matchAtoms, getMetaType, Atom.variableType, Atom.symbolType, hNoLoop]
    have hInv' : FlatProjectionInv P (b.assign v (.symbol s)) := {
      assignKeysIn := fun e he => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignKeysIn e he
        · exact hvIn
      assignKeysNodup := by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨inv.assignKeysNodup, List.nodup_singleton v, ?_⟩
        intro x hx y hy hEq
        simp only [List.mem_singleton] at hy; subst hy; subst hEq
        simp only [List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact hFreshAssign e he rfl
      assignValsDisjoint := fun e he x hx => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignValsDisjoint e he x hx
        · simp [vars] at hx
      eqLeftIn := inv.eqLeftIn
      eqRightOut := inv.eqRightOut
      eqLeftNodup := inv.eqLeftNodup
      assignEqDisjoint := fun e he p hp => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignEqDisjoint e he p hp
        · exact (hFreshEq p hp).symm
    }
    refine ⟨b.assign v (.symbol s), ?_, hInv',
      fun e he => by simp [Bindings.assign, hNotBound, he],
      fun p hp => hp,
      fun e he => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Or.inl he
        · exact Or.inr rfl,
      fun p hp => Or.inl hp⟩
    rw [hSub]
    simp [mergeBindings, Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup,
      addVarBinding, hCvNil]
  | grounded g =>
    have hInvSingle : FlatProjectionInv P (Bindings.empty.assign v (.grounded g)) := {
      assignKeysIn := fun e he => by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup] at he; subst he; exact hvIn
      assignKeysNodup := by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup]
      assignValsDisjoint := fun e he x hx => by
        simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup] at he
        subst he; simp [vars] at hx
      eqLeftIn := fun _ h => by cases h
      eqRightOut := fun _ h => by cases h
      eqLeftNodup := List.nodup_nil
      assignEqDisjoint := fun _ _ _ h => by cases h
    }
    have hNoLoop := hInvSingle.hasLoop_false
    have hSub : matchAtoms (.var v) (.grounded g) (fuel + 2) = [Bindings.empty.assign v (.grounded g)] := by
      simp [matchAtoms, getMetaType, Atom.variableType, Atom.groundedType, hNoLoop]
    have hInv' : FlatProjectionInv P (b.assign v (.grounded g)) := {
      assignKeysIn := fun e he => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignKeysIn e he
        · exact hvIn
      assignKeysNodup := by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨inv.assignKeysNodup, List.nodup_singleton v, ?_⟩
        intro x hx y hy hEq
        simp only [List.mem_singleton] at hy; subst hy; subst hEq
        simp only [List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact hFreshAssign e he rfl
      assignValsDisjoint := fun e he x hx => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignValsDisjoint e he x hx
        · simp [vars] at hx
      eqLeftIn := inv.eqLeftIn
      eqRightOut := inv.eqRightOut
      eqLeftNodup := inv.eqLeftNodup
      assignEqDisjoint := fun e he p hp => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignEqDisjoint e he p hp
        · exact (hFreshEq p hp).symm
    }
    refine ⟨b.assign v (.grounded g), ?_, hInv',
      fun e he => by simp [Bindings.assign, hNotBound, he],
      fun p hp => hp,
      fun e he => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Or.inl he
        · exact Or.inr rfl,
      fun p hp => Or.inl hp⟩
    rw [hSub]
    simp [mergeBindings, Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup,
      addVarBinding, hCvNil]
  | expression es =>
    have hInvSingle : FlatProjectionInv P (Bindings.empty.assign v (.expression es)) := {
      assignKeysIn := fun e he => by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup] at he; subst he; exact hvIn
      assignKeysNodup := by simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup]
      assignValsDisjoint := fun e he x hx => by
        simp [Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup] at he
        subst he; exact hArgDisj x hx
      eqLeftIn := fun _ h => by cases h
      eqRightOut := fun _ h => by cases h
      eqLeftNodup := List.nodup_nil
      assignEqDisjoint := fun _ _ _ h => by cases h
    }
    have hNoLoop := hInvSingle.hasLoop_false
    have hSub : matchAtoms (.var v) (.expression es) (fuel + 2) = [Bindings.empty.assign v (.expression es)] := by
      simp [matchAtoms, getMetaType, Atom.variableType, Atom.expressionType, hNoLoop]
    have hInv' : FlatProjectionInv P (b.assign v (.expression es)) := {
      assignKeysIn := fun e he => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignKeysIn e he
        · exact hvIn
      assignKeysNodup := by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨inv.assignKeysNodup, List.nodup_singleton v, ?_⟩
        intro x hx y hy hEq
        simp only [List.mem_singleton] at hy; subst hy; subst hEq
        simp only [List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact hFreshAssign e he rfl
      assignValsDisjoint := fun e he x hx => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignValsDisjoint e he x hx
        · exact hArgDisj x hx
      eqLeftIn := inv.eqLeftIn
      eqRightOut := inv.eqRightOut
      eqLeftNodup := inv.eqLeftNodup
      assignEqDisjoint := fun e he p hp => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact inv.assignEqDisjoint e he p hp
        · exact (hFreshEq p hp).symm
    }
    refine ⟨b.assign v (.expression es), ?_, hInv',
      fun e he => by simp [Bindings.assign, hNotBound, he],
      fun p hp => hp,
      fun e he => by
        simp only [Bindings.assign, hNotBound, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact Or.inl he
        · exact Or.inr rfl,
      fun p hp => Or.inl hp⟩
    rw [hSub]
    simp [mergeBindings, Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup,
      addVarBinding, hCvNil]

/-- Matching a list of pairwise-distinct pattern variables against an equal-length
list of value arguments preserves `FlatProjectionInv` and yields a single binding
set. -/
theorem matchAtomsList_flatVars {P : List String}
    (vs : List String) (args : List Atom) (b : Bindings) (extra : Nat)
    (inv : FlatProjectionInv P b)
    (hSubP : ∀ v ∈ vs, v ∈ P)
    (hNodup : vs.Nodup)
    (hLen : vs.length = args.length)
    (hFreshAssign : ∀ v ∈ vs, ∀ e ∈ b.assignments, e.1 ≠ v)
    (hFreshEq : ∀ v ∈ vs, ∀ p ∈ b.equalities, p.1 ≠ v)
    (hArgsDisj : ∀ a ∈ args, ∀ x ∈ vars a, x ∉ P) :
    ∃ b',
      matchAtomsList (vs.map Atom.var) args [b] (vs.length + extra + 3) = [b'] ∧
      FlatProjectionInv P b' := by
  induction vs generalizing args b with
  | nil =>
    cases args with
    | nil => exact ⟨b, by simp [matchAtomsList], inv⟩
    | cons _ _ => cases hLen
  | cons v vs ih =>
    cases args with
    | nil => cases hLen
    | cons arg rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [List.nodup_cons] at hNodup
      have hStep := step_fresh_var (fuel := vs.length + extra + 1) inv
        (hSubP v List.mem_cons_self)
        (hFreshAssign v List.mem_cons_self)
        (hFreshEq v List.mem_cons_self)
        (hArgsDisj arg List.mem_cons_self)
      obtain ⟨b₁, hMerge, inv₁, _, _, hAssNew, hEqNew⟩ := hStep
      have hFuel : (v :: vs).length + extra + 3 = (vs.length + extra + 3) + 1 := by
        simp only [List.length_cons]; omega
      have hStepFuel : vs.length + extra + 3 = (vs.length + extra + 1) + 2 := by omega
      have hNext : matchAtomsList (Atom.var v :: vs.map Atom.var) (arg :: rest) [b]
            ((v :: vs).length + extra + 3) =
          matchAtomsList (vs.map Atom.var) rest [b₁] (vs.length + extra + 3) := by
        rw [hFuel, matchAtomsList]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hStepFuel, hMerge]
      rw [List.map_cons, hNext]
      apply ih rest b₁ inv₁
        (fun u hu => hSubP u (List.mem_cons_of_mem _ hu))
        hNodup.2 hLen
        (fun u hu e he => by
          rcases hAssNew e he with hOld | hEqV
          · exact hFreshAssign u (List.mem_cons_of_mem _ hu) e hOld
          · rw [hEqV]; intro hUV; exact hNodup.1 (hUV ▸ hu))
        (fun u hu p hp => by
          rcases hEqNew p hp with hOld | hEqV
          · exact hFreshEq u (List.mem_cons_of_mem _ hu) p hOld
          · rw [hEqV]; intro hUV; exact hNodup.1 (hUV ▸ hu))
        (fun a ha => hArgsDisj a (List.mem_cons_of_mem _ ha))

private theorem matchAtoms_expression_step (ls rs : List Atom) (n : Nat) :
    matchAtoms (.expression ls) (.expression rs) (n + 1) =
      (if ls.length == rs.length then
        matchAtomsList ls rs [Bindings.empty] n
      else []).filter fun b => !b.hasLoop := by
  unfold matchAtoms
  have h1 : (getMetaType (.expression ls) == .symbol "Symbol") = false := rfl
  have h2 : (getMetaType (.expression ls) == .symbol "Variable") = false := rfl
  have h3 : (getMetaType (.expression rs) == .symbol "Variable") = false := rfl
  have h4 : (getMetaType (.expression ls) == .symbol "Expression") = true := rfl
  have h5 : (getMetaType (.expression rs) == .symbol "Expression") = true := rfl
  simp only [h1, h2, h3, h4, h5, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ite_false, ite_true]

private theorem matchAtoms_symbol_ne (a b : String) (n : Nat) (hne : a ≠ b) :
    matchAtoms (.symbol a) (.symbol b) (n + 1) = [] := by
  unfold matchAtoms
  have h1 : (getMetaType (.symbol a) == .symbol "Symbol") = true := rfl
  have h2 : (getMetaType (.symbol b) == .symbol "Symbol") = true := rfl
  have h3 : (getMetaType (.symbol a) == .symbol "Variable") = false := rfl
  have h4 : (getMetaType (.symbol b) == .symbol "Variable") = false := rfl
  have h5 : (getMetaType (.symbol a) == .symbol "Expression") = false := rfl
  have h6 : (getMetaType (.symbol a) == .symbol "Grounded") = false := rfl
  have hEq : (Atom.symbol a == Atom.symbol b) = false := by
    change decide (a = b) = false
    exact decide_eq_false hne
  simp only [h1, h2, h3, h4, h5, h6, hEq, Bool.true_and, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ite_false, List.filter_nil]

private theorem matchAtomsList_nil_acc (l r : List Atom) (n : Nat) :
    matchAtomsList l r [] n = [] := by
  induction n generalizing l r with
  | zero => rfl
  | succ k ih =>
    cases l <;> cases r <;> simp [matchAtomsList, ih]

/-! ## Main Theorem: Flat Linear Constructor Matching Never Binds Value Variables -/

/-- Main soundness theorem: unifying a flat linear constructor pattern
`(c $v₁ ... $vₖ)` (`vs.Nodup`) against a matching constructor value
`(c a₁ ... aₖ)` whose variables are disjoint from `vs` yields a single
binding set `b` that:
1. carries zero dependency loops (`b.hasLoop = false`),
2. binds NO variable outside `vs` (`b.classValues w = []` and `b.lookup w = none`),
3. equates NO two distinct variables outside `vs`, and
4. leaves every atom over value variables unchanged (`b.apply t fuel = t`). -/
theorem matchAtoms_flatLinearCtor_exact
    (head : String) (vs : List String) (args : List Atom) (extra : Nat)
    (hNodup : vs.Nodup)
    (hLen : vs.length = args.length)
    (hArgsDisj : ∀ a ∈ args, ∀ x ∈ vars a, x ∉ vs) :
    ∃ b,
      matchAtoms (.expression (.symbol head :: vs.map Atom.var))
                 (.expression (.symbol head :: args))
                 (vs.length + extra + 5) = [b] ∧
      FlatProjectionInv vs b ∧
      b.hasLoop = false ∧
      (∀ w, w ∉ vs → b.classValues w = [] ∧ b.lookup w = none) ∧
      (∀ w₁ w₂, w₁ ∉ vs → w₂ ∉ vs → w₂ ∈ b.eqClass w₁ → w₂ = w₁) ∧
      (∀ t fuel', (∀ x ∈ vars t, x ∉ vs) → b.apply t fuel' = t) := by
  obtain ⟨b, hList, hInv⟩ := matchAtomsList_flatVars vs args Bindings.empty extra
    (flatProjectionInv_empty vs) (fun _ h => h) hNodup hLen
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hArgsDisj
  have hEmptyNoLoop : Bindings.empty.hasLoop = false := (flatProjectionInv_empty vs).hasLoop_false
  have hSymMatch : matchAtoms (.symbol head) (.symbol head) (vs.length + extra + 3) = [Bindings.empty] := by
    have hF : vs.length + extra + 3 = (vs.length + extra + 2) + 1 := by omega
    rw [hF]
    simp [matchAtoms, getMetaType, Atom.symbolType, hEmptyNoLoop]
  have hMergeEmpty : mergeBindings Bindings.empty Bindings.empty (vs.length + extra + 3) = [Bindings.empty] := by
    have hF : vs.length + extra + 3 = (vs.length + extra + 2) + 1 := by omega
    rw [hF]
    simp [mergeBindings, Bindings.empty]
  have hNoLoop : b.hasLoop = false := hInv.hasLoop_false
  refine ⟨b, ?_, hInv, hNoLoop,
    fun w hw => ⟨hInv.outside_classValues_nil hw, hInv.outside_lookup_none hw⟩,
    fun w₁ w₂ hw₁ hw₂ hMem => hInv.outside_no_cross_eq hw₁ hw₂ hMem,
    fun t fuel' hDisj => hInv.apply_disjoint t fuel' hDisj⟩
  have hF1 : vs.length + extra + 5 = (vs.length + extra + 4) + 1 := by omega
  have hF2 : vs.length + extra + 4 = (vs.length + extra + 3) + 1 := by omega
  rw [hF1, matchAtoms_expression_step]
  have hLenEq : ((Atom.symbol head :: vs.map Atom.var).length ==
      (Atom.symbol head :: args).length) = true := by
    simp [hLen]
  rw [hLenEq]
  simp only [ite_true]
  rw [hF2, matchAtomsList, hSymMatch]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hMergeEmpty]
  rw [hList]
  simp [hNoLoop]

/-- An error expression `(Error ...)` never matches a flat constructor pattern
whose head is not `"Error"`. -/
theorem matchAtoms_flatLinearCtor_error_disjoint
    (head : String) (vs : List String) (errArgs : List Atom) (fuel : Nat)
    (hNotErr : head ≠ "Error") :
    matchAtoms (.expression (.symbol head :: vs.map Atom.var))
               (.expression (.symbol "Error" :: errArgs))
               (fuel + 3) = [] := by
  rw [matchAtoms_expression_step]
  split_ifs
  · rw [matchAtomsList, matchAtoms_symbol_ne head "Error" fuel hNotErr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      matchAtomsList_nil_acc, List.filter_nil]
  · rfl

/-! ## Positive and Negative Examples -/

section Examples

/-- POSITIVE: flat linear pattern `(both $a $b)` against `(both (+ $z 1) $z)`
leaves `$z` completely unbound (`classValues "z" = []`, `lookup "z" = none`)
and preserves the stuck subcall `(+ $z 1)` untouched. -/
example :
    ∃ b ∈ matchAtoms
      (.expression [.symbol "both", .var "a", .var "b"])
      (.expression [.symbol "both", .expression [.symbol "+", .var "z", .grounded (.int 1)], .var "z"])
      10,
      b.classValues "z" = [] ∧
      b.apply (.expression [.symbol "+", .var "z", .grounded (.int 1)]) 10 =
        .expression [.symbol "+", .var "z", .grounded (.int 1)] := by
  decide

/-- NEGATIVE 1 (Bare variable value): matching `(both $a $b)` against a bare
variable `$z` binds `$z` to `(both $a $b)`, mutating the value variable and
exposing the pattern's authored names `$a`, `$b`. -/
example :
    matchAtoms
      (.expression [.symbol "both", .var "a", .var "b"])
      (.var "z")
      10 =
      [Bindings.empty.assign "z" (.expression [.symbol "both", .var "a", .var "b"])] := by
  decide

/-- NEGATIVE 2 (Non-linear pattern): repeating `$a` in `(both $a $a)` matched
against `(both $z 1)` binds the value variable `$z` (`classValues "z" = [1]`). -/
example :
    ∃ b ∈ matchAtoms
      (.expression [.symbol "both", .var "a", .var "a"])
      (.expression [.symbol "both", .var "z", .grounded (.int 1)])
      10,
      b.classValues "z" = [.grounded (.int 1)] := by
  decide

/-- NEGATIVE 3 (Literal child): a non-variable child `1` in `(both 1 $b)`
matched against `(both $z 2)` binds the value variable `$z` to `1`. -/
example :
    ∃ b ∈ matchAtoms
      (.expression [.symbol "both", .grounded (.int 1), .var "b"])
      (.expression [.symbol "both", .var "z", .grounded (.int 2)])
      10,
      b.lookup "z" = some (.grounded (.int 1)) := by
  decide

end Examples

end Mettapedia.Languages.MeTTa.HE.FlatConstructorBinding
