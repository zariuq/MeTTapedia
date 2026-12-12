module

public import Mettapedia.GSLT.Amplitude.TransferOperator

@[expose] public section

/-!
# Absorption, and halt tagging

Meredith, *Finding Mind*, Definition 14.14 makes normal forms absorbing: at a normal form the
one-step operator is the identity. Proposition 39.3: if another configuration in the same
superposition reduces to a normal form, the two columns are nested and no choice of weights
makes them orthogonal; termination is not a unitary phenomenon. The repair is halt tagging: a
configuration with no enabled component is tagged with the step at which it halted and
thereafter frozen.

Let `S` be the step of the running configurations and `nf` the normal forms.

## Absorption

* `absorbing S nf` is the operator under the absorbing convention.
* **Proposition 39.3** (`absorption`): a running configuration that reaches a normal form with
  non-zero amplitude is not orthogonal to it, whatever the weights. So the absorbing operator is
  never an isometry on the two (`absorption_not_isometry`), and it is never unitary
  (`termination_not_unitary`).

## Halt tagging

* A tagged configuration is a running one, `(c, none)`, or a halted one with its tag,
  `(c, some j)`. At step `k` (`haltTagged S nf k`): a running configuration that is not a normal
  form moves to its successors, still running; one that is a normal form halts with tag `k`; a
  halted one is frozen. The layer at step `k` holds the running configurations and those halted
  before `k` (`layer`).
* **The overlaps on a layer** (`overlap_haltTagged`): two running configurations that are not
  normal forms overlap exactly as under `S`, so the tag writes no which-path record and leaves
  interference untouched; every other pair of the layer is orthonormal.
* **Halt tagging removes absorption** (`isometryOn_haltTagged_iff`): the tagged step is an
  isometry on its layer exactly when `S` is an isometry on the running configurations.
* Control (`absorption_repaired`): a configuration that terminates deterministically collides
  with its normal form under the absorbing convention and is orthonormal to it under tagging.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Amplitude

open Mettapedia.GSLT.Weighting (sqNorm)
open scoped ComplexConjugate

variable {Cfg : Type*} [Fintype Cfg] [DecidableEq Cfg]

/-! ## Overlaps with a basis column -/

section Single

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

theorem overlap_of_col_eq_single_left {T : Matrix κ ι ℂ} {x : ι} {b : κ}
    (h : T.col x = Pi.single b 1) (y : ι) : overlap T x y = T b y := by
  rw [overlap, Finset.sum_eq_single b]
  · have : T b x = 1 := by simpa using congrFun h b
    rw [this, map_one, one_mul]
  · intro o _ hob
    have : T o x = 0 := by simpa [hob] using congrFun h o
    rw [this, map_zero, zero_mul]
  · intro absent
    exact absurd (Finset.mem_univ b) absent

theorem overlap_of_col_eq_single_right {T : Matrix κ ι ℂ} {y : ι} {b : κ}
    (h : T.col y = Pi.single b 1) (x : ι) : overlap T x y = conj (T b x) := by
  rw [overlap_swap, overlap_of_col_eq_single_left h]

end Single

/-! ## The absorbing convention -/

section Absorbing

variable (S : Matrix Cfg Cfg ℂ) (nf : Cfg → Prop) [DecidablePred nf]

/-- **The absorbing convention**: a normal form maps to itself, any other configuration to its
successors. -/
def absorbing : Matrix Cfg Cfg ℂ := fun o c => if nf c then (if o = c then 1 else 0) else S o c

variable {S nf}

omit [Fintype Cfg] in
theorem col_absorbing_of_nf {h : Cfg} (hh : nf h) : (absorbing S nf).col h = Pi.single h 1 := by
  funext o
  show absorbing S nf o h = _
  by_cases ho : o = h
  · subst ho
    simp [absorbing, hh]
  · simp [absorbing, hh, ho]

/-- **Proposition 39.3 (absorption).** Under the absorbing convention a running configuration
that reaches a normal form with non-zero amplitude is not orthogonal to it. -/
theorem absorption {h c : Cfg} (hh : nf h) (hc : ¬ nf c) (reach : S h c ≠ 0) :
    overlap (absorbing S nf) h c ≠ 0 := by
  rw [overlap_of_col_eq_single_left (col_absorbing_of_nf hh)]
  simpa [absorbing, hc] using reach

/-- No choice of weights makes the absorbing operator an isometry on a configuration and the
normal form it reaches. -/
theorem absorption_not_isometry {h c : Cfg} (hh : nf h) (hc : ¬ nf c) (reach : S h c ≠ 0) :
    ¬ IsometryOn (absorbing S nf) {h, c} := by
  intro iso
  have hne : h ≠ c := fun e => hc (e ▸ hh)
  have := iso h (by simp) c (by simp)
  rw [ite_eq_right hne] at this
  exact absorption hh hc reach this

/-- **Termination is not unitary**: if a running configuration reaches a normal form, the
absorbing operator is not unitary. -/
theorem termination_not_unitary {h c : Cfg} (hh : nf h) (hc : ¬ nf c) (reach : S h c ≠ 0) :
    absorbing S nf ∉ Matrix.unitaryGroup Cfg ℂ := by
  intro unitary
  have iso : IsometryOn (absorbing S nf) Finset.univ :=
    (isometryOn_univ_iff _).mpr (Matrix.mem_unitaryGroup_iff'.mp unitary)
  exact absorption_not_isometry hh hc reach (iso.mono (Finset.subset_univ _))

end Absorbing

/-! ## Halt tagging -/

section Tagging

variable {β : ℕ}

/-- **A tagged configuration**: running (`none`), or halted with the step at which it halted. -/
abbrev Tagged (Cfg : Type*) (β : ℕ) := Cfg × Option (Fin (β + 1))

variable (S : Matrix Cfg Cfg ℂ) (nf : Cfg → Prop) [DecidablePred nf]

/-- **The halt-tagged step** at step `k`: a running configuration that is not a normal form moves
to its successors; one that is a normal form halts with tag `k`; a halted one is frozen. -/
def haltTagged (k : Fin (β + 1)) : Matrix (Tagged Cfg β) (Tagged Cfg β) ℂ
  | o, (c, none) =>
      if nf c then (if o = (c, some k) then 1 else 0) else if o.2 = none then S o.1 c else 0
  | o, (c, some j) => if o = (c, some j) then 1 else 0

/-- **The layer at step `k`**: the running configurations and those halted before `k`. -/
def layer (k : Fin (β + 1)) : Finset (Tagged Cfg β) :=
  Finset.univ.filter fun x => ∀ j, x.2 = some j → j < k

variable {S nf}

omit [Fintype Cfg] in
theorem col_haltTagged_halting (k : Fin (β + 1)) {c : Cfg} (hc : nf c) :
    (haltTagged S nf k).col (c, none) = Pi.single (c, some k) 1 := by
  funext o
  show haltTagged S nf k o (c, none) = _
  by_cases ho : o = (c, some k)
  · subst ho
    simp [haltTagged, hc]
  · simp [haltTagged, hc, ho]

omit [Fintype Cfg] in
theorem col_haltTagged_frozen (k : Fin (β + 1)) (c : Cfg) (j : Fin (β + 1)) :
    (haltTagged S nf k).col (c, some j) = Pi.single (c, some j) 1 := by
  funext o
  show haltTagged S nf k o (c, some j) = _
  by_cases ho : o = (c, some j)
  · subst ho
    simp [haltTagged]
  · simp [haltTagged, ho]

omit [Fintype Cfg] in
theorem haltTagged_running (k : Fin (β + 1)) {c : Cfg} (hc : ¬ nf c) (o : Tagged Cfg β) :
    haltTagged S nf k o (c, none) = if o.2 = none then S o.1 c else 0 := by
  simp [haltTagged, hc]

/-- Running configurations that are not normal forms overlap as under `S`. -/
theorem overlap_haltTagged_running (k : Fin (β + 1)) {c d : Cfg} (hc : ¬ nf c) (hd : ¬ nf d) :
    overlap (haltTagged S nf k) (c, none) (d, none) = overlap S c d := by
  simp only [overlap, haltTagged_running k hc, haltTagged_running k hd, Fintype.sum_prod_type,
    Fintype.sum_option]
  simp

omit [Fintype Cfg] in
/-- A tagged configuration of the layer whose column is a single basis vector. -/
theorem col_haltTagged_single (k : Fin (β + 1)) {x : Tagged Cfg β}
    (hx : x.2 ≠ none ∨ nf x.1) :
    (haltTagged S nf k).col x = Pi.single (x.1, some (x.2.getD k)) 1 := by
  obtain ⟨c, t⟩ := x
  cases t with
  | none =>
      have hc : nf c := by simpa using hx
      simpa using col_haltTagged_halting k hc
  | some j => simpa using col_haltTagged_frozen k c j

/-- **The overlaps on a layer.** Two running configurations that are not normal forms overlap as
under `S`; every other pair of the layer is orthonormal. -/
theorem overlap_haltTagged (k : Fin (β + 1)) {x y : Tagged Cfg β} (hx : x ∈ layer k)
    (hy : y ∈ layer k) :
    overlap (haltTagged S nf k) x y =
      if x.2 = none ∧ ¬ nf x.1 ∧ y.2 = none ∧ ¬ nf y.1 then overlap S x.1 y.1
      else if x = y then 1 else 0 := by
  obtain ⟨c, s⟩ := x
  obtain ⟨d, t⟩ := y
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_cases run : s = none ∧ ¬ nf c ∧ t = none ∧ ¬ nf d
  · obtain ⟨rfl, hc, rfl, hd⟩ := run
    rw [ite_eq_left ⟨rfl, hc, rfl, hd⟩]
    exact overlap_haltTagged_running k hc hd
  · rw [ite_eq_right run]
    by_cases singleX : s ≠ none ∨ nf c
    · rw [overlap_of_col_eq_single_left (col_haltTagged_single k singleX)]
      cases t with
      | none =>
          by_cases hd : nf d
          · rw [show haltTagged S nf k (c, some (s.getD k)) (d, none) =
              if (c, some (s.getD k)) = (d, some k) then 1 else 0 by simp [haltTagged, hd]]
            cases s with
            | none =>
                simp
            | some j =>
                have hj := hx j rfl
                have hne : j ≠ k := ne_of_lt hj
                simp [hne]
          · rw [haltTagged_running k hd]
            cases s with
            | none =>
                have hc : nf c := by simpa using singleX
                have hcd : c ≠ d := fun e => hd (e ▸ hc)
                simp [hcd]
            | some j => simp
      | some j' =>
          rw [show haltTagged S nf k (c, some (s.getD k)) (d, some j') =
            if (c, some (s.getD k)) = (d, some j') then 1 else 0 by simp [haltTagged]]
          cases s with
          | none =>
              have hj := hy j' rfl
              have hne : k ≠ j' := (ne_of_lt hj).symm
              simp [hne]
          | some j =>
              simp
    · have hs : s = none := by
        by_contra hs
        exact singleX (Or.inl hs)
      have hc : ¬ nf c := fun h => singleX (Or.inr h)
      have singleY : t ≠ none ∨ nf d := by
        by_contra none_
        simp only [ne_eq, not_or, not_not] at none_
        exact run ⟨hs, hc, none_.1, none_.2⟩
      rw [overlap_of_col_eq_single_right (col_haltTagged_single k singleY), hs,
        haltTagged_running k hc]
      cases t with
      | none =>
          have hd : nf d := by simpa using singleY
          have hcd : c ≠ d := fun e => hc (e ▸ hd)
          simp [hcd]
      | some j => simp

/-- **Halt tagging removes absorption.** The tagged step is an isometry on its layer exactly when
`S` is an isometry on the running configurations. -/
theorem isometryOn_haltTagged_iff (k : Fin (β + 1)) :
    IsometryOn (haltTagged S nf k) (layer k) ↔
      IsometryOn S (Finset.univ.filter fun c => ¬ nf c) := by
  constructor
  · intro iso c hc d hd
    have hc' : ¬ nf c := (Finset.mem_filter.mp hc).2
    have hd' : ¬ nf d := (Finset.mem_filter.mp hd).2
    have mem : ∀ e : Cfg, ((e, none) : Tagged Cfg β) ∈ layer k := fun e => by
      simp [layer]
    have := iso (c, none) (mem c) (d, none) (mem d)
    rw [overlap_haltTagged_running k hc' hd'] at this
    rw [this]
    simp
  · intro iso x hx y hy
    rw [overlap_haltTagged k hx hy]
    split_ifs with run hxy hxy
    · rw [iso x.1 (by simpa using run.2.1) y.1 (by simpa using run.2.2.2), ite_eq_left (by
        obtain ⟨c, s⟩ := x
        obtain ⟨d, t⟩ := y
        simp only [Prod.mk.injEq] at hxy
        exact hxy.1)]
    · rw [iso x.1 (by simpa using run.2.1) y.1 (by simpa using run.2.2.2), ite_eq_right (by
        obtain ⟨c, s⟩ := x
        obtain ⟨d, t⟩ := y
        intro hcd
        simp only at hcd run
        exact hxy (by rw [hcd, run.1, run.2.2.1]))]
    · rfl
    · rfl

end Tagging

/-! ## Control: one configuration that terminates -/

section Control

/-- Configuration `0` moves to the normal form `1`. -/
def terminates : Matrix (Fin 2) (Fin 2) ℂ := fun o c => if c = 0 ∧ o = 1 then 1 else 0

/-- **Absorption, repaired.** Under the absorbing convention the two columns collide; under halt
tagging the layer is orthonormal. -/
theorem absorption_repaired :
    overlap (absorbing terminates (· = 1)) 1 0 ≠ 0 ∧
      IsometryOn (haltTagged (β := 1) terminates (· = 1) 1) (layer 1) := by
  refine ⟨absorption rfl (by decide) (by simp [terminates]), ?_⟩
  rw [isometryOn_haltTagged_iff]
  intro c hc d hd
  have hc' : c = 0 := by
    have := (Finset.mem_filter.mp hc).2
    omega
  have hd' : d = 0 := by
    have := (Finset.mem_filter.mp hd).2
    omega
  subst hc' hd'
  rw [ite_eq_left rfl, overlap, Fin.sum_univ_two]
  simp [terminates]

end Control

end Mettapedia.GSLT.Amplitude

end
