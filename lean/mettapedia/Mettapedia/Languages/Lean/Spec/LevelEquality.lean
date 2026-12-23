module

public import Lean4Lean.Theory.LevelDecide
public import Lean4Lean.Theory.Telescope
import all Lean.Level

/-!
# Equality of universe levels

`imax u v` is zero if `v` is zero, and `max u v` otherwise. So two levels are compared by cases:
some parameters are taken to be zero, others to be positive, and then every level is a maximum of
atoms `i + k` and `k`. lean4lean's procedure (`VLevel.leB`) makes all `2 ^ n` cases for `n`
parameters. Here a parameter makes two cases only if the side of an `imax` depends on it (`same`),
so levels without `imax` need no case at all. The number of cases is still exponential in the worst
case, and the problem is coNP-hard (`Lean4Lean/Theory/LevelSat.lean`).

`same_iff`: the procedure decides equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelEquality

open Lean4Lean VLevel

/-- A case: the parameters taken to be positive (`true`) and those taken to be zero. -/
abbrev Signs := List (Nat × Bool)

/-- The values of the parameters that belong to the case. -/
def Agrees (σ : Signs) (ls : List Nat) : Prop :=
  ∀ i b, σ.lookup i = some b → (ls.getD i 0 ≠ 0 ↔ b = true)

/-- Is the level positive? The error is a parameter on which the answer depends. -/
def positive (σ : Signs) : VLevel → Except Nat Bool
  | .zero => .ok false
  | .succ _ => .ok true
  | .param i => match σ.lookup i with
    | some b => .ok b
    | none => .error i
  | .imax _ b => positive σ b
  | .max a b => match positive σ a, positive σ b with
    | .ok true, _ | _, .ok true => .ok true
    | .ok false, r => r
    | .error i, _ => .error i

/-- The atoms whose maximum is the level. The error is a parameter on which they depend. -/
def atoms (σ : Signs) : VLevel → Except Nat (List Atom)
  | .zero => .ok []
  | .succ l => match atoms σ l with
    | .ok s => .ok ((none, 1) :: s.map Atom.succ)
    | .error i => .error i
  | .max a b => match atoms σ a, atoms σ b with
    | .ok s, .ok t => .ok (s ++ t)
    | .error i, _ | .ok _, .error i => .error i
  | .imax a b => match positive σ b, atoms σ a, atoms σ b with
    | .ok false, _, _ => .ok []
    | .ok true, .ok s, .ok t => .ok (s ++ t)
    | .ok true, .error i, _ | .ok true, .ok _, .error i | .error i, _, _ => .error i
  | .param i => if σ.lookup i = some false then .ok [] else .ok [(some i, 0)]

/-- Is the atom at most the other one, whatever the values of the parameters? -/
def atMost (σ : Signs) : Atom → Atom → Bool
  | (none, k), (none, k') => k ≤ k'
  | (none, k), (some j, k') => k ≤ k' || (σ.lookup j = some true && k ≤ k' + 1)
  | (some i, k), (some j, k') => i = j && k ≤ k'
  | (some _, _), (none, _) => false

/-- Are the levels equal in the case `σ`? Fewer than `n` parameters can still be split. -/
def same : Nat → Signs → VLevel → VLevel → Bool
  | 0, _, _, _ => false
  | n + 1, σ, a, b =>
    match atoms σ a, atoms σ b with
    | .ok s, .ok t => s.all (fun x => t.any (atMost σ x)) && t.all (fun x => s.any (atMost σ x))
    | .error i, _ | .ok _, .error i =>
      same n ((i, false) :: σ) a b && same n ((i, true) :: σ) a b

/-! ## Soundness -/

section Sound

variable {σ : Signs} {ls : List Nat}

theorem positive_sound (h : Agrees σ ls) {l : VLevel} {b : Bool} (hl : positive σ l = .ok b) :
    l.eval ls ≠ 0 ↔ b = true := by
  induction l generalizing b with
  | zero => cases hl; simp [eval]
  | succ _ _ => cases hl; simp [eval]
  | param i =>
    simp only [positive] at hl
    split at hl <;> cases hl
    exact h _ _ ‹_›
  | imax a c _ ihc =>
    have := ihc hl
    simp only [eval, Lean.Nat.imax]
    split <;> simp_all
  | max a c iha ihc =>
    simp only [positive] at hl
    simp only [eval]
    cases ha : positive σ a with
    | ok x =>
      have := iha ha
      cases hc : positive σ c with
      | ok y =>
        have := ihc hc
        cases x <;> cases y <;> simp_all
      | error j => cases x <;> simp_all
    | error i =>
      cases hc : positive σ c with
      | ok y =>
        have := ihc hc
        cases y <;> simp_all
      | error j => simp_all

theorem atoms_sound (h : Agrees σ ls) {l : VLevel} {s : List Atom} (hl : atoms σ l = .ok s) :
    l.eval ls = evalStack ls s := by
  induction l generalizing s with
  | zero => cases hl; rfl
  | succ l ih =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    rw [eval, ih ‹_›, ← evalStack_succ]
    rfl
  | max a b iha ihb =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    rw [eval, evalStack_append, iha ‹_›, ihb ‹_›]
  | imax a b iha ihb =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    · have := positive_sound h ‹_›
      simp_all [eval, Lean.Nat.imax, evalStack]
    · have := positive_sound h ‹_›
      rw [evalStack_append, ← iha ‹_›, ← ihb ‹_›]
      simp_all [eval, Lean.Nat.imax]
  | param i =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    · have := h i false ‹_›
      simp_all [eval, evalStack]
    · simp [eval, evalStack, Atom.eval]

theorem atMost_sound (h : Agrees σ ls) {a b : Atom} (hab : atMost σ a b = true) :
    a.eval ls ≤ b.eval ls := by
  match a, b, hab with
  | (none, _), (none, _), hab | (some _, _), (some _, _), hab => simp_all [atMost, Atom.eval]
  | (none, _), (some j, _), hab =>
    simp only [atMost, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    simp only [Atom.eval]
    rcases hab with hab | ⟨hj, hab⟩
    · omega
    · have := (h j true hj).mpr rfl
      omega

theorem below_sound (h : Agrees σ ls) {s t : List Atom}
    (hst : s.all (fun x => t.any (atMost σ x)) = true) : evalStack ls s ≤ evalStack ls t := by
  refine evalStack_le.mpr fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp hst x hx)
  exact Nat.le_trans (atMost_sound h hxy) (le_evalStack hy)

theorem Agrees.cons (h : Agrees σ ls) (i : Nat) :
    Agrees ((i, decide (ls.getD i 0 ≠ 0)) :: σ) ls := by
  intro j b hj
  rw [List.lookup_cons] at hj
  split at hj
  · have : j = i := by simpa using ‹(j == i) = true›
    cases hj; subst this; simp
  · exact h j b hj

theorem same_sound {a b : VLevel} {n : Nat} (h : Agrees σ ls) (hab : same n σ a b = true) :
    a.eval ls = b.eval ls := by
  induction n generalizing σ with
  | zero => cases hab
  | succ n ih =>
    have split (i : Nat)
        (hab : (same n ((i, false) :: σ) a b && same n ((i, true) :: σ) a b) = true) :
        a.eval ls = b.eval ls := by
      rw [Bool.and_eq_true] at hab
      have step := h.cons i
      cases hd : decide (ls.getD i 0 ≠ 0) <;> rw [hd] at step
      · exact ih step hab.1
      · exact ih step hab.2
    cases ha : atoms σ a <;> cases hb : atoms σ b <;> simp only [same, ha, hb] at hab
    case ok.ok =>
      rw [Bool.and_eq_true] at hab
      rw [atoms_sound h ha, atoms_sound h hb]
      exact Nat.le_antisymm (below_sound h hab.1) (below_sound h hab.2)
    all_goals exact split _ hab

end Sound

/-! ## Completeness -/

section Complete

variable {σ : Signs}

/-- The parameters of the atoms are not taken to be zero, and the constants are positive. -/
theorem atoms_valid {l : VLevel} {s : List Atom} (hl : atoms σ l = .ok s) :
    ∀ x ∈ s, (∀ i, x.1 = some i → σ.lookup i ≠ some false) ∧ (x.1 = none → 0 < x.2) := by
  induction l generalizing s with
  | zero => cases hl; simp
  | succ l ih =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨(ih ‹_› y hy).1, fun _ => Nat.succ_pos _⟩
  | max a b iha ihb =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact iha ‹_› x hx
    · exact ihb ‹_› x hx
  | imax a b iha ihb =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    · simp
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact iha ‹_› x hx
      · exact ihb ‹_› x hx
  | param i =>
    simp only [atoms] at hl
    split at hl <;> cases hl <;> simp_all

theorem positive_error {l : VLevel} {i : Nat} (hl : positive σ l = .error i) :
    σ.lookup i = none ∧ i < l.bound := by
  induction l with
  | zero | succ _ _ => cases hl
  | param j =>
    simp only [positive] at hl
    split at hl <;> cases hl
    exact ⟨‹_›, Nat.lt_succ_self _⟩
  | imax a b _ ihb => exact ⟨(ihb hl).1, Nat.lt_of_lt_of_le (ihb hl).2 (Nat.le_max_right _ _)⟩
  | max a b iha ihb =>
    have left (h : positive σ a = .error i) : σ.lookup i = none ∧ i < (VLevel.max a b).bound :=
      ⟨(iha h).1, Nat.lt_of_lt_of_le (iha h).2 (Nat.le_max_left _ _)⟩
    have right (h : positive σ b = .error i) : σ.lookup i = none ∧ i < (VLevel.max a b).bound :=
      ⟨(ihb h).1, Nat.lt_of_lt_of_le (ihb h).2 (Nat.le_max_right _ _)⟩
    simp only [positive] at hl
    split at hl
    · cases hl
    · cases hl
    · exact right hl
    · cases hl; exact left ‹_›

theorem atoms_error {l : VLevel} {i : Nat} (hl : atoms σ l = .error i) :
    σ.lookup i = none ∧ i < l.bound := by
  induction l with
  | zero => cases hl
  | succ l ih =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    exact ih ‹_›
  | max a b iha ihb =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    · exact ⟨(iha ‹_›).1, Nat.lt_of_lt_of_le (iha ‹_›).2 (Nat.le_max_left _ _)⟩
    · exact ⟨(ihb ‹_›).1, Nat.lt_of_lt_of_le (ihb ‹_›).2 (Nat.le_max_right _ _)⟩
  | imax a b iha ihb =>
    simp only [atoms] at hl
    split at hl <;> cases hl
    · exact ⟨(iha ‹_›).1, Nat.lt_of_lt_of_le (iha ‹_›).2 (Nat.le_max_left _ _)⟩
    · exact ⟨(ihb ‹_›).1, Nat.lt_of_lt_of_le (ihb ‹_›).2 (Nat.le_max_right _ _)⟩
    · exact ⟨(positive_error ‹_›).1,
        Nat.lt_of_lt_of_le (positive_error ‹_›).2 (Nat.le_max_right _ _)⟩
  | param j =>
    simp only [atoms] at hl
    split at hl <;> cases hl

/-- A case contains assignments: one for every choice of the positive parameters. -/
theorem exists_assignment (f : Nat → Nat) (n : Nat) (hf : ∀ i, n ≤ i → f i = 0) :
    ∃ ls : List Nat, ∀ i, ls.getD i 0 = f i := by
  refine ⟨(List.range n).map f, fun i => ?_⟩
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h, hf i (by omega)]

theorem lookup_bound (σ : Signs) : ∃ n, ∀ i, n ≤ i → σ.lookup i = none := by
  induction σ with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons p σ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (p.1 + 1), fun i hi => ?_⟩
    rw [List.lookup_cons, hn i (by omega)]
    have : (i == p.1) = false := by simp; omega
    simp [this]

theorem below_complete {s t : List Atom}
    (hs : ∀ x ∈ s, (∀ i, x.1 = some i → σ.lookup i ≠ some false) ∧ (x.1 = none → 0 < x.2))
    (hle : ∀ ls, Agrees σ ls → evalStack ls s ≤ evalStack ls t) :
    s.all (fun x => t.any (atMost σ x)) = true := by
  refine List.all_eq_true.mpr fun x hx => Bool.of_not_eq_false fun hn => ?_
  have hxy := List.any_eq_false.mp hn
  obtain ⟨n, hσ⟩ := lookup_bound σ
  let large := evalStack [] t + 2
  -- one for the positive parameters, zero for the others, but a large value for that of `x`
  obtain ⟨ls, hls⟩ := exists_assignment
    (fun j => if x.1 = some j then large else if σ.lookup j = some true then 1 else 0)
    (max n ((x.1.getD 0) + 1)) (by
      intro i hi
      have h1 : x.1 ≠ some i := by intro h; rw [h] at hi; simp at hi; omega
      have h2 := hσ i (by omega)
      simp [h1, h2])
  have agrees : Agrees σ ls := by
    intro i b hi
    rw [hls i]
    by_cases h : x.1 = some i
    · have := (hs x hx).1 i h
      cases b <;> simp_all [large]
    · cases b <;> simp_all
  refine Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ?_ (Nat.le_trans (le_evalStack hx) (hle ls agrees)))
  have pos : 0 < x.eval ls := by
    rcases x with ⟨_ | i, k⟩
    · exact (hs _ hx).2 rfl
    · simp only [Atom.eval, hls, large, ite_true]; omega
  refine evalStack_lt pos fun y hy => ?_
  have small : y.2 ≤ evalStack [] t := by
    refine Nat.le_trans ?_ (le_evalStack hy)
    rcases y with ⟨_ | _, _⟩ <;> simp [Atom.eval]
  have := hxy y hy
  rcases x with ⟨_ | i, k⟩ <;> rcases y with ⟨_ | j, k'⟩ <;>
    simp only [atMost, Atom.eval, hls] at this ⊢
  · simpa using this
  · have hj : (none : Option Nat) ≠ some j := nofun
    by_cases h : σ.lookup j = some true <;> simp_all <;> omega
  · simp [large]; omega
  · by_cases h : i = j
    · subst h; simp_all
    · have hj : some i ≠ some j := by simpa using h
      simp only [hj, ite_false, ite_true]
      split <;> omega

/-- How many parameters below `n` are not split yet. -/
def unsplit (σ : Signs) : Nat → Nat
  | 0 => 0
  | n + 1 => unsplit σ n + if σ.lookup n = none then 1 else 0

theorem unsplit_cons {i : Nat} (b : Bool) (new : σ.lookup i = none) (n : Nat) :
    unsplit ((i, b) :: σ) n + (if i < n then 1 else 0) = unsplit σ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unsplit, List.lookup_cons, ← ih]
    by_cases h : n = i
    · subst h; simp [new]
    · have : (n == i) = false := by simpa using h
      simp only [this]
      split <;> split <;> split <;> omega

theorem unsplit_le (σ : Signs) (n : Nat) : unsplit σ n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [unsplit]; split <;> omega

theorem same_complete {a b : VLevel} {n k : Nat} (hab : ∀ ls, Agrees σ ls → a.eval ls = b.eval ls)
    (ha : a.bound ≤ k) (hb : b.bound ≤ k) (hn : unsplit σ k < n) : same n σ a b = true := by
  induction n generalizing σ with
  | zero => cases hn
  | succ n ih =>
    have split {i : Nat} (new : σ.lookup i = none) (hi : i < k) :
        (same n ((i, false) :: σ) a b && same n ((i, true) :: σ) a b) = true := by
      have step (x : Bool) : same n ((i, x) :: σ) a b = true := by
        refine ih (fun ls H => hab ls fun j y hj => H j y ?_) ?_
        · rw [List.lookup_cons]
          split
          · have : j = i := by simpa using ‹(j == i) = true›
            rw [this, new] at hj; cases hj
          · exact hj
        · have := unsplit_cons x new k
          rw [ite_eq_left hi] at this; omega
      rw [step, step]; rfl
    cases hs : atoms σ a <;> cases ht : atoms σ b <;> simp only [same, hs, ht]
    case ok.ok s t =>
      have h (ls) (H : Agrees σ ls) : evalStack ls s = evalStack ls t := by
        rw [← atoms_sound H hs, ← atoms_sound H ht, hab ls H]
      exact Bool.and_eq_true_iff.mpr
        ⟨below_complete (atoms_valid hs) fun ls H => Nat.le_of_eq (h ls H),
          below_complete (atoms_valid ht) fun ls H => Nat.le_of_eq (h ls H).symm⟩
    all_goals
      first
        | exact split (atoms_error hs).1 (Nat.lt_of_lt_of_le (atoms_error hs).2 ha)
        | exact split (atoms_error ht).1 (Nat.lt_of_lt_of_le (atoms_error ht).2 hb)

end Complete

/-- **The procedure decides equality.** -/
theorem same_iff (a b : VLevel) : same (max a.bound b.bound + 1) [] a b = true ↔ a ≈ b := by
  rw [equiv_def]
  constructor
  · exact fun h ls => same_sound (σ := []) (fun _ _ h => nomatch h) h
  · refine fun h => same_complete (fun ls _ => h ls) (Nat.le_max_left _ _) (Nat.le_max_right _ _) ?_
    exact Nat.lt_succ_of_le (unsplit_le _ _)

/-- Equality of levels. Equal terms are found without any case. -/
instance : DecidableRel (α := VLevel) (· ≈ ·) := fun a b =>
  if eq : a = b then isTrue (eq ▸ rfl) else decidable_of_iff _ (same_iff a b)

/-! ## Controls -/

/-- `max` of `n` parameters, beginning with the first or with the last one. -/
def upTo : Nat → VLevel
  | 0 => .zero
  | n + 1 => .max (upTo n) (.param n)

def downFrom : Nat → VLevel
  | 0 => .zero
  | n + 1 => .max (.param n) (downFrom n)

/-- The order in a maximum of 32 parameters does not matter. A successor does. -/
theorem wide_maximum : upTo 32 ≈ downFrom 32 ∧ ¬ upTo 32 ≈ .succ (downFrom 32) ∧
    VLevel.succ (upTo 32) ≈ .max (.succ .zero) (.succ (downFrom 32)) ∧
    ¬ upTo 32 ≈ downFrom 31 := by
  decide +kernel

/-- The side of an `imax` is zero only if all of its parameters are. -/
theorem wide_imax : VLevel.imax (.param 40) (upTo 32) ≈ .imax (.param 40) (downFrom 32) ∧
    ¬ VLevel.imax (.param 40) (upTo 32) ≈ .max (.param 40) (downFrom 32) ∧
    VLevel.imax (.param 40) (.succ (upTo 32)) ≈ .max (.param 40) (.succ (downFrom 32)) := by
  decide +kernel

/-- `imax u v` and `max u v` differ where `v` is zero, and a positive lower bound changes that. -/
theorem imax_cases : ¬ VLevel.imax (.param 0) (.param 1) ≈ .max (.param 0) (.param 1) ∧
    VLevel.imax (.succ .zero) (.param 0) ≈ .param 0 ∧
    ¬ VLevel.imax (.succ (.succ .zero)) (.param 0) ≈ .param 0 ∧
    VLevel.imax (.param 0) (.imax (.param 1) (.param 2)) ≈
      .max (.imax (.param 0) (.param 2)) (.imax (.param 1) (.param 2)) ∧
    ¬ VLevel.imax (.imax (.param 0) (.param 1)) (.param 2) ≈
      .imax (.param 0) (.imax (.param 1) (.param 2)) := by decide +kernel

end Mettapedia.Languages.Lean.Spec.LevelEquality
