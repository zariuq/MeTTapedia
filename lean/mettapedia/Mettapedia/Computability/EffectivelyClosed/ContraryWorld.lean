module

public import Mettapedia.Computability.EffectivelyClosed.ForbiddenPatterns
public import Mettapedia.Computability.CantorSpace
public import Mettapedia.Logic.WorldModel.DefiniteViews.Opponents
public import Mettapedia.Logic.WorldModel.DefiniteViews.OneSource
public import Mathlib.Computability.PartrecCode
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# One computable list of laws that defeats every program with a thrifty budget

For every `k` there is a computable list of patterns such that

* all but `2 ^ -k` of all sequences satisfy the list (`exists_contrary_world`), so fair coins find a
  lawful sequence with probability at least `1 - 2 ^ -k`;
* any answers to fewer than `k` questions fit a lawful sequence (`exists_lawful_extending`): nothing
  is settled by the laws, and no test of a few questions finds anything wrong;
* yet no program that settles on a lawful sequence keeps within a computable budget of changes, as soon
  as the sums of the budget over the first `m` questions grow more slowly than `2 ^ m`.  In particular no
  program succeeds whose changes are bounded by one number for all questions
  (`no_bounded_program_in_contrary_world`).

The word "computable" is needed.  `patternAgent` settles on a lawful sequence, and on this one source all
changes of its first `m` answers together become small compared with `2 ^ m`
(`thrifty_and_right_in_contrary_world`).  It is thrifty, but nobody can compute in advance how thrifty.

The list forbids, for every program and every budget, the few beginnings that the program can hold
within the budget, at a length where they are a tiny part of all beginnings.  Both halves are known in
algorithmic randomness: no computable approximation of a random sequence has a computable bound for the
changes of its first `n` bits that becomes small compared with `2 ^ n`, but some approximations of random
sequences do change so rarely (S. Figueira, D. Hirschfeldt, J. Miller, K. M. Ng, A. Nies, *Counting the
changes of random Δ⁰₂ sets*, 2015, Proposition 5 and Theorem 11).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.EffectivelyClosed

open Set Filter MeasureTheory
open Nat.Partrec (Code)
open Mettapedia.Logic.WorldModel.DefiniteViews
open scoped ENNReal

/-! ## What a program has shown after a number of steps -/

/-- The answers of program `c` at stage `s` to the first `m` questions, if `t` steps suffice for all. -/
def row (t : ℕ) (c : Code) (s m : ℕ) : Option (List Bool) :=
  (List.range m).foldr
    (fun q rest => (c.evaln t (Nat.pair s q)).bind fun y => rest.map (List.cons (decide (y = 1)))) (some [])

/-- The sum of the budget `d` over the first `m` questions, if `t` steps suffice for all. -/
def spent (t : ℕ) (d : Code) (m : ℕ) : Option ℕ :=
  (List.range m).foldr (fun q rest => (d.evaln t q).bind fun y => rest.map (y + ·)) (some 0)

theorem row_eq_some {t s m : ℕ} {c : Code} {l : List Bool} :
    row t c s m = some l ↔
      ∃ y : ℕ → ℕ, (∀ q < m, y q ∈ c.evaln t (Nat.pair s q)) ∧ l = (List.range m).map fun q => decide (y q = 1) := by
  have general : ∀ (qs : List ℕ) (l : List Bool), qs.foldr
      (fun q rest => (c.evaln t (Nat.pair s q)).bind fun y => rest.map (List.cons (decide (y = 1)))) (some []) =
        some l ↔ (∀ q ∈ qs, (c.evaln t (Nat.pair s q)).isSome) ∧
          l = qs.map fun q => decide ((c.evaln t (Nat.pair s q)).getD 0 = 1) := by
    intro qs
    induction qs with
    | nil => exact fun l => ⟨fun same => ⟨fun _ member => absurd member List.not_mem_nil,
        (Option.some.inj same).symm⟩, fun ⟨_, same⟩ => congrArg some same.symm⟩
    | cons q qs ih =>
      intro l
      rw [List.foldr_cons]
      cases value : c.evaln t (Nat.pair s q) with
      | none => simp [value]
      | some y =>
        simp only [Option.bind_some, Option.map_eq_some_iff, ih, List.mem_cons, forall_eq_or_imp, value,
          Option.isSome_some, true_and, List.map_cons, Option.getD_some]
        constructor
        · rintro ⟨_, ⟨all, rfl⟩, rfl⟩
          exact ⟨all, rfl⟩
        · rintro ⟨all, rfl⟩
          exact ⟨_, ⟨all, rfl⟩, rfl⟩
  rw [row, general]
  constructor
  · rintro ⟨all, rfl⟩
    refine ⟨fun q => (c.evaln t (Nat.pair s q)).getD 0, fun q less => ?_, rfl⟩
    obtain ⟨y, value⟩ := Option.isSome_iff_exists.mp (all q (List.mem_range.mpr less))
    simp [value]
  · rintro ⟨y, all, rfl⟩
    refine ⟨fun q member => Option.isSome_iff_exists.mpr ⟨_, all q (List.mem_range.mp member)⟩, ?_⟩
    refine List.map_congr_left fun q member => ?_
    rw [Option.mem_def.mp (all q (List.mem_range.mp member)), Option.getD_some]

theorem spent_eq_some {t m : ℕ} {d : Code} {b : ℕ} :
    spent t d m = some b ↔
      ∃ y : ℕ → ℕ, (∀ q < m, y q ∈ d.evaln t q) ∧ b = ∑ q ∈ Finset.range m, y q := by
  have general : ∀ (qs : List ℕ) (b : ℕ), qs.foldr
      (fun q rest => (d.evaln t q).bind fun y => rest.map (y + ·)) (some 0) = some b ↔
        (∀ q ∈ qs, (d.evaln t q).isSome) ∧ b = (qs.map fun q => (d.evaln t q).getD 0).sum := by
    intro qs
    induction qs with
    | nil => exact fun b => ⟨fun same => ⟨fun _ member => absurd member List.not_mem_nil,
        (Option.some.inj same).symm⟩, fun ⟨_, same⟩ => congrArg some same.symm⟩
    | cons q qs ih =>
      intro b
      rw [List.foldr_cons]
      cases value : d.evaln t q with
      | none => simp [value]
      | some y =>
        simp only [Option.bind_some, Option.map_eq_some_iff, ih, List.mem_cons, forall_eq_or_imp, value,
          Option.isSome_some, true_and, List.map_cons, Option.getD_some, List.sum_cons]
        constructor
        · rintro ⟨_, ⟨all, rfl⟩, rfl⟩
          exact ⟨all, rfl⟩
        · rintro ⟨all, rfl⟩
          exact ⟨_, ⟨all, rfl⟩, rfl⟩
  rw [spent, general]
  constructor
  · rintro ⟨all, rfl⟩
    refine ⟨fun q => (d.evaln t q).getD 0, fun q less => ?_, ?_⟩
    · obtain ⟨y, value⟩ := Option.isSome_iff_exists.mp (all q (List.mem_range.mpr less))
      simp [value]
    · rw [Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
  · rintro ⟨y, all, rfl⟩
    refine ⟨fun q member => Option.isSome_iff_exists.mpr ⟨_, all q (List.mem_range.mp member)⟩, ?_⟩
    have : ((List.range m).map fun q => (d.evaln t q).getD 0) = (List.range m).map y :=
      List.map_congr_left fun q member => by
        rw [Option.mem_def.mp (all q (List.mem_range.mp member)), Option.getD_some]
    rw [this, Finset.sum_range, ← List.sum_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl

/-- What was shown is final. -/
theorem row_unique {t t' s m : ℕ} {c : Code} {l l' : List Bool} (first : row t c s m = some l)
    (second : row t' c s m = some l') : l = l' := by
  obtain ⟨y, all, rfl⟩ := row_eq_some.mp first
  obtain ⟨y', all', rfl⟩ := row_eq_some.mp second
  refine List.map_congr_left fun q member => ?_
  have less := List.mem_range.mp member
  have := Part.mem_unique (Code.evaln_sound (all q less)) (Code.evaln_sound (all' q less))
  rw [this]

theorem spent_unique {t t' m : ℕ} {d : Code} {b b' : ℕ} (first : spent t d m = some b)
    (second : spent t' d m = some b') : b = b' := by
  obtain ⟨y, all, rfl⟩ := spent_eq_some.mp first
  obtain ⟨y', all', rfl⟩ := spent_eq_some.mp second
  exact Finset.sum_congr rfl fun q member => Part.mem_unique
    (Code.evaln_sound (all q (Finset.mem_range.mp member)))
    (Code.evaln_sound (all' q (Finset.mem_range.mp member)))

theorem spent_of_le {t m m' : ℕ} {d : Code} {b : ℕ} (le : m' ≤ m) (shown : spent t d m = some b) :
    ∃ b', spent t d m' = some b' := by
  obtain ⟨y, all, rfl⟩ := spent_eq_some.mp shown
  exact ⟨_, spent_eq_some.mpr ⟨y, fun q less => all q (less.trans_le le), rfl⟩⟩

/-! ## The list of laws -/

/-- At length `m` the beginnings held within the budget are at most the part `2 ^ -(e + k + 1)` of all. -/
def fits (k t e m : ℕ) : Bool :=
  match spent t (Denumerable.ofNat Code e.unpair.2) m with
  | some b => decide (2 ^ (e + k + 1) * (1 + b) ≤ 2 ^ m)
  | none => false

/-- The first such length that is found within `t` steps. -/
def cut (k t e : ℕ) : Option ℕ := ((List.range (t + 1)).filterMap fun m => if fits k t e m then some m else none).head?

/-- The number of changes that program `c` has shown before stage `s`, on the first `m` questions. -/
def shownChanges (t : ℕ) (c : Code) (s m : ℕ) : ℕ :=
  ((List.range s).filterMap fun i => if row t c (i + 1) m = row t c i m then none else some i).length

/-- Whether all answers up to stage `s` have been shown. -/
def allShown (t : ℕ) (c : Code) (s m : ℕ) : Bool := (List.range (s + 1)).all fun i => (row t c i m).isSome

/-- A law that always holds. -/
def idleLaw : Pattern := [(0, true), (0, false)]

/-- "The first answers are not these." -/
def forbid (l : List Bool) : Pattern := (List.range l.length).map fun q => (q, l.getD q false)

/-- The law for index `e` (a program and a budget), after `t` steps, about stage `s`. -/
def contraryLaw (k e t s : ℕ) : Pattern :=
  match cut k t e with
  | none => idleLaw
  | some m =>
    match spent t (Denumerable.ofNat Code e.unpair.2) m, row t (Denumerable.ofNat Code e.unpair.1) s m with
    | some b, some l =>
      if allShown t (Denumerable.ofNat Code e.unpair.1) s m &&
          decide (shownChanges t (Denumerable.ofNat Code e.unpair.1) s m ≤ b) then forbid l else idleLaw
    | _, _ => idleLaw

/-- **The contrary world**: all these laws in one list. -/
def contrary (k n : ℕ) : Pattern := contraryLaw k n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2

theorem allows_idleLaw (x : ℕ → Bool) : Allows x idleLaw := by
  unfold Allows idleLaw
  cases value : x 0
  · exact ⟨(0, true), by simp, by simp [value]⟩
  · exact ⟨(0, false), by simp, by simp [value]⟩

theorem allows_forbid {x : ℕ → Bool} {l : List Bool} :
    Allows x (forbid l) ↔ ¬ ∀ q < l.length, x q = l.getD q false := by
  simp only [Allows, forbid, List.mem_map, List.mem_range, not_forall]
  constructor
  · rintro ⟨_, ⟨q, less, rfl⟩, differ⟩
    exact ⟨q, less, differ⟩
  · rintro ⟨q, less, differ⟩
    exact ⟨_, ⟨q, less, rfl⟩, differ⟩

theorem fits_iff {k t e m : ℕ} : fits k t e m = true ↔
    ∃ b, spent t (Denumerable.ofNat Code e.unpair.2) m = some b ∧ 2 ^ (e + k + 1) * (1 + b) ≤ 2 ^ m := by
  unfold fits
  cases spent t (Denumerable.ofNat Code e.unpair.2) m <;> simp

theorem cut_eq_some {k t e m : ℕ} :
    cut k t e = some m ↔ m ≤ t ∧ fits k t e m = true ∧ ∀ j < m, fits k t e j = false := by
  have general : ∀ (n : ℕ) (m : ℕ), ((List.range n).filterMap fun m => if fits k t e m then some m else none).head? =
      some m ↔ m < n ∧ fits k t e m = true ∧ ∀ j < m, fits k t e j = false := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro m
      rw [List.range_succ, List.filterMap_append, List.head?_append]
      cases before : ((List.range n).filterMap fun m => if fits k t e m then some m else none).head? with
      | some i =>
        have found := (ih i).mp before
        simp only [Option.some_or, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨by omega, found.2⟩
        · rintro ⟨_, good, first⟩
          by_contra different
          rcases Nat.lt_or_gt_of_ne different with less | less
          · rw [first i less] at found
            exact absurd found.2.1 (by decide)
          · rw [found.2.2 m less] at good
            exact absurd good (by decide)
      | none =>
        have nothing (i : ℕ) (less : i < n) : fits k t e i = false := by
          by_contra good
          rw [Bool.not_eq_false] at good
          have : ∃ i, i < n ∧ fits k t e i = true := ⟨i, less, good⟩
          classical
          have first := (ih (Nat.find this)).mpr ⟨(Nat.find_spec this).1, (Nat.find_spec this).2,
            fun j earlier => by
              have := Nat.find_min this earlier
              simp only [not_and, Bool.not_eq_true] at this
              exact this (earlier.trans (Nat.find_spec ‹∃ i, i < n ∧ fits k t e i = true›).1)⟩
          rw [before] at first
          exact absurd first (by simp)
        by_cases last : fits k t e n = true
        · simp only [Option.none_or, List.filterMap_cons, last, ite_true, List.filterMap_nil, List.head?_cons,
            Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨Nat.lt_succ_self _, last, nothing⟩
          · rintro ⟨less, good, _⟩
            by_contra different
            rw [nothing m (by omega)] at good
            exact absurd good (by decide)
        · simp only [Option.none_or, List.filterMap_cons, last, List.filterMap_nil]
          constructor
          · intro impossible
            exact absurd impossible (by simp)
          · rintro ⟨less, good, _⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp less with earlier | rfl
            · rw [nothing m earlier] at good
              exact absurd good (by decide)
            · exact absurd good last
  rw [cut, general]
  exact and_congr_left fun _ => Nat.lt_succ_iff

/-- The length chosen for an index does not depend on the number of steps. -/
theorem cut_unique {k t t' e m m' : ℕ} (first : cut k t e = some m) (second : cut k t' e = some m') : m = m' := by
  have one_way {t t' m m' : ℕ} (first : cut k t e = some m) (second : cut k t' e = some m') : ¬ m' < m := by
    intro less
    obtain ⟨_, good, least⟩ := cut_eq_some.mp first
    obtain ⟨b, shown, _⟩ := fits_iff.mp good
    obtain ⟨b', shown'⟩ := spent_of_le less.le shown
    obtain ⟨_, good', _⟩ := cut_eq_some.mp second
    obtain ⟨b'', shown'', small⟩ := fits_iff.mp good'
    have here : fits k t e m' = true := fits_iff.mpr ⟨b', shown', by rw [spent_unique shown' shown'']; exact small⟩
    rw [least m' less] at here
    exact absurd here (by decide)
  exact le_antisymm (not_lt.mp (one_way first second)) (not_lt.mp (one_way second first))

/-! ## The laws exclude few sequences -/

section Size

variable {α : Type*} [DecidableEq α]

/-- The number of changes of a sequence before stage `s`. -/
def changesBefore (r : ℕ → α) (s : ℕ) : ℕ := ((Finset.range s).filter fun i => r (i + 1) ≠ r i).card

theorem eq_of_changesBefore_eq {r : ℕ → α} {s s' : ℕ} (same : changesBefore r s = changesBefore r s') :
    r s = r s' := by
  have ordered {s s' : ℕ} (le : s ≤ s') (same : changesBefore r s = changesBefore r s') : r s = r s' := by
    have sub : (Finset.range s).filter (fun i => r (i + 1) ≠ r i) ⊆
        (Finset.range s').filter fun i => r (i + 1) ≠ r i :=
      Finset.filter_subset_filter _ (Finset.range_mono le)
    have equal := Finset.eq_of_subset_of_card_le sub same.ge
    have steady (i : ℕ) (from_s : s ≤ i) (to_s' : i < s') : r (i + 1) = r i := by
      by_contra changed
      have : i ∈ (Finset.range s').filter fun i => r (i + 1) ≠ r i :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr to_s', changed⟩
      rw [← equal] at this
      have := Finset.mem_range.mp (Finset.mem_filter.mp this).1
      omega
    induction s', le using Nat.le_induction with
    | base => rfl
    | succ s' le ih =>
      have inner : changesBefore r s = changesBefore r s' := by
        refine le_antisymm (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))) ?_
        rw [same]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ s')))
      have sub' : (Finset.range s).filter (fun i => r (i + 1) ≠ r i) ⊆
          (Finset.range s').filter fun i => r (i + 1) ≠ r i :=
        Finset.filter_subset_filter _ (Finset.range_mono le)
      exact (ih inner sub' (Finset.eq_of_subset_of_card_le sub' inner.ge)
        fun i from_s to_s' => steady i from_s (by omega)).trans (steady s' le (Nat.lt_succ_self s')).symm
  rcases le_total s s' with le | le
  · exact ordered le same
  · exact (ordered le same.symm).symm

/-- A sequence takes at most `b + 1` values at the stages before which it changed at most `b` times. -/
theorem encard_values_le (r : ℕ → α) (b : ℕ) : (r '' {s | changesBefore r s ≤ b}).encard ≤ b + 1 := by
  classical
  let stage (y : α) : ℕ := if found : ∃ s, changesBefore r s ≤ b ∧ r s = y then found.choose else 0
  have spec (y : α) (member : y ∈ r '' {s | changesBefore r s ≤ b}) :
      changesBefore r (stage y) ≤ b ∧ r (stage y) = y := by
    have found : ∃ s, changesBefore r s ≤ b ∧ r s = y := member
    simp only [stage, dite_eq_left found]
    exact found.choose_spec
  have := Set.encard_le_encard_of_injOn (s := r '' {s | changesBefore r s ≤ b})
    (t := ((Finset.range (b + 1) : Finset ℕ) : Set ℕ)) (f := fun y => changesBefore r (stage y))
    (fun y member => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (spec y member).1)))
    fun y member y' member' same =>
      (spec y member).2.symm.trans ((eq_of_changesBefore_eq same).trans (spec y' member').2)
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at this

end Size

theorem length_of_row {t s m : ℕ} {c : Code} {l : List Bool} (shown : row t c s m = some l) : l.length = m := by
  obtain ⟨y, _, rfl⟩ := row_eq_some.mp shown
  simp

/-- When a law for index `e` excludes something, what it excludes is one of the beginnings that the program
holds within the budget. -/
theorem contraryLaw_cases (k e t s : ℕ) : contraryLaw k e t s = idleLaw ∨
    ∃ m b l, cut k t e = some m ∧ spent t (Denumerable.ofNat Code e.unpair.2) m = some b ∧
      row t (Denumerable.ofNat Code e.unpair.1) s m = some l ∧
      allShown t (Denumerable.ofNat Code e.unpair.1) s m = true ∧
      shownChanges t (Denumerable.ofNat Code e.unpair.1) s m ≤ b ∧ contraryLaw k e t s = forbid l := by
  unfold contraryLaw
  cases found : cut k t e with
  | none => exact Or.inl rfl
  | some m =>
    cases sum : spent t (Denumerable.ofNat Code e.unpair.2) m with
    | none => exact Or.inl (by simp [sum])
    | some b =>
      cases value : row t (Denumerable.ofNat Code e.unpair.1) s m with
      | none => exact Or.inl (by simp [sum, value])
      | some l =>
        simp only [sum, value]
        split
        · next good =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at good
          exact Or.inr ⟨m, b, l, rfl, sum, value, good.1, good.2, rfl⟩
        · exact Or.inl rfl

/-- The beginnings with the answers `l`. -/
theorem coinMeasure_beginning (l : List Bool) :
    coinMeasure {x | ∀ q < l.length, x q = l.getD q false} = (1 / 2) ^ l.length := by
  rw [← coinMeasure_cylinderSet l.length fun i => l.getD i false]
  congr 1
  ext x
  exact ⟨fun all i => all i i.isLt, fun all q less => all ⟨q, less⟩⟩

/-- **The laws of one index exclude at most `2 ^ -(e + k + 1)` of all sequences.** -/
theorem coinMeasure_excluded_le (k e : ℕ) :
    coinMeasure {x | ∃ t s, ¬ Allows x (contraryLaw k e t s)} ≤ (1 / 2) ^ (e + k + 1) := by
  classical
  let c : Code := Denumerable.ofNat Code e.unpair.1
  let d : Code := Denumerable.ofNat Code e.unpair.2
  by_cases active : ∃ t s, contraryLaw k e t s ≠ idleLaw
  · obtain ⟨t₀, s₀, busy⟩ := active
    obtain ⟨m, b, _, found, sum, _⟩ := (contraryLaw_cases k e t₀ s₀).resolve_left busy
    have small : 2 ^ (e + k + 1) * (1 + b) ≤ 2 ^ m := by
      obtain ⟨b', sum', small⟩ := fits_iff.mp (cut_eq_some.mp found).2.1
      rwa [spent_unique sum sum']
    -- the final rows of the program, as far as they are ever shown
    let final (s : ℕ) : Option (List Bool) := if shown : ∃ t l, row t c s m = some l
      then some shown.choose_spec.choose else none
    have final_eq {t s : ℕ} {l : List Bool} (shown : row t c s m = some l) : final s = some l := by
      have some_time : ∃ t l, row t c s m = some l := ⟨t, l, shown⟩
      simp only [final, dite_eq_left some_time]
      exact congrArg some (row_unique some_time.choose_spec.choose_spec shown)
    let held : Set (Option (List Bool)) := final '' {s | changesBefore final s ≤ b}
    have few : held.encard ≤ b + 1 := encard_values_le final b
    have finite : held.Finite := Set.finite_of_encard_le_coe (k := b + 1) (by exact_mod_cast few)
    have covered : {x | ∃ t s, ¬ Allows x (contraryLaw k e t s)} ⊆
        ⋃ o ∈ finite.toFinset, {x | ∃ l, o = some l ∧ l.length = m ∧ ∀ q < l.length, x q = l.getD q false} := by
      rintro x ⟨t, s, violated⟩
      rcases contraryLaw_cases k e t s with idle | ⟨m', b', l, found', sum', shown, all, cheap, law⟩
      · rw [idle] at violated
        exact absurd (allows_idleLaw x) violated
      · obtain rfl := cut_unique found found'
        obtain rfl := spent_unique sum sum'
        rw [law, allows_forbid, not_not] at violated
        have rows (i : ℕ) (le : i ≤ s) : row t c i m = final i := by
          have := List.all_eq_true.mp all i (List.mem_range.mpr (Nat.lt_succ_of_le le))
          obtain ⟨l', shown'⟩ := Option.isSome_iff_exists.mp this
          rw [show row t c i m = some l' from shown', final_eq shown']
        have count : changesBefore final s = shownChanges t c s m := by
          have : (List.range s).filterMap (fun i => if row t c (i + 1) m = row t c i m then none else some i) =
              (List.range s).filter fun i => decide (final (i + 1) ≠ final i) := by
            rw [← List.filterMap_eq_filter]
            refine List.filterMap_congr fun i member => ?_
            have less := List.mem_range.mp member
            rw [rows (i + 1) less, rows i less.le]
            by_cases same : final (i + 1) = final i <;> simp [Option.guard, same]
          rw [shownChanges, this, changesBefore, Finset.card, Finset.filter_val, Finset.range_val]
          exact (Multiset.coe_card _).symm ▸ rfl
        refine mem_biUnion (x := some l) (Finset.mem_coe.mpr (finite.mem_toFinset.mpr
          ⟨s, count.trans_le cheap, final_eq shown⟩)) ⟨l, rfl, length_of_row shown, violated⟩
    have each (o : Option (List Bool)) :
        coinMeasure {x | ∃ l, o = some l ∧ l.length = m ∧ ∀ q < l.length, x q = l.getD q false} ≤ (1 / 2) ^ m := by
      cases o with
      | none =>
        simp
      | some l =>
        by_cases size : l.length = m
        · rw [← size, ← coinMeasure_beginning l]
          exact measure_mono fun x ⟨l', same, _, all⟩ => by
            obtain rfl := Option.some.inj same
            exact all
        · have : {x : CantorSpace | ∃ l', some l = some l' ∧ l'.length = m ∧ ∀ q < l'.length, x q = l'.getD q false} = ∅ :=
            eq_empty_of_forall_notMem fun x ⟨l', same, right, _⟩ => size (Option.some.inj same ▸ right)
          rw [this, measure_empty]
          exact zero_le
    have number : (finite.toFinset.card : ℝ≥0∞) ≤ b + 1 := by
      rw [finite.encard_eq_coe_toFinset_card] at few
      exact_mod_cast few
    calc coinMeasure {x | ∃ t s, ¬ Allows x (contraryLaw k e t s)}
        ≤ ∑ o ∈ finite.toFinset, coinMeasure
            {x | ∃ l, o = some l ∧ l.length = m ∧ ∀ q < l.length, x q = l.getD q false} :=
          (measure_mono covered).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _o ∈ finite.toFinset, (1 / 2 : ℝ≥0∞) ^ m := Finset.sum_le_sum fun o _ => each o
      _ = finite.toFinset.card * (1 / 2) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b + 1) * (1 / 2) ^ m := by gcongr
      _ ≤ (1 / 2) ^ (e + k + 1) := by
          have power (n : ℕ) : (1 / 2 : ℝ≥0∞) ^ n = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [one_div, ← ENNReal.inv_pow, Nat.cast_pow]
            rfl
          rw [power, power, ← div_eq_mul_inv]
          refine ENNReal.div_le_of_le_mul ?_
          rw [mul_comm, ← div_eq_mul_inv]
          refine (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))).mpr ?_
          have : (b + 1) * 2 ^ (e + k + 1) ≤ 2 ^ m := by
            rw [mul_comm, add_comm b 1]
            exact small
          exact_mod_cast this
  · push Not at active
    have : {x | ∃ t s, ¬ Allows x (contraryLaw k e t s)} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨t, s, violated⟩ => violated (active t s ▸ allows_idleLaw x)
    rw [this, measure_empty]
    exact zero_le

/-- **All laws together exclude at most `2 ^ -k` of all sequences.** -/
theorem coinMeasure_contrary_le (k : ℕ) :
    coinMeasure {x | ¬ ∀ n, Allows x (contrary k n)} ≤ (1 / 2) ^ k := by
  have covered : {x | ¬ ∀ n, Allows x (contrary k n)} ⊆
      ⋃ e, {x | ∃ t s, ¬ Allows x (contraryLaw k e t s)} := by
    intro x violated
    obtain ⟨n, law⟩ := not_forall.mp violated
    exact mem_iUnion.mpr ⟨n.unpair.1, n.unpair.2.unpair.1, n.unpair.2.unpair.2, law⟩
  calc coinMeasure {x | ¬ ∀ n, Allows x (contrary k n)}
      ≤ ∑' e, coinMeasure {x | ∃ t s, ¬ Allows x (contraryLaw k e t s)} :=
        (measure_mono covered).trans (measure_iUnion_le _)
    _ ≤ ∑' e : ℕ, (1 / 2 : ℝ≥0∞) ^ (e + k + 1) := tsum_le_tsum fun e => coinMeasure_excluded_le k e
    _ = (1 / 2) ^ k := by
        have split (e : ℕ) : (1 / 2 : ℝ≥0∞) ^ (e + k + 1) = (1 / 2) ^ k * (1 / 2) ^ (e + 1) := by
          rw [← pow_add]
          congr 1
          ring
        simp only [split]
        rw [ENNReal.tsum_mul_left]
        have half : ∑' e : ℕ, (1 / 2 : ℝ≥0∞) ^ (e + 1) = 1 := by
          rw [ENNReal.tsum_geometric_add_one, one_div, ENNReal.one_sub_inv_two]
          exact ENNReal.mul_inv_cancel (by simp) (by simp)
        rw [half, mul_one]

/-! ## Thrifty programs fail -/

/-- After enough steps finitely many values of a total program are all shown. -/
theorem exists_steps {c : Code} {g : ℕ → ℕ} (computes : ∀ n, g n ∈ c.eval n) (inputs : Finset ℕ) :
    ∃ t, ∀ t' ≥ t, ∀ n ∈ inputs, g n ∈ c.evaln t' n := by
  choose steps shown using fun n => Code.evaln_complete.mp (computes n)
  exact ⟨inputs.sup steps, fun t' late n member =>
    Code.evaln_mono ((Finset.le_sup member).trans late) (shown n)⟩

/-- **No thrifty program settles on a lawful sequence.**  Let a program change its answer to question `q` at
most `h q` times, for a computable `h` whose sums over the first `m` questions become small compared with
`2 ^ m`.  Then the sequence on which it settles violates one of the laws. -/
theorem contrary_defeats (k : ℕ) {f : ℕ → ℕ → Bool} {h : ℕ → ℕ} (hf : Computable₂ f) (hh : Computable h)
    (thrifty : ∀ j, ∃ m, 2 ^ j * (1 + ∑ q ∈ Finset.range m, h q) ≤ 2 ^ m) (cheap : ∀ q, price f q ≤ h q)
    {v : ℕ → Bool} (settles : Settles f v) : ¬ ∀ n, Allows v (contrary k n) := by
  classical
  intro lawful
  -- codes for the program and for the budget
  let g : ℕ → ℕ := fun n => if f n.unpair.1 n.unpair.2 then 1 else 0
  have hg : Computable g := by
    have := hf.comp (Computable.fst.comp Primrec.unpair.to_comp) (Computable.snd.comp Primrec.unpair.to_comp)
    exact (Computable.cond this (Computable.const 1) (Computable.const 0)).of_eq fun n => by
      simp only [g]
      cases f n.unpair.1 n.unpair.2 <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  obtain ⟨d, hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hh.partrec)
  have runs (n : ℕ) : g n ∈ c.eval n := by rw [hc]; exact Part.mem_some _
  have pays (n : ℕ) : h n ∈ d.eval n := by rw [hd]; exact Part.mem_some _
  let e : ℕ := Nat.pair (Encodable.encode c) (Encodable.encode d)
  have hc' : Denumerable.ofNat Code e.unpair.1 = c := by simp [e]
  have hd' : Denumerable.ofNat Code e.unpair.2 = d := by simp [e]
  -- the length chosen for this program and this budget
  obtain ⟨m₀, small₀⟩ := thrifty (e + k + 1)
  obtain ⟨t₀, budget₀⟩ := exists_steps pays (Finset.range m₀)
  have fits₀ (t : ℕ) (late : t₀ ≤ t) : fits k t e m₀ = true := by
    refine fits_iff.mpr ⟨_, ?_, small₀⟩
    rw [hd']
    exact spent_eq_some.mpr ⟨h, fun q less => budget₀ t late q (Finset.mem_range.mpr less), rfl⟩
  obtain ⟨m, found⟩ : ∃ m, cut k (max t₀ m₀) e = some m := by
    have good : ∃ j, fits k (max t₀ m₀) e j = true := ⟨m₀, fits₀ _ (le_max_left _ _)⟩
    exact ⟨Nat.find good, cut_eq_some.mpr ⟨(Nat.find_min' good (fits₀ _ (le_max_left _ _))).trans (le_max_right _ _),
      Nat.find_spec good, fun j less => by simpa using Nat.find_min good less⟩⟩
  -- the program settles on the first `m` questions
  have agree : ∀ᶠ s in atTop, ∀ q ∈ Finset.range m, f s q = v q :=
    (Filter.eventually_all_finset _).mpr fun q _ => settles q
  obtain ⟨s, same⟩ := agree.exists
  -- after enough steps everything up to that stage is shown
  obtain ⟨t₁, budget⟩ := exists_steps pays (Finset.range m)
  obtain ⟨t₂, table⟩ := exists_steps runs
    ((Finset.range (s + 1) ×ˢ Finset.range m).image fun p => Nat.pair p.1 p.2)
  let t : ℕ := max (max t₀ m₀) (max t₁ t₂)
  have rows (i : ℕ) (le : i ≤ s) : row t c i m = some ((List.range m).map (f i)) := by
    refine row_eq_some.mpr ⟨fun q => g (Nat.pair i q), fun q less => ?_, List.map_congr_left fun q _ => ?_⟩
    · exact table t ((le_max_right _ _).trans (le_max_right _ _)) _ (Finset.mem_image.mpr
        ⟨(i, q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le le), Finset.mem_range.mpr less⟩, rfl⟩)
    · simp only [g, Nat.unpair_pair]
      cases f i q <;> simp
  have found' : cut k t e = some m := by
    obtain ⟨le, good, first⟩ := cut_eq_some.mp found
    have good' : fits k t e m = true := by
      obtain ⟨b, sum, small⟩ := fits_iff.mp good
      refine fits_iff.mpr ⟨b, ?_, small⟩
      obtain ⟨y, all, rfl⟩ := spent_eq_some.mp sum
      exact spent_eq_some.mpr ⟨y, fun q less => Code.evaln_mono (le_max_left _ _) (all q less), rfl⟩
    have exists_good : ∃ j, fits k t e j = true := ⟨m, good'⟩
    have here : cut k t e = some (Nat.find exists_good) := cut_eq_some.mpr
      ⟨(Nat.find_min' exists_good good').trans (le.trans (le_max_left _ _)), Nat.find_spec exists_good,
        fun j less => by simpa using Nat.find_min exists_good less⟩
    rw [here, cut_unique here found]
  have sum : spent t d m = some (∑ q ∈ Finset.range m, h q) :=
    spent_eq_some.mpr ⟨h, fun q less => budget t ((le_max_left _ _).trans (le_max_right _ _)) q
      (Finset.mem_range.mpr less), rfl⟩
  have few : shownChanges t c s m ≤ ∑ q ∈ Finset.range m, h q := by
    have list : (List.range s).filterMap (fun i => if row t c (i + 1) m = row t c i m then none else some i) =
        (List.range s).filter fun i => decide ((List.range m).map (f (i + 1)) ≠ (List.range m).map (f i)) := by
      rw [← List.filterMap_eq_filter]
      refine List.filterMap_congr fun i member => ?_
      have less := List.mem_range.mp member
      rw [rows (i + 1) less, rows i less.le]
      by_cases equal : (List.range m).map (f (i + 1)) = (List.range m).map (f i) <;> simp [Option.guard, equal]
    have inside : (((Finset.range s).filter fun i => (List.range m).map (f (i + 1)) ≠ (List.range m).map (f i) :
        Finset ℕ) : Set ℕ) ⊆ {n | beginning m (f (n + 1)) ≠ beginning m (f n)} := by
      intro i member equal
      refine (Finset.mem_filter.mp member).2 (List.map_congr_left fun q inside => ?_)
      exact congrFun equal ⟨q, List.mem_range.mp inside⟩
    have total := (encard_le_encard inside).trans ((encard_changes_beginning_le f m).trans
      (Finset.sum_le_sum fun q _ => cheap q))
    rw [Set.encard_coe_eq_coe_finsetCard, ← Nat.cast_sum] at total
    have number : shownChanges t c s m =
        ((Finset.range s).filter fun i => (List.range m).map (f (i + 1)) ≠ (List.range m).map (f i)).card := by
      rw [shownChanges, list, Finset.card, Finset.filter_val, Finset.range_val]
      exact (Multiset.coe_card _).symm ▸ rfl
    rw [number]
    exact_mod_cast total
  have shown : allShown t c s m = true := List.all_eq_true.mpr fun i member => by
    rw [rows i (Nat.le_of_lt_succ (List.mem_range.mp member))]
    rfl
  -- so the law about that stage forbids the final answers
  have law : contraryLaw k e t s = forbid ((List.range m).map (f s)) := by
    simp only [contraryLaw, found', hc', hd', sum, rows s le_rfl, shown, Bool.true_and, decide_eq_true_eq.mpr few,
      ite_true]
  have here := lawful (Nat.pair e (Nat.pair t s))
  simp only [contrary, Nat.unpair_pair] at here
  rw [law, allows_forbid] at here
  refine here fun q less => ?_
  simp only [List.length_map, List.length_range] at less
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range less]
  exact (same q (Finset.mem_range.mpr less)).symm

/-! ## The list of laws is computable -/

section Primitive

open Primrec

theorem two_pow_primrec : Primrec fun n : ℕ => 2 ^ n := by
  refine (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

theorem row_primrec : Primrec fun p : (ℕ × Code) × (ℕ × ℕ) => row p.1.1 p.1.2 p.2.1 p.2.2 := by
  have value : Primrec fun r : ((ℕ × Code) × (ℕ × ℕ)) × (ℕ × Option (List Bool)) =>
      Code.evaln r.1.1.1 r.1.1.2 (Nat.pair r.1.2.1 r.2.1) :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)))
  have put : Primrec₂ fun (r : (((ℕ × Code) × (ℕ × ℕ)) × (ℕ × Option (List Bool))) × ℕ) (l : List Bool) =>
      decide (r.2 = 1) :: l :=
    Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)) Primrec.snd
  have step : Primrec₂ fun (p : (ℕ × Code) × (ℕ × ℕ)) (r : ℕ × Option (List Bool)) =>
      (Code.evaln p.1.1 p.1.2 (Nat.pair p.2.1 r.1)).bind fun y => r.2.map (List.cons (decide (y = 1))) :=
    Primrec.option_bind value (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) put)
  exact Primrec.list_foldr (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const _) step

theorem spent_primrec : Primrec fun p : (ℕ × Code) × ℕ => spent p.1.1 p.1.2 p.2 := by
  have value : Primrec fun r : ((ℕ × Code) × ℕ) × (ℕ × Option ℕ) => Code.evaln r.1.1.1 r.1.1.2 r.2.1 :=
    Code.primrec_evaln.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  have add : Primrec₂ fun (r : (((ℕ × Code) × ℕ) × (ℕ × Option ℕ)) × ℕ) (b : ℕ) => r.2 + b :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have step : Primrec₂ fun (p : (ℕ × Code) × ℕ) (r : ℕ × Option ℕ) =>
      (Code.evaln p.1.1 p.1.2 r.1).bind fun y => r.2.map (y + ·) :=
    Primrec.option_bind value (Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) add)
  exact Primrec.list_foldr (Primrec.list_range.comp Primrec.snd) (Primrec.const _) step

theorem budgetCode_primrec : Primrec fun e : ℕ => Denumerable.ofNat Code e.unpair.2 :=
  (Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.unpair)

theorem programCode_primrec : Primrec fun e : ℕ => Denumerable.ofNat Code e.unpair.1 :=
  (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)

theorem fits_primrec (k : ℕ) : Primrec fun p : (ℕ × ℕ) × ℕ => fits k p.1.1 p.1.2 p.2 := by
  have sum : Primrec fun p : (ℕ × ℕ) × ℕ => spent p.1.1 (Denumerable.ofNat Code p.1.2.unpair.2) p.2 :=
    spent_primrec.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (budgetCode_primrec.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
  have test : Primrec₂ fun (p : (ℕ × ℕ) × ℕ) (b : ℕ) => decide (2 ^ (p.1.2 + k + 1) * (1 + b) ≤ 2 ^ p.2) := by
    have power : Primrec fun r : ((ℕ × ℕ) × ℕ) × ℕ => 2 ^ (r.1.1.2 + k + 1) :=
      two_pow_primrec.comp (Primrec.succ.comp (Primrec.nat_add.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const k)))
    exact Primrec.nat_le.decide.comp
      (Primrec.nat_mul.comp power (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd))
      (two_pow_primrec.comp (Primrec.snd.comp Primrec.fst))
  refine (Primrec.option_casesOn sum (Primrec.const false) test).of_eq fun p => ?_
  unfold fits
  cases spent p.1.1 (Denumerable.ofNat Code p.1.2.unpair.2) p.2 <;> rfl

theorem cut_primrec (k : ℕ) : Primrec fun p : ℕ × ℕ => cut k p.1 p.2 := by
  have keep : Primrec₂ fun (p : ℕ × ℕ) (m : ℕ) => if fits k p.1 p.2 m then some m else none :=
    Primrec.ite (Primrec.eq.comp ((fits_primrec k).comp (Primrec.pair Primrec.fst Primrec.snd))
      (Primrec.const true)) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.list_head?.comp
    (Primrec.listFilterMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) keep)

theorem shownChanges_primrec :
    Primrec fun p : (ℕ × Code) × (ℕ × ℕ) => shownChanges p.1.1 p.1.2 p.2.1 p.2.2 := by
  have at_ (next : ℕ → ℕ) (hn : Primrec next) : Primrec fun r : ((ℕ × Code) × (ℕ × ℕ)) × ℕ =>
      row r.1.1.1 r.1.1.2 (next r.2) r.1.2.2 :=
    row_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (hn.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have keep : Primrec₂ fun (p : (ℕ × Code) × (ℕ × ℕ)) (i : ℕ) =>
      if row p.1.1 p.1.2 (i + 1) p.2.2 = row p.1.1 p.1.2 i p.2.2 then none else some i :=
    Primrec.ite (Primrec.eq.comp (at_ _ Primrec.succ) (at_ _ Primrec.id)) (Primrec.const none)
      (Primrec.option_some.comp Primrec.snd)
  exact Primrec.list_length.comp
    (Primrec.listFilterMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) keep)

theorem allShown_primrec : Primrec fun p : (ℕ × Code) × (ℕ × ℕ) => allShown p.1.1 p.1.2 p.2.1 p.2.2 := by
  have test : Primrec₂ fun (p : (ℕ × Code) × (ℕ × ℕ)) (i : ℕ) => (row p.1.1 p.1.2 i p.2.2).isSome :=
    Primrec.option_isSome.comp (row_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) test

theorem forbid_primrec : Primrec forbid := by
  have entry : Primrec₂ fun (l : List Bool) (q : ℕ) => (q, l.getD q false) :=
    Primrec.pair Primrec.snd ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)
  exact Primrec.list_map (Primrec.list_range.comp Primrec.list_length) entry

/-- What the law about stage `s` says once the length `m`, the sum `b` and the answers `l` are known.  Here
`x = ((t, c), (s, m))`. -/
def verdict (x : (ℕ × Code) × (ℕ × ℕ)) (b : ℕ) (l : List Bool) : Pattern :=
  if allShown x.1.1 x.1.2 x.2.1 x.2.2 && decide (shownChanges x.1.1 x.1.2 x.2.1 x.2.2 ≤ b) then forbid l
  else idleLaw

theorem verdict_primrec : Primrec fun r : (((ℕ × Code) × (ℕ × ℕ)) × ℕ) × List Bool => verdict r.1.1 r.1.2 r.2 := by
  have cheap : Primrec fun r : (((ℕ × Code) × (ℕ × ℕ)) × ℕ) × List Bool =>
      decide (shownChanges r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 ≤ r.1.2) :=
    Primrec.nat_le.decide.comp (shownChanges_primrec.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp
      (allShown_primrec.comp (Primrec.fst.comp Primrec.fst)) cheap) (Primrec.const true))
    (forbid_primrec.comp Primrec.snd) (Primrec.const _)

/-- The same before the answers are known. -/
def verdictOnRow (x : (ℕ × Code) × (ℕ × ℕ)) (b : ℕ) : Pattern :=
  (row x.1.1 x.1.2 x.2.1 x.2.2).elim idleLaw (verdict x b)

theorem verdictOnRow_primrec :
    Primrec fun r : ((ℕ × Code) × (ℕ × ℕ)) × ℕ => verdictOnRow r.1 r.2 :=
  (Primrec.option_casesOn (o := fun r : ((ℕ × Code) × (ℕ × ℕ)) × ℕ => row r.1.1.1 r.1.1.2 r.1.2.1 r.1.2.2)
    (f := fun _ => idleLaw) (g := fun r l => verdict r.1 r.2 l)
    (row_primrec.comp Primrec.fst) (Primrec.const _) verdict_primrec.to₂).of_eq fun r => by
      unfold verdictOnRow
      cases row r.1.1.1 r.1.1.2 r.1.2.1 r.1.2.2 <;> rfl

/-- The same before the sum of the budget is known. -/
def verdictOnBudget (d : Code) (x : (ℕ × Code) × (ℕ × ℕ)) : Pattern :=
  (spent x.1.1 d x.2.2).elim idleLaw (verdictOnRow x)

theorem verdictOnBudget_primrec :
    Primrec fun r : Code × ((ℕ × Code) × (ℕ × ℕ)) => verdictOnBudget r.1 r.2 := by
  have sum : Primrec fun r : Code × ((ℕ × Code) × (ℕ × ℕ)) => spent r.2.1.1 r.1 r.2.2.2 :=
    spent_primrec.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.option_casesOn (o := fun r : Code × ((ℕ × Code) × (ℕ × ℕ)) => spent r.2.1.1 r.1 r.2.2.2)
    (f := fun _ => idleLaw) (g := fun r b => verdictOnRow r.2 b) sum (Primrec.const _)
    (verdictOnRow_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun r => ?_
  unfold verdictOnBudget
  cases spent r.2.1.1 r.1 r.2.2.2 <;> rfl

theorem contraryLaw_eq (k e t s : ℕ) : contraryLaw k e t s = (cut k t e).elim idleLaw fun m =>
    verdictOnBudget (Denumerable.ofNat Code e.unpair.2) ((t, Denumerable.ofNat Code e.unpair.1), (s, m)) := by
  unfold contraryLaw verdictOnBudget verdictOnRow verdict
  cases cut k t e with
  | none => rfl
  | some m =>
    simp only [Option.elim_some]
    cases spent t (Denumerable.ofNat Code e.unpair.2) m <;>
      cases row t (Denumerable.ofNat Code e.unpair.1) s m <;> rfl

theorem contraryLaw_primrec (k : ℕ) :
    Primrec fun p : ℕ × (ℕ × ℕ) => contraryLaw k p.1 p.2.1 p.2.2 := by
  have found : Primrec fun p : ℕ × (ℕ × ℕ) => cut k p.2.1 p.1 :=
    (cut_primrec k).comp (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst)
  have data : Primrec fun r : (ℕ × (ℕ × ℕ)) × ℕ =>
      ((Denumerable.ofNat Code r.1.1.unpair.2,
        ((r.1.2.1, Denumerable.ofNat Code r.1.1.unpair.1), (r.1.2.2, r.2))) : Code × ((ℕ × Code) × (ℕ × ℕ))) :=
    Primrec.pair (budgetCode_primrec.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (programCode_primrec.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  refine (Primrec.option_casesOn (o := fun p : ℕ × (ℕ × ℕ) => cut k p.2.1 p.1) (f := fun _ => idleLaw)
    (g := fun p m => verdictOnBudget (Denumerable.ofNat Code p.1.unpair.2)
      ((p.2.1, Denumerable.ofNat Code p.1.unpair.1), (p.2.2, m)))
    found (Primrec.const _) (verdictOnBudget_primrec.comp data).to₂).of_eq fun p => ?_
  rw [contraryLaw_eq]
  cases cut k p.2.1 p.1 <;> rfl

theorem contrary_primrec (k : ℕ) : Primrec (contrary k) := by
  have first : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  have rest : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have data : Primrec fun n : ℕ => (n.unpair.1, (n.unpair.2.unpair.1, n.unpair.2.unpair.2)) :=
    Primrec.pair first (Primrec.pair (first.comp rest) (rest.comp rest))
  refine Primrec.of_eq ((contraryLaw_primrec k).comp data) fun n => ?_
  simp only [contrary]

end Primitive

/-! ## The world -/

/-- **One fixed computable world in which every program with a computable thrifty budget fails.**  For every `k` there is a computable
list of laws such that all but `2 ^ -k` of all sequences are lawful, and yet no program settles on a
lawful sequence within a computable budget `h` of changes, if the sums of `h` over the first `m` questions
become small compared with `2 ^ m`. -/
theorem exists_contrary_world (k : ℕ) :
    ∃ L : ℕ → Pattern, Computable L ∧ coinMeasure {x | ¬ ∀ n, Allows x (L n)} ≤ (1 / 2) ^ k ∧
      ∀ (f : ℕ → ℕ → Bool) (h : ℕ → ℕ), Computable₂ f → Computable h →
        (∀ j, ∃ m, 2 ^ j * (1 + ∑ q ∈ Finset.range m, h q) ≤ 2 ^ m) → (∀ q, price f q ≤ h q) →
          ∀ v, Settles f v → ¬ ∀ n, Allows v (L n) :=
  ⟨contrary k, (contrary_primrec k).to_comp, coinMeasure_contrary_le k,
    fun _ _ hf hh thrifty cheap _ settles => contrary_defeats k hf hh thrifty cheap settles⟩

/-- **Every local test is passed.**  If the laws exclude at most `2 ^ -k` of all sequences, then any answers
to fewer than `k` questions fit a lawful sequence. -/
theorem exists_lawful_extending {L : ℕ → Pattern} {k : ℕ}
    (few : coinMeasure {x | ¬ ∀ n, Allows x (L n)} ≤ (1 / 2) ^ k) {questions : Finset ℕ}
    (local_ : questions.card < k) (answers : ℕ → Bool) :
    ∃ x, (∀ n, Allows x (L n)) ∧ ∀ q ∈ questions, x q = answers q := by
  by_contra none
  push Not at none
  have covered : Set.pi questions (fun q => {answers q}) ⊆ {x : CantorSpace | ¬ ∀ n, Allows x (L n)} := by
    intro x fits lawful
    obtain ⟨q, member, differ⟩ := none x lawful
    exact differ (fits q member)
  have size : coinMeasure (Set.pi questions fun q => {answers q}) = (1 / 2) ^ questions.card := by
    rw [coinMeasure, Measure.infinitePi_pi _ fun q _ => measurableSet_singleton _, Finset.prod_congr rfl
      fun q _ => ?_, Finset.prod_const]
    have := coinMeasure_cylinderSet 1 fun _ => answers q
    have single : cylinderSet 1 (fun _ => answers q) = Set.pi ({0} : Finset ℕ) fun _ => {answers q} := by
      ext x
      simp [cylinderSet]
    rw [single, coinMeasure, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _] at this
    simpa using this
  have : (1 / 2 : ℝ≥0∞) ^ questions.card ≤ (1 / 2) ^ k := size ▸ (measure_mono covered).trans few
  rw [one_div, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.inv_le_inv] at this
  have : (2 : ℕ) ^ k ≤ 2 ^ questions.card := by exact_mod_cast this
  exact absurd ((Nat.pow_le_pow_iff_right (by omega)).mp this) (by omega)

/-- A bounded number of changes for each question is a thrifty budget. -/
theorem constant_budget (b j : ℕ) : ∃ m, 2 ^ j * (1 + ∑ _q ∈ Finset.range m, b) ≤ 2 ^ m := by
  refine ⟨2 * (j + b + 3), ?_⟩
  have below (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have one := below b
  have two : 2 * (j + b + 3) + 1 ≤ 2 ^ (j + b + 6) := by
    have := below (j + b)
    have : 2 ^ (j + b + 6) = 2 ^ (j + b) * 64 := by rw [pow_add]; norm_num
    omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc 2 ^ j * (1 + 2 * (j + b + 3) * b)
      ≤ 2 ^ j * ((2 * (j + b + 3) + 1) * (b + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ 2 ^ j * (2 ^ (j + b + 6) * 2 ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul two one)
    _ = 2 ^ (2 * (j + b + 3)) := by rw [← pow_add, ← pow_add]; congr 1; ring

/-- **More than 99% of all sequences are lawful, any answers to any six questions fit a lawful sequence, and
no program whose changes are bounded by one number for all questions settles on a lawful sequence.** -/
theorem no_bounded_program_in_contrary_world :
    ∃ L : ℕ → Pattern, Computable L ∧ (99 / 100 : ℝ≥0∞) < coinMeasure {x | ∀ n, Allows x (L n)} ∧
      (∀ questions : Finset ℕ, questions.card ≤ 6 → ∀ answers : ℕ → Bool,
        ∃ x, (∀ n, Allows x (L n)) ∧ ∀ q ∈ questions, x q = answers q) ∧
      ∀ (f : ℕ → ℕ → Bool) (b : ℕ), Computable₂ f → (∀ q, price f q ≤ b) →
        ∀ v, Settles f v → ¬ ∀ n, Allows v (L n) := by
  obtain ⟨L, computable, few, fail⟩ := exists_contrary_world 7
  refine ⟨L, computable, ?_, fun questions small answers => exists_lawful_extending few (by omega) answers,
    fun f b hf cheap v settles => fail f (fun _ => b) hf (Computable.const b) (constant_budget b) cheap v settles⟩
  have both : 1 ≤ coinMeasure {x | ∀ n, Allows x (L n)} + coinMeasure {x | ¬ ∀ n, Allows x (L n)} := by
    rw [← measure_univ (μ := coinMeasure)]
    refine (measure_mono fun x _ => ?_).trans (measure_union_le _ _)
    exact (em (∀ n, Allows x (L n))).imp id id
  have small : coinMeasure {x | ¬ ∀ n, Allows x (L n)} < 1 / 100 := by
    refine few.trans_lt ?_
    rw [one_div, one_div, ← ENNReal.inv_pow, ENNReal.inv_lt_inv]
    norm_num
  by_contra large
  have : (1 : ℝ≥0∞) < 99 / 100 + 1 / 100 :=
    both.trans_lt (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (ENNReal.div_ne_top (by simp) (by simp))
      (not_lt.mp large)) (not_lt.mp large) small)
  rw [← ENNReal.add_div] at this
  norm_num at this
  rw [ENNReal.div_self (by simp) (by simp)] at this
  exact lt_irrefl _ this

/-- What was told is computable when the source is. -/
theorem history_computable {L : ℕ → Pattern} (hL : Computable L) : Computable fun n => history L n := by
  have step : Computable₂ fun (_ : ℕ) (p : ℕ × List Pattern) => p.2 ++ [L p.1] :=
    Computable.list_concat.comp (Computable.snd.comp Computable.snd) (hL.comp (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec Computable.id (Computable.const []) step).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history_succ, ← ih]
    rfl

/-- **A program can be right and thrifty on such a list, but not say so in advance.**  No program with a computable
thrifty budget settles on a lawful sequence; and yet one program settles on a lawful sequence while all changes
of its first `m` answers together become and stay as small as one likes compared with `2 ^ m`. -/
theorem thrifty_and_right_in_contrary_world :
    ∃ L : ℕ → Pattern, Computable L ∧
      (∀ (f : ℕ → ℕ → Bool) (h : ℕ → ℕ), Computable₂ f → Computable h →
        (∀ j, ∃ m, 2 ^ j * (1 + ∑ q ∈ Finset.range m, h q) ≤ 2 ^ m) → (∀ q, price f q ≤ h q) →
          ∀ v, Settles f v → ¬ ∀ n, Allows v (L n)) ∧
      ∃ f : ℕ → ℕ → Bool, Computable₂ f ∧ (∃ v, Settles f v ∧ ∀ n, Allows v (L n)) ∧
        ∀ j : ℕ, ∃ M, ∀ m ≥ M, ((2 ^ j : ℕ) : ℕ∞) * ∑ q ∈ Finset.range m, price f q ≤ ((2 ^ m : ℕ) : ℕ∞) := by
  obtain ⟨L, computable, few, fail⟩ := exists_contrary_world 7
  obtain ⟨x, lawful, _⟩ := exists_lawful_extending few (questions := ∅) (by simp) fun _ => true
  have soFar : SatisfiableSoFar Allows L := Satisfiable.soFar (Sat := Allows) ⟨x, lawful⟩
  obtain ⟨v, settles, all, _⟩ := patternAgent_settles soFar
  refine ⟨L, computable, fail, run patternAgent L,
    patternAgent_primrec.to_comp.comp ((history_computable computable).comp Computable.fst) Computable.snd,
    ⟨v, settles, all⟩, fun j => ?_⟩
  let K (n : ℕ) : Set (ℕ → Bool) := (id : (ℕ → Bool) → ℕ → Bool) '' possible Allows (history L n)
  have same : run patternAgent L = fun n => firstView Numbering.bool Every (K n) := by
    funext n q
    rw [run, patternAgent_eq (soFar n) q]
    unfold firstPossible
    congr
  rw [same]
  exact sum_prices_small (fun _ _ le => image_mono (possible_anti L le)) (fun n => (soFar n).image id) j

end Mettapedia.Computability.EffectivelyClosed
