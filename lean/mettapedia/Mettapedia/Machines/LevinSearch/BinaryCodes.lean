module

public import Mettapedia.Machines.LevinSearch

/-!
# Levin search over binary descriptions

A decoder and a decidable check determine a family of searchers.
Certificates, term assignments and derivations can use different
decoders with the same allocation of work.

- **Codes** (`codesUpTo`): a bit string `s` has description length `2|s| + 2`. There are `2^n` strings
  of length `n`, so the lengths satisfy Kraft's inequality (`codes_kraft`).
- **Explanations** (`explanations`, `explain`): a decoder from bit strings to candidates, a declared cost
  of checking a candidate, and the check. Every answer is a checked candidate. If some code of length `ℓ`
  decodes to a candidate that checks at cost `t`, the search finds a checked candidate within the first
  `ℓ + ⌈log₂ t⌉ + 1` rounds, after total work at most `4 · 2^ℓ · t` (`explain_finds`): it minimizes
  Levin's `ℓ + log t`.
- **Graded unknowns** (`exhausted_bound`): when `r` rounds find nothing, every checked candidate has
  `ℓ + ⌈log₂ t⌉ + 1 > r`. The question stays open with a proved lower bound on the complexity of any
  explanation, and more rounds raise it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.LevinSearch

/-! ## Codes -/

namespace Codes

/-- All bit strings of a length. -/
def bitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | length + 1 => (bitStrings length).flatMap fun rest => [false :: rest, true :: rest]

theorem mem_bitStrings : ∀ {length : ℕ} {bits : List Bool}, bits ∈ bitStrings length ↔ bits.length = length
  | 0, bits => by cases bits <;> simp [bitStrings]
  | _ + 1, [] => by simp [bitStrings]
  | length + 1, first :: rest => by
    simp only [bitStrings, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.length_cons,
      Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨rest', member, same | same⟩ <;>
        · simp only [List.cons.injEq] at same
          obtain ⟨-, rfl⟩ := same
          exact mem_bitStrings.mp member
    · intro length'
      refine ⟨rest, mem_bitStrings.mpr length', ?_⟩
      cases first <;> simp

theorem length_bitStrings : ∀ length, (bitStrings length).length = 2 ^ length
  | 0 => rfl
  | length + 1 => by
    simp only [bitStrings, List.length_flatMap, List.length_cons]
    rw [List.map_const', List.sum_replicate, length_bitStrings length, pow_succ]
    simp [mul_comm]

/-- **The description length of a code.** -/
def codeLength (bits : List Bool) : ℕ := 2 * bits.length + 2

/-- The codes of description length at most a bound. -/
def codesUpTo (bound : ℕ) : List (List Bool) :=
  (List.range (bound + 1)).flatMap fun length => if 2 * length + 2 ≤ bound then bitStrings length else []

theorem mem_codesUpTo (bound : ℕ) (bits : List Bool) : bits ∈ codesUpTo bound ↔ codeLength bits ≤ bound := by
  simp only [codesUpTo, codeLength, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨length, -, member⟩
    split at member
    · rw [mem_bitStrings.mp member]
      assumption
    · cases member
  · intro bounded
    exact ⟨bits.length, by omega, by rw [ite_eq_left bounded]; exact mem_bitStrings.mpr rfl⟩

/-- The geometric sum of powers of two. -/
theorem geometric : ∀ top : ℕ, ((List.range (top + 1)).map fun index => 2 ^ (top - index)).sum + 1 = 2 ^ (top + 1)
  | 0 => rfl
  | top + 1 => by
    have shifted : ((List.range (top + 1)).map fun index => 2 ^ (top + 1 - index)) =
        (List.range (top + 1)).map fun index => 2 * 2 ^ (top - index) := by
      apply List.map_congr_left
      intro index member
      rw [List.mem_range] at member
      rw [show top + 1 - index = (top - index) + 1 by omega, pow_succ, mul_comm]
    rw [List.range_succ, List.map_append, List.sum_append, shifted, List.sum_map_mul_left]
    have previous := geometric top
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_self, pow_zero]
    rw [pow_succ]
    omega

theorem sum_map_flatMap {α β : Type} (f : α → List β) (g : β → ℕ) :
    ∀ list : List α, ((list.flatMap f).map g).sum = (list.map fun entry => ((f entry).map g).sum).sum
  | [] => rfl
  | entry :: list => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_map_flatMap f g list]

/-- **Kraft's inequality for the codes.** -/
theorem codes_kraft (bound : ℕ) :
    ((codesUpTo bound).map fun bits => 2 ^ (bound - codeLength bits)).sum ≤ 2 ^ bound := by
  have perLength : ∀ length, ((if 2 * length + 2 ≤ bound then bitStrings length else []).map
      fun bits => 2 ^ (bound - codeLength bits)).sum =
        if 2 * length + 2 ≤ bound then 2 ^ (bound - 2 - length) else 0 := by
    intro length
    split
    · rename_i fits
      have same : ((bitStrings length).map fun bits => 2 ^ (bound - codeLength bits)) =
          (bitStrings length).map fun _ => 2 ^ (bound - 2 * length - 2) := by
        apply List.map_congr_left
        intro bits member
        rw [codeLength, mem_bitStrings.mp member]
        exact congrArg (2 ^ ·) (by omega)
      rw [same, List.map_const', List.sum_replicate, length_bitStrings, smul_eq_mul, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    · rfl
  rw [codesUpTo, sum_map_flatMap]
  simp only [perLength]
  by_cases small : bound < 2
  · have zero : ∀ length ∈ List.range (bound + 1),
        (if 2 * length + 2 ≤ bound then 2 ^ (bound - 2 - length) else 0) = 0 := by
      intro length _
      rw [ite_eq_right (by omega)]
    rw [List.map_congr_left zero, List.map_const', List.sum_replicate, smul_zero]
    exact Nat.zero_le _
  · obtain ⟨top, rfl⟩ : ∃ top, bound = top + 2 := ⟨bound - 2, by omega⟩
    have termwise : ∀ length ∈ List.range (top + 2 + 1),
        (if 2 * length + 2 ≤ top + 2 then 2 ^ (top + 2 - 2 - length) else 0) ≤
          if length ≤ top then 2 ^ (top - length) else 0 := by
      intro length _
      split
      · rw [ite_eq_left (by omega)]
        exact le_of_eq (congrArg (2 ^ ·) (by omega))
      · exact Nat.zero_le _
    calc ((List.range (top + 2 + 1)).map fun length =>
          if 2 * length + 2 ≤ top + 2 then 2 ^ (top + 2 - 2 - length) else 0).sum
        ≤ ((List.range (top + 2 + 1)).map fun length => if length ≤ top then 2 ^ (top - length) else 0).sum :=
          List.sum_le_sum termwise
      _ = ((List.range (top + 1)).map fun length => 2 ^ (top - length)).sum := by
          rw [show top + 2 + 1 = (top + 1) + 2 by omega, List.range_add, List.map_append, List.sum_append]
          have tail : ∀ entry ∈ (List.range 2).map (top + 1 + ·),
              (if entry ≤ top then 2 ^ (top - entry) else 0) = 0 := by
            intro entry member
            simp only [List.mem_map, List.mem_range] at member
            obtain ⟨offset, -, rfl⟩ := member
            rw [ite_eq_right (by omega)]
          rw [List.map_congr_left tail, List.map_const', List.sum_replicate, smul_zero, add_zero]
          apply congrArg List.sum
          apply List.map_congr_left
          intro length member
          rw [List.mem_range] at member
          rw [ite_eq_left (by omega)]
      _ ≤ 2 ^ (top + 2) := by
          have := geometric top
          have growth : 2 ^ (top + 1) ≤ 2 ^ (top + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega

end Codes

/-! ## Levin search over explanations -/

section Explanations

open Codes

variable {Candidate : Type} (decode : List Bool → Option Candidate) (cost : Candidate → ℕ) (check : Candidate → Bool)

/-- What a code's searcher has found after some work: its candidate, once the work covers the
candidate's cost and the candidate checks. -/
def probe (bits : List Bool) (work : ℕ) : Option {candidate // check candidate = true} :=
  match decode bits with
  | some candidate =>
    if checked : check candidate = true then
      if cost candidate ≤ work then some ⟨candidate, checked⟩ else none
    else none
  | none => none

/-- The searcher of one code. -/
def codeSearcher (bits : List Bool) : Searcher {candidate // check candidate = true} where
  result := probe decode cost check bits
  persistent work answer found := by
    unfold probe at found ⊢
    cases decoded : decode bits with
    | none => simp [decoded] at found
    | some candidate =>
      simp only [decoded] at found ⊢
      by_cases checked : check candidate = true
      · rw [dite_eq_left checked] at found ⊢
        by_cases affordable : cost candidate ≤ work
        · rw [ite_eq_left affordable] at found
          rw [ite_eq_left (by omega)]
          exact found
        · rw [ite_eq_right affordable] at found
          cases found
      · rw [dite_eq_right checked] at found
        cases found

/-- **The portfolio of explanations**: every code, with its description length. -/
def explanations : Family (List Bool) {candidate // check candidate = true} where
  length := codeLength
  searcher := codeSearcher decode cost check
  upTo := codesUpTo
  upTo_exact := mem_codesUpTo
  kraft := codes_kraft

/-- **Levin search for an explanation**, for some rounds. -/
def explain (rounds : ℕ) : Option {candidate // check candidate = true} :=
  (explanations decode cost check).search rounds

theorem explain_mono : ∀ {rounds more : ℕ}, rounds ≤ more → (explain decode cost check rounds).isSome →
    (explain decode cost check more).isSome := by
  intro rounds more le found
  induction le with
  | refl => exact found
  | step _ previous =>
    unfold explain at previous ⊢
    rw [Family.search]
    cases earlier : (explanations decode cost check).search _ with
    | none => rw [earlier] at previous; cases previous
    | some answer => rfl

/-- **Levin's bound for explanations.** If a code decodes to a candidate that checks at cost `t`, the
search finds a checked candidate within `ℓ + ⌈log₂ t⌉ + 1` rounds, after total work at most
`4 · 2^ℓ · max t 1`. -/
theorem explain_finds {bits : List Bool} {candidate : Candidate} (decoded : decode bits = some candidate)
    (checked : check candidate = true) :
    (explain decode cost check (codeLength bits + Nat.clog 2 (cost candidate) + 1)).isSome ∧
      (explanations decode cost check).cost (codeLength bits + Nat.clog 2 (cost candidate) + 1) ≤
        4 * 2 ^ codeLength bits * max (cost candidate) 1 := by
  have found : (codeSearcher decode cost check bits).result (cost candidate) = some ⟨candidate, checked⟩ := by
    simp only [codeSearcher, probe, decoded, checked, dite_true, le_refl, ite_true]
  exact (explanations decode cost check).search_finds found

/-- **A graded unknown**: when `rounds` rounds find nothing, every checked candidate has
`ℓ + ⌈log₂ t⌉ + 1 > rounds`. -/
theorem exhausted_bound {rounds : ℕ} (nothing : explain decode cost check rounds = none) {bits : List Bool}
    {candidate : Candidate} (decoded : decode bits = some candidate) (checked : check candidate = true) :
    rounds < codeLength bits + Nat.clog 2 (cost candidate) + 1 := by
  by_contra enough
  have found := explain_mono decode cost check (more := rounds) (by omega)
    (explain_finds decode cost check decoded checked).1
  rw [nothing] at found
  cases found

end Explanations

end Mettapedia.Machines.LevinSearch
