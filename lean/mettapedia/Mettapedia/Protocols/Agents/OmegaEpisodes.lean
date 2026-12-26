module

public import Mathlib.Tactic

/-!
# Omega's episodic recall: the history around a time

A model of `around_time` in upstream Omega's `src/helper.py` (88c84bee21),
which answers an agent's `(episodes time)` query from its history file. Some
lines of the history carry a timestamp. The scan keeps the first line whose
timestamp is nearest the requested time, and the answer is the window of
lines within `k` of it.

Proved here:
* the chosen line carries a timestamp nearest the requested time, and every
  earlier timestamped line is strictly farther, so on a tie the first line wins;
* a line is chosen exactly when some line carries a timestamp;
* for `k ≥ 0` the window holds the chosen line and at most `2k + 1` lines, all
  within the history.

Boundaries: times are integers (seconds since a fixed day); which lines carry
a timestamp, the parsing of times and the rendering of the window are outside
the model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Protocols.Agents.OmegaEpisodes

/-- Distance in seconds from the requested time. -/
def dist (target t : ℤ) : ℕ := (t - target).natAbs

/-- The scan from line `i` on, carrying the first nearest timestamped line seen so
far with its distance. -/
def scan (target : ℤ) : ℕ → Option (ℕ × ℕ) → List (Option ℤ) → Option (ℕ × ℕ)
  | _, best, [] => best
  | i, best, none :: rest => scan target (i + 1) best rest
  | i, none, some t :: rest => scan target (i + 1) (some (i, dist target t)) rest
  | i, some (j, e), some t :: rest =>
    if dist target t < e then scan target (i + 1) (some (i, dist target t)) rest
    else scan target (i + 1) (some (j, e)) rest

/-- The chosen line of a history whose lines carry the given timestamps. -/
def closest (target : ℤ) (stamps : List (Option ℤ)) : Option ℕ :=
  (scan target 0 none stamps).map Prod.fst

/-- What a scan state says about the lines before position `n`: no timestamp
there when it is empty, otherwise a first nearest timestamped line. -/
def Summarizes (target : ℤ) (stamps : List (Option ℤ)) (n : ℕ) :
    Option (ℕ × ℕ) → Prop
  | none => ∀ i < n, ∀ t, stamps[i]? ≠ some (some t)
  | some (j, e) => j < n ∧ (∃ t, stamps[j]? = some (some t) ∧ dist target t = e) ∧
      (∀ i < n, ∀ t, stamps[i]? = some (some t) → e ≤ dist target t) ∧
      (∀ i < j, ∀ t, stamps[i]? = some (some t) → e < dist target t)

/-- The scan keeps the summary true as it moves past each line. -/
theorem scan_summarizes (target : ℤ) (stamps : List (Option ℤ)) :
    ∀ (rest : List (Option ℤ)) (i : ℕ) (best : Option (ℕ × ℕ)),
      stamps = stamps.take i ++ rest → i ≤ stamps.length →
      Summarizes target stamps i best →
      Summarizes target stamps stamps.length (scan target i best rest) := by
  intro rest
  induction rest with
  | nil =>
    intro i best hsplit hi hsum
    have hlen : i = stamps.length := by
      have := congrArg List.length hsplit
      simp [List.length_take] at this
      omega
    subst hlen
    simpa [scan] using hsum
  | cons x rest ih =>
    intro i best hsplit hi hsum
    have hlen : stamps.length = i + 1 + rest.length := by
      have := congrArg List.length hsplit
      simp [List.length_take, Nat.min_eq_left hi] at this
      omega
    have hx : stamps[i]? = some x := by
      rw [hsplit]
      simp [List.length_take, Nat.min_eq_left hi]
    have hsplit' : stamps = stamps.take (i + 1) ++ rest := by
      have h1 : stamps.take (i + 1) = stamps.take i ++ [x] := by
        rw [List.take_add_one, hx]
        simp
      rw [h1, List.append_assoc]
      exact hsplit
    have hi' : i + 1 ≤ stamps.length := by omega
    -- Lines before `i + 1` are lines before `i`, or line `i` itself.
    have before : ∀ k < i + 1, k < i ∨ k = i := fun k hk => by omega
    cases x with
    | none =>
      apply ih (i + 1) best hsplit' hi'
      cases best with
      | none =>
        intro k hk t hkt
        rcases before k hk with h | h
        · exact hsum k h t hkt
        · subst h; rw [hx] at hkt; simp at hkt
      | some p =>
        obtain ⟨j, e⟩ := p
        obtain ⟨hj, hw, hle, hlt⟩ := hsum
        refine ⟨by omega, hw, ?_, hlt⟩
        intro k hk t hkt
        rcases before k hk with h | h
        · exact hle k h t hkt
        · subst h; rw [hx] at hkt; simp at hkt
    | some t =>
      cases best with
      | none =>
        apply ih (i + 1) _ hsplit' hi'
        refine ⟨by omega, ⟨t, hx, rfl⟩, ?_, ?_⟩
        · intro k hk t' hkt
          rcases before k hk with h | h
          · exact absurd hkt (hsum k h t')
          · subst h; rw [hx] at hkt; simp at hkt; subst hkt; exact le_refl _
        · intro k hk t' hkt
          exact absurd hkt (hsum k hk t')
      | some p =>
        obtain ⟨j, e⟩ := p
        obtain ⟨hj, hw, hle, hlt⟩ := hsum
        simp only [scan]
        split_ifs with hd
        · apply ih (i + 1) _ hsplit' hi'
          refine ⟨by omega, ⟨t, hx, rfl⟩, ?_, ?_⟩
          · intro k hk t' hkt
            rcases before k hk with h | h
            · exact le_of_lt (lt_of_lt_of_le hd (hle k h t' hkt))
            · subst h; rw [hx] at hkt; simp at hkt; subst hkt; exact le_refl _
          · intro k hk t' hkt
            exact lt_of_lt_of_le hd (hle k hk t' hkt)
        · apply ih (i + 1) _ hsplit' hi'
          refine ⟨by omega, hw, ?_, hlt⟩
          intro k hk t' hkt
          rcases before k hk with h | h
          · exact hle k h t' hkt
          · subst h; rw [hx] at hkt; simp at hkt; subst hkt; omega

theorem scan_whole (target : ℤ) (stamps : List (Option ℤ)) :
    Summarizes target stamps stamps.length (scan target 0 none stamps) :=
  scan_summarizes target stamps stamps 0 none (by simp) (Nat.zero_le _)
    (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- **The first nearest line is chosen**: the chosen line carries a timestamp,
no timestamp is nearer, and every earlier timestamped line is strictly farther. -/
theorem closest_spec (target : ℤ) (stamps : List (Option ℤ)) (j : ℕ)
    (h : closest target stamps = some j) :
    ∃ t, stamps[j]? = some (some t) ∧
      (∀ (i : ℕ) (t' : ℤ), stamps[i]? = some (some t') → dist target t ≤ dist target t') ∧
      (∀ i < j, ∀ t' : ℤ, stamps[i]? = some (some t') → dist target t < dist target t') := by
  unfold closest at h
  have hs := scan_whole target stamps
  cases hsc : scan target 0 none stamps with
  | none => rw [hsc] at h; simp at h
  | some p =>
    obtain ⟨j', e⟩ := p
    rw [hsc] at h hs
    simp at h
    subst h
    obtain ⟨_, ⟨t, ht, hte⟩, hle, hlt⟩ := hs
    refine ⟨t, ht, ?_, ?_⟩
    · intro i t' hit
      have hi : i < stamps.length := by
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hit
        simp at hit
      rw [hte]; exact hle i hi t' hit
    · intro i hi t' hit
      rw [hte]; exact hlt i hi t' hit

/-- **A line is chosen exactly when some line carries a timestamp.** -/
theorem closest_eq_none_iff (target : ℤ) (stamps : List (Option ℤ)) :
    closest target stamps = none ↔ ∀ x ∈ stamps, x = none := by
  have hs := scan_whole target stamps
  unfold closest
  constructor
  · intro h x hx
    cases hsc : scan target 0 none stamps with
    | some p => rw [hsc] at h; simp at h
    | none =>
      rw [hsc] at hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      cases hxi : stamps[i] with
      | none => rfl
      | some t => exact absurd (by simp [List.getElem?_eq_getElem hi, hxi]) (hs i hi t)
  · intro h
    cases hsc : scan target 0 none stamps with
    | none => rfl
    | some p =>
      obtain ⟨j, e⟩ := p
      rw [hsc] at hs
      obtain ⟨hj, ⟨t, ht, _⟩, _, _⟩ := hs
      have := h _ (List.mem_of_getElem? ht)
      simp at this

/-- The window `[max 0 (b - k), min n (b + k + 1))` around line `b` of `n`. -/
def window (n b k : ℕ) : ℕ × ℕ := (b - k, min n (b + k + 1))

/-- **The window holds the chosen line, lies in the history, and has at most
`2k + 1` lines.** -/
theorem window_spec (n b k : ℕ) (hb : b < n) :
    (window n b k).1 ≤ b ∧ b < (window n b k).2 ∧ (window n b k).2 ≤ n ∧
      (window n b k).2 - (window n b k).1 ≤ 2 * k + 1 := by
  simp only [window]
  refine ⟨Nat.sub_le b k, ?_, Nat.min_le_left _ _, ?_⟩
  · exact lt_min hb (by omega)
  · have := Nat.min_le_right n (b + k + 1)
    omega

end Mettapedia.Protocols.Agents.OmegaEpisodes
