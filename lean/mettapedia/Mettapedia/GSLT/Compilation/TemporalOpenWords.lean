module

public import Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts
public import Mettapedia.Logic.StreamPrefix

/-! # Good and bad prefixes of unrestricted infinite words

The full graph on a finite alphabet admits every next letter. Observing
one concrete letter per tick gives the usual open-word monitor, including
the empty observation before the first letter.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.TemporalOpenWords
open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation.GeneralizedBuchi (Fits)

variable {A P : Type}

export Mettapedia.Logic.StreamPrefix (Completes)

/-- Each letter is observed exactly at its tick. -/
def tests [DecidableEq A] (word : List A) : List (A → Bool) :=
  word.map fun a x => decide (x = a)

theorem fits_iff [DecidableEq A] (word : List A) (s : Nat → A) :
    Fits (tests word) s ↔ Completes word s := by
  induction word generalizing s with
  | nil => simp [tests,Fits,Completes]
  | cons a rest ih =>
    change (decide (s 0 = a) = true ∧ Fits (tests rest) (fun t => s (t+1))) ↔ _
    rw [decide_eq_true_eq,ih]
    constructor
    · rintro ⟨head,tail⟩ (_ | i) hi
      · exact head
      · exact tail i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp),fun i hi => h (i+1) (by simpa using hi)⟩

section Checker
variable [Fintype A] [DecidableEq A] [DecidableEq P]

def monitor (read : A → P → Bool) (word : List A) (f : Formula P) : Option PrefixVerdicts.Verdict :=
  TemporalPrefixVerdicts.verdict (fun _ => Finset.univ) Finset.univ read (tests word) f

private theorem possible (read : A → P → Bool) (word : List A) (f : Formula P) :
    TemporalPrefixVerdicts.mayAfter (fun _ => Finset.univ) Finset.univ read (tests word) f = true ↔
      ∃ s, Completes word s ∧ Holds read s f 0 := by
  rw [TemporalPrefixVerdicts.mayAfter_iff]
  simp [TemporalPrefixVerdicts.Compatible,fits_iff]

theorem monitor_exact (read : A → P → Bool) (word : List A) (f : Formula P) :
    monitor read word f = PrefixVerdicts.verdict Completes (fun s => Holds read s f 0) word :=
  PrefixVerdicts.fromPossibilities_exact _ _ _ _ _ (possible read word f) (possible read word (.neg f))

end Checker

/-- Fill an unobserved suffix with a fixed letter. -/
private def fill (word : List A) (a : A) (n : Nat) := word[n]?.getD a

private theorem fill_agrees (word : List A) (a : A) : Completes word (fill word a) := by
  intro i hi
  simp [fill,List.getElem?_eq_getElem hi]

private theorem fill_after (word : List A) (a : A) {n : Nat} (past : word.length ≤ n) :
    fill word a n = a := by simp [fill,List.getElem?_eq_none past]

theorem possible_iff_nonempty [Fintype A] [DecidableEq A] [DecidableEq P]
    (read : A → P → Bool) (word : List A) (f : Formula P) : monitor read word f ≠ none ↔ Nonempty A := by
  classical
  rw [monitor_exact]
  change ¬ (_ = none) ↔ _
  rw [PrefixVerdicts.impossible_iff,not_not]
  exact ⟨fun ⟨s,_⟩ => ⟨s 0⟩,fun ⟨a⟩ => ⟨_,fill_agrees word a⟩⟩

/-- A verdict settled by the observations persists under every extension. -/
theorem definitive_persists [Fintype A] [DecidableEq A] [DecidableEq P] [Nonempty A]
    (read : A → P → Bool) (word more : List A) (f : Formula P) {v : PrefixVerdicts.Verdict}
    (settled : v ≠ .pending) (observed : monitor read word f = some v) :
    monitor read (word ++ more) f = some v := by
  rw [monitor_exact] at observed ⊢
  apply PrefixVerdicts.definitive_stable _ ⟨_,fill_agrees _ (Classical.choice ‹Nonempty A›)⟩ settled observed
  intro s later i hi
  exact (later i (by simp; omega)).trans (List.getElem_append_left (bs := more) hi)

namespace Controls

def letter (a : Bool) (_ : Unit) := a
def p : Formula Unit := .atom ()

private theorem seen {s : Nat → Bool} {word : List Bool} (agree : Completes word s)
    {b : Bool} (member : b ∈ word) : ∃ n, s n = b := by
  obtain ⟨n,hn,letterEq⟩ := List.mem_iff_getElem.mp member
  exact ⟨n,(agree n hn).trans letterEq⟩

private theorem constant_when_absent (word : List Bool) (a : Bool) (absent : (!a) ∉ word) :
    Completes word (fun _ => a) := by
  intro i hi
  have member := List.getElem_mem (l := word) (n := i) hi
  cases a <;> cases h : word[i] <;> simp_all

/-- Infinitely many true letters cannot be settled at any finite word,
even after an arbitrarily long run of either letter. -/
theorem always_eventually_pending (word : List Bool) :
    monitor letter word (.always (.eventually p)) = some .pending := by
  rw [monitor_exact,PrefixVerdicts.verdict_pending_iff]
  constructor
  · refine ⟨fill word true,fill_agrees word true,(always_iff ..).mpr ?_⟩
    intro t
    exact (eventually_iff ..).mpr ⟨word.length,fill_after _ _ (by omega)⟩
  · refine ⟨fill word false,fill_agrees word false,?_⟩
    intro recurrent
    obtain ⟨d,hit⟩ := (eventually_iff ..).mp ((always_iff ..).mp recurrent word.length)
    change fill word false (0+word.length+d) = true at hit
    rw [fill_after _ _ (by omega)] at hit
    contradiction

theorem eventually_verdict (word : List Bool) :
    monitor letter word (.eventually p) = some (if true ∈ word then .yes else .pending) := by
  rw [monitor_exact]
  by_cases observed : true ∈ word
  · rw [ite_eq_left observed,PrefixVerdicts.verdict_yes_iff ⟨_,fill_agrees word true⟩]
    intro s agree
    obtain ⟨n,hit⟩ := seen agree observed
    exact (eventually_iff ..).mpr ⟨n,by simpa [p,Holds,letter] using hit⟩
  · rw [ite_eq_right observed,PrefixVerdicts.verdict_pending_iff]
    refine ⟨⟨_,fill_agrees word true,(eventually_iff ..).mpr ⟨word.length,fill_after _ _ (by omega)⟩⟩,
      ⟨fun _ => false,constant_when_absent word false observed,?_⟩⟩
    simp [p,Holds,letter]

theorem always_verdict (word : List Bool) :
    monitor letter word (.always p) = some (if false ∈ word then .no else .pending) := by
  rw [monitor_exact]
  by_cases observed : false ∈ word
  · rw [ite_eq_left observed,PrefixVerdicts.verdict_no_iff ⟨_,fill_agrees word false⟩]
    intro s agree property
    obtain ⟨n,miss⟩ := seen agree observed
    have hit : s n = true := by simpa [p,Holds,letter] using (always_iff ..).mp property n
    simp [miss] at hit
  · rw [ite_eq_right observed,PrefixVerdicts.verdict_pending_iff]
    refine ⟨⟨fun _ => true,constant_when_absent word true observed,(always_iff ..).mpr (fun _ => rfl)⟩,
      ⟨_,fill_agrees word false,?_⟩⟩
    intro property
    have hit : fill word false word.length = true := by
      simpa [p,Holds,letter] using (always_iff ..).mp property word.length
    simp [fill_after] at hit

end Controls
end Mettapedia.GSLT.Compilation.TemporalOpenWords
