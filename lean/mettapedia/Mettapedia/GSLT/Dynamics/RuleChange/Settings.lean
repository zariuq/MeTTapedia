module

public import Mettapedia.GSLT.Dynamics.RuleChange.Recheck

/-!
# A number or a wording is changed

"Ask at most ten times." Many rules have a number in them, a limit, a threshold, a time to wait, and often a change is
nothing but another number. Then one rule goes and one comes, as in every replacement. But here the two have much in
common, and more can be said: one of them can fire wherever the other can.

* **Looser**: the new rule can do all that the old one could. Then what can happen can still happen
  (`can_after_looser`). For "never" one has to look at the firings that the old rule didn't have, and only at these
  (`keeps_looser_iff`).
* **Tighter**: the new rule can do nothing that the old one couldn't. Then what never happens still doesn't, and there
  is nothing to check (`never_after_tighter`). For "in the end" one has to look at the places where the old rule could
  fire and the new one can't: does something else go on there (`goesOn_tighter_iff`)?

**A promise may have the number in it, too.** With the limit `k` a system asks at most `m` times exactly if `k ≤ m`, and
it asks `m` times in the end exactly if `m ≤ k` (`Limits.never_more_iff`, `Limits.asks_iff`). If the limit is
raised, the first promise has to be raised with it, or it is broken. No proof can do that. Somebody has to say which of
the two was meant.

## A wording

A text goes out, to a person or to a language model, and an answer comes back. No rule looks at the text. Then another
wording is no change of the rules. What it changes is which answers come, and how often. Suppose that a statement was
proved for whatever answer may come. Then the wording is a restriction, that makes only some of the steps occur:

* "never" holds for each wording (`never_of_fewer`);
* "in the end" holds for each wording, as long as always some answer comes (`eventually_of_fewer`).

*How often* the good answer comes is not in the rules, and nothing is proved about it here. This one has to measure, and
then see to it that many small losses don't add up (`Drift`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

namespace Book

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A : Set Rule} {I P : State → Prop} {r r' : Rule}
  {s : State}

/-- The theory `A` with the rule `r'` in the place of `r`. -/
def inPlace (A : Set Rule) (r r' : Rule) : Set Rule := insert r' (A \ {r})

theorem step_inPlace {t : State} (step : fires.Step (inPlace A r r') s t) : fires.Step A s t ∨ fires r' s t := by
  obtain ⟨q, rfl | old, fired⟩ := step
  · exact .inr fired
  · exact .inl ⟨q, old.1, fired⟩

/-! ## Looser -/

/-- **What can happen still can**, if the new rule can do all that the old one could. -/
theorem can_after_looser (looser : ∀ s t, fires r s t → fires r' s t) (can : fires.Can A P s) :
    fires.Can (inPlace A r r') P s := by
  obtain ⟨t, run, holds⟩ := can
  refine ⟨t, Relation.ReflTransGen.mono (fun a b step => ?_) s t run, holds⟩
  obtain ⟨q, inA, fired⟩ := step
  by_cases same : q = r
  · exact ⟨r', .inl rfl, looser a b (same ▸ fired)⟩
  · exact ⟨q, .inr ⟨inA, same⟩, fired⟩

/-- **To check for "never" are the firings that the old rule didn't have.** -/
theorem keeps_looser_iff (inA : r ∈ A) (old : fires.Keeps A I) :
    fires.Keeps (inPlace A r r') I ↔ ∀ ⦃s t⦄, fires r' s t → ¬ fires r s t → I s → I t := by
  constructor
  · exact fun keeps s t fired _ => keeps r' (.inl rfl) fired
  · rintro check q (rfl | stays) s t fired
    · by_cases before : fires r s t
      · exact old r inA before
      · exact check fired before
    · exact old q stays.1 fired

/-! ## Tighter -/

/-- **What never happens still doesn't**, if the new rule can do nothing that the old one couldn't. -/
theorem never_after_tighter (inA : r ∈ A) (tighter : ∀ s t, fires r' s t → fires r s t) (never : fires.Never A P s) :
    fires.Never (inPlace A r r') P s := fun t run =>
  never t (Relation.ReflTransGen.mono
    (fun a b step => (step_inPlace step).elim id fun fired => ⟨r, inA, tighter a b fired⟩) s t run)

/-- **To check for "in the end" are the places where the old rule could fire and the new one can't**, and no other rule
of `A` can. -/
theorem goesOn_tighter_iff (old : fires.GoesOn A I P) : fires.GoesOn (inPlace A r r') I P ↔
    ∀ ⦃s⦄, I s → ¬ P s → (∃ t, fires r s t) → (∀ t, ¬ fires.Step (A \ {r}) s t) → ∃ t, fires r' s t := by
  constructor
  · intro goes s inside missing _ alone
    obtain ⟨t, q, rfl | stays, fired⟩ := goes inside missing
    · exact ⟨t, fired⟩
    · exact (alone t ⟨q, stays, fired⟩).elim
  · intro check s inside missing
    by_cases alone : ∀ t, ¬ fires.Step (A \ {r}) s t
    · obtain ⟨t, q, inA, fired⟩ := old inside missing
      by_cases same : q = r
      · obtain ⟨t', fired'⟩ := check inside missing ⟨t, same ▸ fired⟩ alone
        exact ⟨t', r', .inl rfl, fired'⟩
      · exact (alone t ⟨q, ⟨inA, same⟩, fired⟩).elim
    · obtain ⟨t, q, stays, fired⟩ := not_forall_not.mp alone
      exact ⟨t, q, .inr stays, fired⟩

/-! ## Only some of the steps occur -/

/-- **What never happens doesn't happen either if only some of the steps occur**, here those in `R`. -/
theorem never_of_fewer {R : State → State → Prop} (fewer : ∀ a b, R a b → fires.Step A a b) (never : fires.Never A P s)
    {t : State} (run : Relation.ReflTransGen R s t) : ¬ P t :=
  never t (Relation.ReflTransGen.mono fewer s t run)

/-- **What happens in the end still does if only some of the steps occur**, as long as always one of them does. -/
theorem eventually_of_fewer {R : State → State → Prop} (fewer : ∀ a b, R a b → fires.Step A a b)
    (some : ∀ a, (∃ b, fires.Step A a b) → ∃ b, R a b) (must : fires.Eventually A P s) :
    InevitableObservation.Inevitable R P s := by
  induction must with
  | hit holds => exact .hit holds
  | progress enabled _ ih => exact .progress (some _ enabled) fun b step => ih b (fewer _ b step)

end Book

/-! ## Example: a limit -/

namespace Limits

/-- The state is how often the system has asked. With the limit `k` it may ask again if it has asked fewer times. -/
def asking : Book ℕ ℕ := fun k n m => n < k ∧ m = n + 1

theorem reach_iff {k n : ℕ} : asking.Reach {k} 0 n ↔ n ≤ k := by
  constructor
  · intro run
    refine Book.Keeps.reach (I := (· ≤ k)) ?_ run (Nat.zero_le k)
    rintro _ rfl n m ⟨less, rfl⟩ -
    exact less
  · intro le
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ih (by omega)).tail ⟨k, rfl, by omega, rfl⟩

/-- **It never asks more than `m` times exactly if the limit is at most `m`.** -/
theorem never_more_iff {k m : ℕ} : asking.Never {k} (m < ·) 0 ↔ k ≤ m := by
  constructor
  · exact fun never => not_lt.mp (never k (reach_iff.mpr le_rfl))
  · exact fun le n run => not_lt.mpr ((reach_iff.mp run).trans le)

/-- **It asks `m` times in the end exactly if the limit is at least `m`.** -/
theorem asks_iff {k m : ℕ} : asking.Eventually {k} (· = m) 0 ↔ m ≤ k := by
  constructor
  · intro must
    by_contra less
    refine Book.not_eventually_of_trap (fires := asking) (A := {k}) (P := (· = m)) (· ≤ k)
      (fun n le => by omega) (fun n le => ?_) (Nat.zero_le k) must
    by_cases last : n = k
    · refine .inl ?_
      rintro _ ⟨_, rfl, less, -⟩
      omega
    · exact .inr ⟨n + 1, ⟨k, rfl, by omega, rfl⟩, by omega⟩
  · intro le
    refine Book.eventually_of_lowers (I := (· ≤ m)) (μ := (m - ·)) ?_ (fun n inside missing => ?_) (Nat.zero_le m)
    · rintro _ rfl n _ ⟨less, rfl⟩ inside missing
      exact ⟨by omega, show m - (n + 1) < m - n by omega⟩
    · exact ⟨n + 1, k, rfl, by omega, rfl⟩

/-- A higher limit is looser, a lower one is tighter. -/
theorem looser {k k' : ℕ} (le : k ≤ k') : ∀ n m, asking k n m → asking k' n m :=
  fun _ _ fired => ⟨fired.1.trans_le le, fired.2⟩

end Limits

#print axioms Book.can_after_looser
#print axioms Book.keeps_looser_iff
#print axioms Book.never_after_tighter
#print axioms Book.goesOn_tighter_iff
#print axioms Book.eventually_of_fewer
#print axioms Limits.never_more_iff
#print axioms Limits.asks_iff

end Mettapedia.GSLT.Dynamics.RuleChange
