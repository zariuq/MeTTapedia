module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Basic
public import Mettapedia.Logic.Supervaluation

/-!
# Saying only what is shown

An agent may leave questions undecided; its answers then lie in `Option (A q)`.  Two ways to use this freedom
are very different.

* **Say only what is shown.**  Answer a question exactly when all worlds that are still possible agree on it.
  For each question this is the exact policy of `Logic.Supervaluation`.  Nothing that was said has to be taken
  back: every answer changes at most once, from undecided to what is shown (`exists_agent_shown`).  Questions
  that the laws leave open stay undecided for ever.
* **Wait, and decide some day.**  This gains nothing against a source that waits as well:
  `Opponents.exists_patient_opponent`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic (Supervaluation.Exact Supervaluation.exists_exact)

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

/-- **One change for each question is enough for whoever says only what is shown.**  One agent, on every
source that is satisfiable so far, changes each answer at most once, and in the end answers `y` to question
`q` exactly when finitely many laws show that `y` is the answer. -/
theorem exists_agent_shown (Sat : World → Law → Prop) (ask : World → ∀ q, A q) :
    ∃ agent : Agent Law fun q => Option (A q), ∀ L : ℕ → Law, SatisfiableSoFar Sat L →
      (∀ q, price (run agent L) q ≤ 1) ∧
      ∃ v, Settles (run agent L) v ∧
        ∀ q y, v q = some y ↔ ∃ n, ∀ w ∈ possible Sat (history L n), ask w q = y := by
  choose policy exact using fun q => Supervaluation.exists_exact
    (admits := fun (laws : List Law) (w : World) => w ∈ possible Sat laws) (answer := fun w => ask w q)
  refine ⟨fun laws q => policy q laws, fun L soFar => ?_⟩
  let r (n q : ℕ) : Option (A q) := policy q (history L n)
  have shows (n q : ℕ) (y : A q) : r n q = some y ↔ ∀ w ∈ possible Sat (history L n), ask w q = y :=
    (exact q (history L n) (soFar n) y).trans Supervaluation.settles_iff
  have stays {n m q : ℕ} {y : A q} (le : n ≤ m) (said : r n q = some y) : r m q = some y :=
    (exact q).stable (fun _ member => possible_anti L le member) (soFar m) said
  have silent {n q : ℕ} (changed : r (n + 1) q ≠ r n q) : r n q = none ∧ ∃ y, r (n + 1) q = some y := by
    cases before : r n q with
    | some y => exact absurd ((stays (Nat.le_succ n) before).trans before.symm) changed
    | none => exact ⟨rfl, Option.ne_none_iff_exists'.mp fun none => changed (none.trans before.symm)⟩
  have cheap (q : ℕ) : price r q ≤ 1 := by
    refine Set.encard_le_one_iff.mpr fun n m changed changed' => ?_
    have apart {n m : ℕ} (changed : r (n + 1) q ≠ r n q) (changed' : r (m + 1) q ≠ r m q) : ¬ n < m := by
      intro less
      obtain ⟨y, said⟩ := (silent changed).2
      have := stays (Nat.succ_le_of_lt less) said
      rw [(silent changed').1] at this
      exact absurd this (by simp)
    exact le_antisymm (not_lt.mp (apart changed' changed)) (not_lt.mp (apart changed changed'))
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top fun q => ne_top_of_le_ne_top (by simp) (cheap q)
  refine ⟨cheap, v, settles, fun q y => ⟨fun final => ?_, fun ⟨n, shown⟩ => ?_⟩⟩
  · obtain ⟨n, same⟩ := (settles q).exists
    exact ⟨n, (shows n q y).mp (same.trans final)⟩
  · obtain ⟨m, same, late⟩ := ((settles q).and (eventually_ge_atTop n)).exists
    exact same.symm.trans (stays late ((shows n q y).mpr shown))

end Mettapedia.Logic.WorldModel.DefiniteViews
