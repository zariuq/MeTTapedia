module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.AgentLaws
public import Mettapedia.GSLT.Causality.ResourceLayers

/-!
# `choose` that takes the first alternative it can

`choose ts` fires with one of its transforms, and with which one is open: it depends only on which transforms it lists
(`choose_perm`). An engine goes through them as they are written and takes the first one that can fire. That is one
way to choose (`first_alternative_refines`): each run is a run of the program, and nothing is stuck that could go on in
the program. Each parked process looks only at its own alternatives.

For this way the order in which the transforms are written does matter (`Controls.first_written_wins`). So a program
that should not depend on it must not have two alternatives that can fire at the same time with different results.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

open Mettapedia.GSLT
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Causality.ResourceLayers

universe u v

variable {D : Type v} {T : Type u} [DecidableEq D] [DecidableEq T]

/-- The reductions of a program, as a language. -/
abbrev reductions (rows : T → Rule (Lbl D T) → Prop) : GSLT where
  Term := Multiset (Lbl D T)
  equations := ⟨Eq, eq_equivalence⟩
  rewrites := Reduces (Fires rows)
  rewrites_resp_left := by
    rintro X X' Y same step
    exact ⟨Y, (show X = X' from same) ▸ step, rfl⟩
  rewrites_resp_right := by
    rintro X Y Y' step same
    exact (show Y = Y' from same) ▸ step

/-- The transforms that a parked process waits for, as they are written. -/
def Agent.alternatives : Agent T → List T
  | .await t => [t]
  | .whenever t => [t]
  | .choose ts => ts

/-- What a parked process fires when it finds a row. -/
def Agent.firing : Agent T → Rule (Lbl D T) → Rule (Lbl D T)
  | .whenever t, r => ⟨r.take, .agent (.whenever t) ::ₘ r.keep, r.make, r.closed⟩
  | .await t, r => linearRule (.await t) r
  | .choose ts, r => linearRule (.choose ts) r

omit [DecidableEq D] [DecidableEq T] in
/-- What a program can fire are the rows of the alternatives of its parked processes. -/
theorem fires_iff {rows : T → Rule (Lbl D T) → Prop} {ρ : Rule (Lbl D T)} :
    Fires rows ρ ↔ ∃ (a : Agent T) (n : ℕ) (r : Rule (Lbl D T)),
      (∃ t, a.alternatives[n]? = some t ∧ rows t r) ∧ ρ = a.firing r := by
  constructor
  · intro fires
    cases fires with
    | @await t r row => exact ⟨.await t, 0, r, ⟨t, rfl, row⟩, rfl⟩
    | @whenever t r row => exact ⟨.whenever t, 0, r, ⟨t, rfl, row⟩, rfl⟩
    | @choose ts t r member row =>
      obtain ⟨n, found⟩ := List.mem_iff_getElem?.mp member
      exact ⟨.choose ts, n, r, ⟨t, found, row⟩, rfl⟩
  · rintro ⟨a, n, r, ⟨t, found, row⟩, rfl⟩
    have member := List.mem_of_getElem? found
    cases a with
    | await s => exact List.mem_singleton.mp member ▸ .await row
    | whenever s => exact List.mem_singleton.mp member ▸ .whenever row
    | choose ts => exact .choose member row

/-- The occurrences of the reductions: a parked process, the place of one of its alternatives, and the row. -/
def firings (rows : T → Rule (Lbl D T) → Prop) : InteractionPresentation (reductions rows) where
  Site := Agent T × ℕ
  Event site X Y := {r : Rule (Lbl D T) // (∃ t, site.1.alternatives[site.2]? = some t ∧ rows t r) ∧
    (site.1.firing r).Enabled X ∧ Y = (site.1.firing r).result X}
  sound := fun {site _ _} e => ⟨_, fires_iff.mpr ⟨site.1, site.2, e.1, e.2.1, rfl⟩, e.2.2⟩

theorem firings_complete (rows : T → Rule (Lbl D T) → Prop) : (firings rows).Complete := by
  rintro X Y ⟨ρ, fires, enabled, result⟩
  obtain ⟨a, n, r, row, rfl⟩ := fires_iff.mp fires
  exact ⟨⟨(a, n), ⟨r, row, enabled, result⟩⟩⟩

/-- **Each parked process takes the first of its alternatives that can fire**, as they are written. -/
def firstAlternative (rows : T → Rule (Lbl D T) → Prop) : GSLT.StepFilter (reductions rows) :=
  foremost (P := firings rows) (fun o => o.site.1) fun o => o.site.2

/-- **To take the first alternative is one way to choose.** Each run is a run of the program, and it is stuck only where
the program is. -/
theorem first_alternative_refines (rows : T → Rule (Lbl D T) → Prop) :
    (∀ {X Y : Multiset (Lbl D T)}, ((reductions rows).restrict (firstAlternative rows)).MultiStep X Y →
        (reductions rows).MultiStep X Y) ∧
      ∀ X : Multiset (Lbl D T), ((reductions rows).restrict (firstAlternative rows)).IsNormalForm X ↔
        (reductions rows).IsNormalForm X :=
  ⟨fun run => foremost_run _ _ run, foremost_sameNormalForms _ _ (firings_complete rows)⟩

namespace Controls

open MData

/-- Both transforms take the message. The one makes an output for it, and the other one a mark. -/
def answer (t : Bool) : Rule L := ⟨{.data m}, 0, {.data (if t then out else seen)}, fun _ => false⟩

/-- One message, and somebody who waits with both transforms. -/
def waiting : Multiset L := {.agent (.choose [true, false]), .data m}

theorem both_can_fire (t : Bool) : (linearRule (.choose [true, false]) (answer t)).Enabled waiting ∧
    {.data (if t then out else seen)} = (linearRule (.choose [true, false]) (answer t)).result waiting := by
  cases t <;> exact ⟨⟨by decide, by decide⟩, by decide⟩

/-- **The first one written wins.** Both alternatives can fire. The program can take the second one, but who takes the
first one that can fire never does. -/
theorem first_written_wins :
    Reduces (Fires fun t r => r = answer t) waiting {.data seen} ∧
      (firstAlternative fun t r => r = answer t).keep waiting {.data out} ∧
      ¬ (firstAlternative fun t r => r = answer t).keep waiting {.data seen} := by
  have fires (n : ℕ) (t : Bool) (found : [true, false][n]? = some t) :
      (firings fun t r => r = answer t).Event (.choose [true, false], n) waiting
        {.data (if t then out else seen)} :=
    ⟨answer t, ⟨t, found, rfl⟩, both_can_fire t⟩
  refine ⟨(firings _).sound (fires 1 false rfl),
    ⟨_, _, ⟨(.choose [true, false], 0), fires 0 true rfl⟩, rfl, rfl, fun _ _ _ => Nat.zero_le _⟩, ?_⟩
  rintro ⟨X, Y, ⟨⟨a, n⟩, ⟨r, ⟨t, found, row⟩, ⟨there, _⟩, result⟩⟩, starts, ends, least⟩
  obtain rfl : waiting = X := starts
  obtain rfl : Y = _ := ends
  obtain rfl : r = answer t := row
  have which : a = .choose [true, false] := by
    have member : Lbl.agent a ∈ waiting :=
      Multiset.mem_of_le there (by cases a <;> simp [Agent.firing, linearRule, Rule.redex])
    simpa [waiting] using member
  subst which
  have first : n = 0 := Nat.le_zero.mp (least ⟨(.choose [true, false], 0), fires 0 true rfl⟩ rfl rfl)
  subst first
  obtain rfl : true = t := by simpa [Agent.alternatives] using found
  exact absurd result (by decide)

end Controls

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents
