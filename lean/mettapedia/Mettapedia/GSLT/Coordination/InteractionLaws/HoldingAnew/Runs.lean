module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.EqualThings
public import Mettapedia.GSLT.Coordination.InteractionLaws.ConstraintHandlingRules
public import Mettapedia.Languages.CHR.StoreOccurrences

/-!
# In the runs of two systems

The laws on what ends a choice are about journals. Each run of a system whose steps are the firings of their rules on
the bag has one (`exists_journal`), so they hold there.

* **A `whenever`** fires with a row once each time that this holds and is looked at, if it keeps of its firings whether
  an atom has come since then that the row excludes (`waiting_journal`, `whenever_by_what_came`).
* **Constraint Handling Rules**, refined semantics: each constraint that is told gets a new identity, so no numbers are
  needed (`constraint_journal`). No rule there excludes anything, and a history from which nothing is removed is enough
  (`constraints_fire_once`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory (Ever)

universe u v

/-! ## A `whenever` in a store of waiting rules -/

section Whenever

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

variable {D : Type v} {T : Type u} [DecidableEq D] [DecidableEq T] {rows : T → Rule (Lbl D T) → Prop}

/-- **Each run of a store of waiting rules has a journal.** -/
theorem waiting_journal {M N : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))}
    (run : (WaitingRules.stores rows).Run M steps N) : ∃ J : Journal (Lbl D T), J.store 0 = M ∧
      J.store steps.length = N ∧ ∀ (k : ℕ) (less : k < steps.length), J.step k = steps[k] :=
  exists_journal (WaitingRules.waiting_exact rows) run

/-- **A `whenever` fires with a row once each time that this holds and is looked at**, if it keeps of its firings
whether an atom has come since then that the row excludes. The choice is the row with numbers, so it says which of equal
atoms are read, and each firing with one that holds is a step of the store. -/
theorem whenever_by_what_came {J : Journal (Lbl D T)} {t : T} {r : Rule (Lbl D T)} (row : rows t r)
    {c : Rule (Lbl D T × ℕ)} (numbers : Numbers (wheneverRule t r) c) {fired looks : ℕ → Rule (Lbl D T × ℕ) → Prop} :
    (∀ n, J.numbered.holds n c → ∃ N, (WaitingRules.stores rows).Step (J.store n) (wheneverRule t r) N) ∧
      ((∀ n, fired n c ↔ looks n c ∧ J.numbered.holds n c ∧
        ∀ m < n, fired m c → ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).make, r.closed x = true) ↔
        ∀ n, fired n c ↔ firings J.numbered.holds looks n c) :=
  ⟨fun _ now => ⟨_, .whenever row, (holds_iff_numbers J).mpr ⟨c, numbers, now⟩, rfl⟩, by_what_came J numbers⟩

end Whenever

/-! ## Constraint Handling Rules -/

section Constraints

open Mettapedia.Languages
open Mettapedia.Languages.CHR (Program State Occurrence Selection)
open ConstraintHandlingRules (machine machine_exact new_identities firing)

variable {program : Program}

/-- **Each run of the refined semantics has a journal, and it is fresh**: a constraint that is told gets a new identity,
so none comes twice. -/
theorem constraint_journal {state state' : State} {steps : List (Rule Occurrence)} (formed : state.WellFormed)
    (run : (machine program).Run state steps state') : ∃ J : Journal Occurrence, J.Fresh ∧
      J.store 0 = (state.store : Multiset Occurrence) ∧ J.store steps.length = (state'.store : Multiset Occurrence) ∧
      ∀ (k : ℕ) (less : k < steps.length), J.step k = steps[k] := by
  suffices more : ∃ J : Journal Occurrence, J.Fresh ∧ J.store 0 = (state.store : Multiset Occurrence) ∧
      J.store steps.length = (state'.store : Multiset Occurrence) ∧
      (∀ (k : ℕ) (less : k < steps.length), J.step k = steps[k]) ∧
      ∀ k, ∀ x ∈ (J.step k).make, state.nextId ≤ x.id from
    let ⟨J, fresh, first, last, same, _⟩ := more
    ⟨J, fresh, first, last, same⟩
  induction run with
  | nil s =>
    exact ⟨still s.store, still_fresh (Multiset.coe_nodup.mpr formed.1.of_map), rfl, rfl,
      fun k less => absurd less (Nat.not_lt_zero k), fun k x made => absurd made (Multiset.notMem_zero _)⟩
  | @cons s m t ρ steps step rest ih =>
    obtain ⟨J, fresh, first, last, same, new⟩ := ih (step.1.wellFormed formed)
    have made : ∀ x ∈ ρ.make, s.nextId ≤ x.id :=
      new_identities (.cons step (.nil m)) ρ (List.mem_singleton_self ρ)
    have later : s.nextId ≤ m.nextId := CHR.StoreOccurrences.step_nextId step.1
    have old : ∀ x ∈ (s.store : Multiset Occurrence), x.id < s.nextId := fun x there => formed.2 x there
    refine ⟨J.cons (M := s.store) (ρ.take_le_redex.trans (machine_exact step).1.1)
      (first ▸ machine_exact.balance step), fresh.cons (Multiset.coe_nodup.mpr formed.1.of_map)
        (fun x made' there => absurd (made x made') (Nat.not_le.mpr (old x there)))
        (fun k x made' there => absurd (later.trans (new k x made')) (Nat.not_le.mpr (old x there))), rfl, last, ?_, ?_⟩
    · rintro (_ | k) less
      · rfl
      · exact same k (Nat.lt_of_succ_lt_succ less)
    · rintro (_ | k) x made'
      · exact made x made'
      · exact later.trans (new k x made')

/-- **There a history is enough.** No rule asks that something is absent. So a rule fires once each time that its choice
holds and is looked at exactly if it never fires twice with the same constraints. -/
theorem constraints_fire_once {J : Journal Occurrence} (fresh : J.Fresh) (selection : Selection)
    {fired looks : ℕ → Rule Occurrence → Prop} :
    (∀ n, fired n (firing selection) ↔
      looks n (firing selection) ∧ J.holds n (firing selection) ∧ ¬ Ever fired n (firing selection)) ↔
      ∀ n, fired n (firing selection) ↔ firings J.holds looks n (firing selection) :=
  fresh.reads_once fun _ => rfl

end Constraints

#print axioms waiting_journal
#print axioms whenever_by_what_came
#print axioms constraint_journal
#print axioms constraints_fire_once

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
