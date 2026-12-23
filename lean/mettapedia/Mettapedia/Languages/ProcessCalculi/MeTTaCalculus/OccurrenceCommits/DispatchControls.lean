module

public import Mathlib.Tactic.IntervalCases
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch

/-!
# Checked dispatch histories

The first two tickets compete for slot zero. A third uses slot two. The
first ticket can be slow, unsuccessful or permanently undecided. All
three policies see exactly the same jobs. Validation always runs against
the live resources. A separate example shows a failure of progress across
retries despite service of every individual ticket.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch.Controls

open Mettapedia.GSLT.Coordination.Dispatch

abbrev Action := Commit ℕ ℕ
abbrev Result := Option (ℕ × Bool)

def label (i : ℕ) := i

def use (token next : ℕ) : Action := ⟨{token},∅,{next},[]⟩

def jobs (slow : Result) : ℕ → Job Action
  | 0 => ⟨0,slow,use 0 10⟩
  | 1 => ⟨1,some (0,true),use 0 11⟩
  | _ => ⟨2,some (0,true),use 2 12⟩

def queue (slow : Result) : Stream (jobs slow) where
  arrivals t := if t ≤ 2 then {t} else ∅
  onTime := by
    intro t i h
    split at h
    · obtain rfl := Finset.mem_singleton.mp h
      interval_cases i <;> rfl
    · exact (Finset.notMem_empty _ h).elim

abbrev locks := conflict label
abbrev four : Result := some (4,true)

def ticks (policy : Policy) (slow : Result) (n : ℕ) :=
  (List.range n).map ((queue slow).serve policy locks)

def race (policy : Policy) (slow : Result) (n : ℕ) :=
  run label (jobs slow) {0,2} (attempts label _ (queue slow) policy n)

theorem contested :
    ticks .arrival four 7 = [none,none,none,none,some 0,some 1,some 2] ∧
    ticks .ready four 7 = [none,some 1,some 2,none,some 0,none,none] ∧
    ticks .reserve four 7 = [none,none,some 2,none,some 0,some 1,none] := by
  decide +kernel

theorem distinct_histories :
    (race .arrival four 7).committed = [0,2] ∧ (race .arrival four 7).live = {10,12} ∧
    (race .ready four 7).committed = [1,2] ∧ (race .ready four 7).live = {11,12} ∧
    (race .reserve four 7).committed = [2,0] ∧ (race .reserve four 7).live = {10,12} ∧
    (race .ready four 7).stale = [0] ∧ (race .reserve four 7).stale = [1] := by
  decide +kernel

theorem released :
    ticks .reserve (some (4,false)) 5 = [none,none,some 2,none,some 1] ∧
    (race .reserve (some (4,false)) 5).committed = [2,1] ∧
    (race .reserve (some (4,false)) 5).stale = [] := by decide +kernel

theorem unresolved (p : Policy) (t : ℕ) : 0 ∈ (queue none).pool p locks t := by
  induction t with
  | zero => simp [Stream.pool,queue]
  | succ t ih =>
    rw [Stream.update _ (show (jobs none 0).start ≤ t from Nat.zero_le _)]
    refine ⟨ih,⟨Nat.zero_le _,?_⟩,?_⟩
    · simp [Job.status,jobs]
    · intro picked
      have early := ((next_iff ..).mp picked).1.2.1
      simp [Job.Ready,Job.status,jobs] at early

theorem blocked (t : ℕ) :
    (queue none).serve .arrival locks t = none ∧ (queue none).serve .reserve locks t ≠ some 1 := by
  constructor
  · rw [Stream.serve,pending_iff]
    intro i ready
    obtain ⟨_,ok,first⟩ := arrival_iff.mp ready
    have le := first 0 (unresolved _ t) ⟨Nat.zero_le _,by simp [Job.status,jobs]⟩
    cases i with
    | zero => simp [Job.Ready,Job.status,jobs] at ok
    | succ i =>
      cases i <;> simp [key,jobs,Prod.Lex.toLex_le_toLex] at le
  · intro choice
    have alone := bypass label (jobs none) ((next_iff ..).mp choice)
      (unresolved _ t) ⟨Nat.zero_le _,by simp [Job.status,jobs]⟩ (by decide)
    exact (by decide : conflict label (jobs none 0).claim (jobs none 1).claim) alone

theorem passes :
    (queue none).serve .reserve locks 2 = some 2 ∧
    (queue none).serve .ready locks 1 = some 1 := by decide +kernel

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch.Controls
