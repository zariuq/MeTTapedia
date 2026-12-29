module

public import Mettapedia.Machines.ArenaHeldResources
public import Mettapedia.Machines.TermBlocks

/-!
# Retaining immutable sequences across repeated collections

A slot in a live arena holds one authority for the whole sequence, including
all its slices. The new reader takes that authority before the old reader
retires. Multiple roots in one receiver require just one hold. After that
receiver retires, the same obligation applies again to the next reader.

The payload map is immutable during this operation. Finding the backing
owner by an address, and deciding whether the payload admits this
representation, are separate obligations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PinnedSequences

open ArenaHeldResources TermBlocks

variable {Home Key : Type} [DecidableEq Home] [DecidableEq Key] {A : Type*}
  {s : State Home Key} {src dst : Home} {k : Key}

def pin (s : State Home Key) (dst : Home) (k : Key) :=
  if logHolds (s.arenas dst) k = 0 then alloc s dst [k] else s

theorem charges_once (s : State Home Key) (dst : Home) (k : Key) :
    logHolds ((pin s dst k).arenas dst) k = max 1 (logHolds (s.arenas dst) k) := by
  unfold pin
  split
  next zero =>
    rw [zero]
    simp [alloc, logHolds, show (List.map (fun xs => List.count k xs) (s.arenas dst)).sum = 0
      from zero]
  next nonzero => omega

theorem idempotent (s : State Home Key) (dst : Home) (k : Key) :
    pin (pin s dst k) dst k = pin s dst k := by
  have charged := charges_once s dst k
  have paid : logHolds ((pin s dst k).arenas dst) k ≠ 0 := by omega
  exact ite_eq_right paid

omit [DecidableEq Home] in
theorem alive (safe : Inv s) (held : 0 < logHolds (s.arenas src) k) : k ∉ s.released := by
  obtain ⟨entry, mem, refers⟩ := (logHolds_pos_iff _ _).mp held
  exact safe src entry mem k refers

theorem pin_safe (safe : Inv s) (held : 0 < logHolds (s.arenas src) k) (dst : Home) :
    Inv (pin s dst k) := by
  unfold pin
  split
  · apply inv_alloc safe
    simpa using alive safe held
  · exact safe

/-- Only the outgoing hold on this sequence is a candidate here. -/
noncomputable def renew (s : State Home Key) (src dst : Home) (k : Key) :=
  if src = dst then s else reset (pin s dst k) src 0 {k}

theorem renew_safe (safe : Inv s) (held : 0 < logHolds (s.arenas src) k) (dst : Home) :
    Inv (renew s src dst k) ∧ 0 < logHolds ((renew s src dst k).arenas dst) k := by
  unfold renew
  split
  next same => exact ⟨safe, same ▸ held⟩
  next different =>
    refine ⟨inv_reset (pin_safe safe held dst) _ _ _, ?_⟩
    simp only [reset, Function.update_of_ne (Ne.symm different), charges_once]
    omega

noncomputable def pass (s : State Home Key) (src : Home) (k : Key) :
    List Home → State Home Key × Home
  | [] => (s, src)
  | dst :: rest => pass (renew s src dst k) dst k rest

theorem pass_safe (safe : Inv s) (held : 0 < logHolds (s.arenas src) k) (homes : List Home) :
    Inv (pass s src k homes).1 ∧
    0 < logHolds ((pass s src k homes).1.arenas (pass s src k homes).2) k := by
  induction homes generalizing s src with
  | nil => exact ⟨safe, held⟩
  | cons dst rest ih =>
    obtain ⟨next, owns⟩ := renew_safe safe held dst
    exact ih next owns

omit [DecidableEq Home] in
def observe (storage : Key → Chain A) (s : State Home Key) (home : Home) (k : Key) (n : Nat) :
    Option (List A) :=
  if 0 < logHolds (s.arenas home) k ∧ k ∉ s.released then some (contents (skip (storage k) n))
  else none

theorem every_suffix (storage : Key → Chain A) (safe : Inv s)
    (held : 0 < logHolds (s.arenas src) k) (homes : List Home) (n : Nat) :
    observe storage (pass s src k homes).1 (pass s src k homes).2 k n =
      some ((contents (storage k)).drop n) := by
  obtain ⟨valid, owns⟩ := pass_safe safe held homes
  simp [observe, owns, alive valid owns, skip_exact]

theorem last_release (s : State Home Key) (src : Home) (k : Key)
    (alone : ∀ a, a ≠ src → logHolds (s.arenas a) k = 0) :
    k ∈ (reset s src 0 {k}).released := by
  apply reset_releases s src 0 {k} (Finset.mem_singleton_self _)
  rintro ⟨a, e, mem, belongs⟩
  by_cases same : a = src
  · simp [reset, same] at mem
  · simp only [reset, Function.update_of_ne same] at mem
    have pos := (logHolds_pos_iff (s.arenas a) k).mpr ⟨e, mem, belongs⟩
    exact absurd pos (by simp [alone a same])

/-- Releasing the last hold first makes a later registration unable
to recover any read, even when it mentions the same key. -/
theorem late_registration (storage : Key → Chain A) (s : State Home Key) (src dst : Home) (k : Key)
    (alone : ∀ a, a ≠ src → logHolds (s.arenas a) k = 0) (n : Nat) :
    observe storage (pin (reset s src 0 {k}) dst k) dst k n = none := by
  have lost := last_release s src k alone
  have still : k ∈ (pin (reset s src 0 {k}) dst k).released := by
    unfold pin
    split <;> exact lost
  simp [observe, still]

end Mettapedia.Machines.PinnedSequences
