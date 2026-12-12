module

public import Mathlib.Data.List.Basic

/-!
# Selecting implementations without changing a retained invocation's owner

An implementation can keep private state for an open program, cursor, or
return. Equal C signatures do not make those states interchangeable. The
reference tags each live lease with its implementation and allows the
default to change. The compact selector uses the current default at each
port instead. It can omit the tags when a default change is restricted to
a point with no outstanding leases. This is a law about dispatch, not
about two implementations returning the same guest answer.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Machines.Cursor.SelectorOwnership

inductive Command (Key Route Op : Type) where
  | select : Route → Command Key Route Op
  | acquire : Key → Command Key Route Op
  | send : Key → Op → Command Key Route Op
  | release : Key → Command Key Route Op

inductive Forward (Key Route Op : Type) where
  | acquire : Key → Route → Forward Key Route Op
  | send : Key → Route → Op → Forward Key Route Op
  | release : Key → Route → Forward Key Route Op
  deriving DecidableEq

structure Tagged (Key Route : Type) where
  selected : Route
  live : List (Key × Route)
  deriving DecidableEq

structure Compact (Key Route : Type) where
  selected : Route
  live : List Key
  deriving DecidableEq

variable {Key Route Op : Type} [DecidableEq Key]

def Compact.tagged (s : Compact Key Route) : Tagged Key Route :=
  ⟨s.selected, s.live.map (fun key => (key, s.selected))⟩

def Tagged.owner (s : Tagged Key Route) (key : Key) : Option Route :=
  (s.live.find? fun p => decide (p.1 = key)).map Prod.snd

def Tagged.step (s : Tagged Key Route) : Command Key Route Op →
    Option (Tagged Key Route × List (Forward Key Route Op))
  | .select route => some ({ s with selected := route }, [])
  | .acquire key =>
    if (s.owner key).isSome then none
    else some ({ s with live := (key, s.selected) :: s.live }, [.acquire key s.selected])
  | .send key op => (s.owner key).map (fun owner => (s, [.send key owner op]))
  | .release key => (s.owner key).map (fun owner =>
    ({ s with live := s.live.filter (fun p => decide (p.1 ≠ key)) }, [.release key owner]))

/-- Forwarding by the global selection alone. A running system must keep
that selection fixed while any of its untagged leases survive. -/
def Compact.uncheckedStep (s : Compact Key Route) : Command Key Route Op →
    Option (Compact Key Route × List (Forward Key Route Op))
  | .select route => some ({ s with selected := route }, [])
  | .acquire key =>
    if key ∈ s.live then none
    else some ({ s with live := key :: s.live }, [.acquire key s.selected])
  | .send key op =>
    if key ∈ s.live then some (s, [.send key s.selected op]) else none
  | .release key =>
    if key ∈ s.live then
      some ({ s with live := s.live.filter (fun k => decide (k ≠ key)) }, [.release key s.selected])
    else none

def Compact.step (s : Compact Key Route) (cmd : Command Key Route Op) :
    Option (Compact Key Route × List (Forward Key Route Op)) :=
  match cmd with
  | .select _ => if s.live.isEmpty then s.uncheckedStep cmd else none
  | _ => s.uncheckedStep cmd

private theorem find_tagged (keys : List Key) (route : Route) (key : Key) :
    ((keys.map (fun k => (k, route))).find? (fun p => decide (p.1 = key))).map Prod.snd =
      if key ∈ keys then some route else none := by
  rw [List.find?_map, Option.map_map]
  change (keys.find? (fun k => decide (k = key))).map (fun _ => route) = _
  induction keys with
  | nil => simp
  | cons k ks ih =>
    by_cases same : k = key
    · subst k
      simp
    · simp [same, Ne.symm same, ih]

private theorem compact_owner (s : Compact Key Route) (key : Key) :
    s.tagged.owner key = if key ∈ s.live then some s.selected else none :=
  find_tagged s.live s.selected key

/-- Every admitted untagged call goes to the same owner as the reference
that routes by the acquisition, including release. -/
theorem step_exact {s t : Compact Key Route} (cmd : Command Key Route Op)
    {events : List (Forward Key Route Op)} (h : s.step cmd = some (t, events)) :
    s.tagged.step cmd = some (t.tagged, events) := by
  cases cmd with
  | select route =>
    cases s with
    | mk selected live =>
      cases live with
      | nil =>
        simp [Compact.step, Compact.uncheckedStep] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | cons => simp [Compact.step] at h
  | acquire key =>
    by_cases mem : key ∈ s.live
    · simp [Compact.step, Compact.uncheckedStep, mem] at h
    · simp [Compact.step, Compact.uncheckedStep, mem] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Tagged.step, compact_owner, ite_eq_right mem]
      rfl
  | send key op =>
    by_cases mem : key ∈ s.live
    · simp [Compact.step, Compact.uncheckedStep, mem] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Tagged.step, compact_owner, ite_eq_left mem]
      rfl
    · simp [Compact.step, Compact.uncheckedStep, mem] at h
  | release key =>
    by_cases mem : key ∈ s.live
    · simp [Compact.step, Compact.uncheckedStep, mem] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Tagged.step, compact_owner, ite_eq_left mem]
      simp only [Option.map_some, Compact.tagged, List.filter_map, Function.comp_def, decide_not]
    · simp [Compact.step, Compact.uncheckedStep, mem] at h

def run {S : Type} (step : S → Command Key Route Op →
    Option (S × List (Forward Key Route Op))) (s : S) :
    List (Command Key Route Op) → Option (S × List (Forward Key Route Op))
  | [] => some (s, [])
  | c :: cs => do
    let (entry, head) ← step s c
    let (last, tail) ← run step entry cs
    pure (last, head ++ tail)

/-- The whole forwarding word, not just the final implementation,
agrees. Cuts keep the leases that are still live at the cut. -/
theorem run_exact (cmds : List (Command Key Route Op)) {s t : Compact Key Route}
    {events : List (Forward Key Route Op)} (h : run Compact.step s cmds = some (t, events)) :
    run Tagged.step s.tagged cmds = some (t.tagged, events) := by
  induction cmds generalizing s t events with
  | nil =>
    simp [run] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons cmd rest ih =>
    cases init : Compact.step s cmd with
    | none => simp [run, init] at h
    | some pair =>
      obtain ⟨entry, head⟩ := pair
      cases finish : run Compact.step entry rest with
      | none => simp [run, init, finish] at h
      | some pair =>
        obtain ⟨last, tail⟩ := pair
        simp [run, init, finish] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [run, step_exact cmd init, ih finish]

section Controls

theorem switch_after_release_preserves_owners :
    let initial : Compact Nat Bool := ⟨false, []⟩
    let script : List (Command Nat Bool Nat) := [.acquire 0, .send 0 7, .release 0,
      .select true, .acquire 1, .send 1 7]
    let events : List (Forward Nat Bool Nat) := [.acquire 0 false, .send 0 false 7, .release 0 false,
      .acquire 1 true, .send 1 true 7]
    run Compact.step initial script = some (⟨true, [1]⟩, events) ∧
      run Tagged.step initial.tagged script = some (⟨true, [(1, true)]⟩, events) := by
  decide_cbv

theorem live_switch_misroutes_a_held_port :
    let initial : Compact Nat Bool := ⟨false, []⟩
    let script : List (Command Nat Bool Nat) := [.acquire 0, .select true, .send 0 19, .release 0]
    run Compact.step initial script = none ∧
      run Compact.uncheckedStep initial script =
        some (⟨true, []⟩, [.acquire 0 false, .send 0 true 19, .release 0 true]) ∧
      run Tagged.step initial.tagged script =
        some (⟨true, []⟩, [.acquire 0 false, .send 0 false 19, .release 0 false]) := by
  decide_cbv

end Controls
end Mettapedia.Machines.Cursor.SelectorOwnership
