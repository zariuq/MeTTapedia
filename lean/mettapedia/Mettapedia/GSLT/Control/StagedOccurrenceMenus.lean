module

public import Mettapedia.GSLT.Control.OccurrenceMenus

/-!
# Execution during occurrence discovery

A stage exposes finitely many checked occurrences, permissions, and
reports. Later stages retain earlier evidence. Searching to the stage's
depth returns exactly the finite reports whose evidence has arrived.
The stages refine evidence about a fixed query. Changes to the world
belong to the typed paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HistoryResolver

open Quiver
open Control.FairOccurrenceEnumeration (layer)

universe u v w

variable {V : Type u} [Quiver.{v} V] {start : V} {O : Type w}

structure Discovery (start : V) (O : Type w) where
  menu : Nat → Menu V
  permit : Nat → Permission start
  publish : Nat → Prefix start → List O
  menu_mono : ∀ {i j} (s : V), i ≤ j → menu i s ⊆ menu j s
  permit_mono : ∀ {i j} {s t : V} (h : Path start s) (e : s ⟶ t),
    i ≤ j → permit i h e = true → permit j h e = true
  publish_mono : ∀ {i j} (q : Prefix start), i ≤ j → publish i q ⊆ publish j q

namespace Discovery

variable (d : Discovery start O)

def policyAt (n : Nat) : Policy start O where
  permit h e := ⟨_, e⟩ ∈ d.menu n _ ∧ d.permit n h e = true
  publish h o := o ∈ d.publish n ⟨_, h⟩

def policy : Policy start O where
  permit h e := ∃ k, (d.policyAt k).permit h e
  publish h o := ∃ k, (d.policyAt k).publish h o

theorem liveAt_mono {i j : Nat} (le : i ≤ j) {s : V} {h : Path start s}
    (seen : (d.policyAt i).Live h) : (d.policyAt j).Live h := by
  induction h with
  | nil => trivial
  | cons past edge ih =>
    exact ⟨ih seen.1, d.menu_mono _ le seen.2.1, d.permit_mono past edge le seen.2.2⟩

theorem live_iff {s : V} (h : Path start s) :
    d.policy.Live h ↔ ∃ n, (d.policyAt n).Live h := by
  induction h with
  | nil =>
    exact ⟨fun _ => ⟨0, trivial⟩, fun _ => trivial⟩
  | cons past edge ih =>
    constructor
    · rintro ⟨left, ⟨j, offered, allowed⟩⟩
      obtain ⟨i, seen⟩ := ih.mp left
      exact ⟨max i j, d.liveAt_mono (Nat.le_max_left ..) seen,
        d.menu_mono _ (Nat.le_max_right ..) offered,
        d.permit_mono past edge (Nat.le_max_right ..) allowed⟩
    · rintro ⟨n, seen, allowed⟩
      exact ⟨ih.mpr ⟨n, seen⟩, n, allowed⟩

/-- A finite readout of the current stage, retaining the derivation history
of each answer. A later stage can expose a newly permitted report. -/
def reportsAt (n : Nat) : List (Prefix start × O) :=
  (List.range (n + 1)).flatMap fun depth =>
    (layer (successors (d.menu n) (d.permit n)) depth [⟨start, .nil⟩]).flatMap fun q =>
      (d.publish n q).map fun o => (q, o)

theorem mem_reportsAt_iff (n : Nat) {q : Prefix start} {o : O} :
    (q, o) ∈ d.reportsAt n ↔ (d.policyAt n).Reports q.2 o ∧ q.2.length ≤ n := by
  simp only [reportsAt, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨depth, within, path, found, result, pub, rfl, rfl⟩
    obtain ⟨live, depth_eq⟩ := (mem_layer_iff_policy (d.menu n) (d.permit n)
      (d.policyAt n) (fun _ _ => Iff.rfl) depth).mp found
    exact ⟨⟨live, pub⟩, depth_eq ▸ Nat.lt_succ_iff.mp within⟩
  · rintro ⟨⟨live, pub⟩, depth⟩
    exact ⟨q.2.length, Nat.lt_succ_iff.mpr depth, q,
      (mem_layer_iff_policy (d.menu n) (d.permit n) (d.policyAt n)
        (fun _ _ => Iff.rfl) q.2.length).mpr ⟨live, rfl⟩, o, pub, rfl, rfl⟩

theorem reports_iff_eventually {q : Prefix start} {o : O} :
    d.policy.Reports q.2 o ↔ ∃ n, ∀ k ≥ n, (q, o) ∈ d.reportsAt k := by
  constructor
  · rintro ⟨live, ⟨j, pub⟩⟩
    obtain ⟨i, seen⟩ := (d.live_iff q.2).mp live
    refine ⟨max (max i j) q.2.length, fun k late => (d.mem_reportsAt_iff k).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact d.liveAt_mono (le_trans (Nat.le_max_left ..) ((Nat.le_max_left ..).trans late)) seen
    · exact d.publish_mono q (le_trans (Nat.le_max_right ..) ((Nat.le_max_left ..).trans late)) pub
    · exact (Nat.le_max_right ..).trans late
  · rintro ⟨n, seen⟩
    obtain ⟨⟨live, pub⟩, _⟩ := (d.mem_reportsAt_iff n).mp (seen n le_rfl)
    exact ⟨(d.live_iff q.2).mpr ⟨n, live⟩, n, pub⟩

/-- Occurrence discovery, permission checking and publication can have
independent discovery times. Completeness of each service realizes the
specified policy's finite reports. -/
theorem realizes (source : Policy start O)
    (offers : ∀ {s t} (h : Path start s) (e : s ⟶ t), source.permit h e →
      ∃ n, ⟨t, e⟩ ∈ d.menu n s)
    (allows : ∀ {s t} (h : Path start s) (e : s ⟶ t),
      source.permit h e ↔ ∃ n, d.permit n h e = true)
    (publishes : ∀ q : Prefix start, ∀ o,
      source.publish q.2 o ↔ ∃ n, o ∈ d.publish n q)
    {q : Prefix start} {o : O} :
    source.Reports q.2 o ↔ ∃ n, ∀ k ≥ n, (q, o) ∈ d.reportsAt k := by
  have permit {s t : V} (h : Path start s) (e : s ⟶ t) :
      source.permit h e ↔ d.policy.permit h e := by
    constructor
    · intro allowed
      obtain ⟨i, present⟩ := offers h e allowed
      obtain ⟨j, licensed⟩ := (allows h e).mp allowed
      exact ⟨max i j, d.menu_mono s (Nat.le_max_left ..) present,
        d.permit_mono h e (Nat.le_max_right ..) licensed⟩
    · rintro ⟨n, _, licensed⟩
      exact (allows h e).mpr ⟨n, licensed⟩
  have live {s : V} (h : Path start s) : source.Live h ↔ d.policy.Live h := by
    induction h with
    | nil => rfl
    | cons h e ih => exact and_congr ih (permit h e)
  exact (and_congr (live q.2) (publishes q o)).trans d.reports_iff_eventually

end Discovery
end Mettapedia.GSLT.HistoryResolver
