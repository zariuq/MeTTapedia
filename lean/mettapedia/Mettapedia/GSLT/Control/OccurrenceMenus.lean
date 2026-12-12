module

public import Mettapedia.GSLT.Core.HistoryResolver
public import Mettapedia.GSLT.Control.FairOccurrenceEnumeration

/-!
# Execution of history policies with finite occurrence menus

Every entry carries an edge of the source quiver. The policy filters those
edges before extension. The existing breadth-first observer serves every
permitted finite history when the menus are complete.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HistoryResolver

open Quiver
open Control.FairOccurrenceEnumeration (layer prefixAnswers batch)

universe u v w

variable {V : Type u} [Quiver.{v} V] {start : V} {O : Type w}

abbrev Menu (V : Type u) [Quiver.{v} V] := (s : V) → List (Σ t, s ⟶ t)
abbrev Prefix (start : V) := Σ t, Path start t
abbrev Permission (start : V) := ∀ {s t : V}, Path start s → (s ⟶ t) → Bool

def Policy.ofExecutable (permit : Permission start) (report : Prefix start → Option O) :
    Policy start O where
  permit h e := permit h e = true
  publish h o := report ⟨_, h⟩ = some o

def successors (menu : Menu V) (permit : Permission start) (p : Prefix start) :
    List (Prefix start) :=
  (menu p.1).filterMap fun ⟨target, edge⟩ =>
    if permit p.2 edge then some ⟨target, p.2.cons edge⟩ else none

theorem mem_successors_iff (menu : Menu V) (permit : Permission start)
    {p q : Prefix start} :
    q ∈ successors menu permit p ↔
      ∃ edge : p.1 ⟶ q.1, ⟨q.1, edge⟩ ∈ menu p.1 ∧
        permit p.2 edge = true ∧ q.2 = p.2.cons edge := by
  simp only [successors, List.mem_filterMap]
  constructor
  · rintro ⟨⟨target, edge⟩, offered, issued⟩
    split at issued
    · obtain rfl := Option.some.inj issued
      exact ⟨edge, offered, ‹permit p.2 edge = true›, rfl⟩
    · contradiction
  · rintro ⟨edge, offered, allowed, same⟩
    exact ⟨⟨q.1, edge⟩, offered, by simp [allowed, ← same]⟩

theorem mem_layer_iff_policy (menu : Menu V) (permit : Permission start) (policy : Policy start O)
    (agrees : ∀ {s t} (h : Path start s) (edge : s ⟶ t),
      policy.permit h edge ↔ ⟨t, edge⟩ ∈ menu s ∧ permit h edge = true) (n : Nat)
    {q : Prefix start} :
    q ∈ layer (successors menu permit) n [⟨start, .nil⟩] ↔
      policy.Live q.2 ∧ q.2.length = n := by
  induction n generalizing q with
  | zero =>
    simp only [layer, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨trivial, rfl⟩
    · rcases q with ⟨target, path⟩
      intro ⟨_, depth⟩
      cases path with
      | nil => rfl
      | cons past edge => simp at depth
  | succ n ih =>
    rw [layer, List.mem_flatMap]
    constructor
    · rintro ⟨parent, earlier, added⟩
      obtain ⟨live, depth⟩ := ih.mp earlier
      obtain ⟨edge, offered, allowed, eq⟩ := (mem_successors_iff menu permit).mp added
      rw [eq]
      exact ⟨⟨live, (agrees _ _).mpr ⟨offered, allowed⟩⟩, by simp [depth]⟩
    · rcases q with ⟨target, path⟩
      cases path with
      | nil => simp
      | @cons middle _ past edge =>
        rintro ⟨⟨live, permitted⟩, depth⟩
        obtain ⟨offered, allowed⟩ := (agrees _ _).mp permitted
        exact ⟨⟨middle, past⟩, ih.mpr ⟨live, Nat.succ.inj depth⟩,
          (mem_successors_iff menu permit).mpr ⟨edge, offered, allowed, rfl⟩⟩

theorem mem_layer_iff (menu : Menu V) (complete : ∀ s e, e ∈ menu s)
    (permit : Permission start) (report : Prefix start → Option O) (n : Nat)
    {q : Prefix start} :
    q ∈ layer (successors menu permit) n [⟨start, .nil⟩] ↔
      (Policy.ofExecutable permit report).Live q.2 ∧ q.2.length = n :=
  mem_layer_iff_policy menu permit (Policy.ofExecutable permit report)
    (fun _ _ => ⟨fun allowed => ⟨complete .., allowed⟩, And.right⟩) n

/-- Every licensed finite report is served at its path length. This
guarantee concerns the enumeration of paths through complete menus. -/
theorem eventually_reports_iff (menu : Menu V) (complete : ∀ s e, e ∈ menu s)
    (permit : Permission start) (report : Prefix start → Option O) (answer : O) :
    (∃ rounds, answer ∈ prefixAnswers (successors menu permit) report [⟨start, .nil⟩]
      rounds) ↔ ∃ (q : Prefix start), (Policy.ofExecutable permit report).Reports q.2 answer := by
  simp only [prefixAnswers, batch, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨_, n, _, q, present, issued⟩
    exact ⟨q, ((mem_layer_iff menu complete permit report n).mp present).1, issued⟩
  · rintro ⟨q, live, issued⟩
    exact ⟨q.2.length + 1, q.2.length, Nat.lt_succ_self _,
      q, (mem_layer_iff menu complete permit report _).mpr ⟨live, rfl⟩, issued⟩

end Mettapedia.GSLT.HistoryResolver
