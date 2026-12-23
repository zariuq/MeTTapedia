module

public import Mettapedia.Machines.CellHeapEnvironment
public import Mathlib.Logic.Relation

/-!
# Ordered representatives of an evolving equivalence relation

An equation identifies two names. Its orientation is unobservable. Order
is used only to select the first name of a class. A parent link can skip
a generation during a lookup, provided the old link is trailed too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OrderedAliasPartition

open OrderedCellHeap CellHeapTrail Relation

universe u
variable {T : Type u} {h : Heap T} {R : Nat → Nat → Prop} {x y a b c r : Nat}

theorem connected (path : Resolves h x r) : EqvGen (Edge h) x r := by
  induction path with
  | free | term => exact .refl _
  | follow e _ ih => exact .trans _ _ _ (.rel _ _ e) ih

theorem same_root (equiv : EqvGen (Edge h) x y) : Resolves h x r ↔ Resolves h y r := by
  induction equiv with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right
  | rel i j edge =>
    refine ⟨?_, .follow edge⟩
    intro path
    unfold Edge at edge
    cases path with
    | free e | term e => rw [e] at edge; cases edge
    | follow e rest =>
      have eq := Cell.alias.inj (Option.some.inj (e.symm.trans edge))
      exact eq ▸ rest

/-- Only the equivalence closure of the equations is represented. The
directed edges are free to change, subject to strict descent. -/
structure Represents (heap : Heap T) (equations : Nat → Nat → Prop) : Prop where
  ordered : Backwards heap
  classes : ∀ i j, EqvGen (Edge heap) i j ↔ EqvGen equations i j

theorem Represents.resolves_iff (rep : Represents h R) :
    Resolves h x r ↔ x < h.top ∧ EqvGen R x r ∧ ∀ y, EqvGen R x y → r ≤ y := by
  constructor
  · intro path
    refine ⟨path.allocated, (rep.classes _ _).mp (connected path), ?_⟩
    intro y xy
    exact ((same_root ((rep.classes _ _).mpr xy)).mp path).root_le rep.ordered
  · rintro ⟨live, xr, least⟩
    obtain ⟨v, path⟩ := resolves_of_acyclic (backwards_live rep.ordered)
      (backwards_acyclic rep.ordered) x live
    have vr := ((same_root ((rep.classes _ _).mpr xr)).mp path).root_le rep.ordered
    have eq := Nat.le_antisymm vr (least v ((rep.classes _ _).mp (connected path)))
    exact eq ▸ path

theorem Represents.find_iff (rep : Represents h R) :
    derefFuel h h.top x = some r ↔ x < h.top ∧ EqvGen R x r ∧ ∀ y, EqvGen R x y → r ≤ y := by
  rw [← rep.resolves_iff]
  refine ⟨derefFuel_sound, fun path => ?_⟩
  obtain ⟨v, found⟩ := deref_at_heap_top rep.ordered path.allocated
  exact (derefFuel_sound found).unique path ▸ found

/-- Replacing a link by a link to the grandparent preserves both directions
of the relation. The grandparent need not be the representative. -/
theorem Represents.halve (rep : Represents h R) (ab : Edge h a b) (bc : Edge h b c) :
    Represents (h.write a (.alias c)) R := by
  have ba := rep.ordered a b ab
  have live := h.read_bound ab
  have ac : Edge (h.write a (.alias c)) a c := Heap.read_write_same live _
  have kept : Edge (h.write a (.alias c)) b c :=
    (h.read_write_other _ (Nat.ne_of_lt ba)).trans bc
  refine ⟨write_backward_alias rep.ordered live (Nat.lt_trans (rep.ordered b c bc) ba), ?_⟩
  intro i j
  rw [← rep.classes]
  constructor
  · refine EqvGen.eqvGen_le (fun u v e => ?_) i j
    by_cases changed : u = a
    · subst u
      obtain rfl := Cell.alias.inj (Option.some.inj (e.symm.trans ac))
      exact .trans _ _ _ (.rel _ _ ab) (.rel _ _ bc)
    · exact .rel _ _ ((h.read_write_other _ changed).symm.trans e)
  · refine EqvGen.eqvGen_le (fun u v e => ?_) i j
    by_cases changed : u = a
    · subst u
      obtain rfl := Cell.alias.inj (Option.some.inj (e.symm.trans ab))
      exact .trans _ _ _ (.rel _ _ ac) (.symm _ _ (.rel _ _ kept))
    · exact .rel _ _ ((h.read_write_other _ changed).trans e)

/-- The caller asks to identify two arbitrary names. The heap instead
writes one directed edge between the two representatives. -/
def adjoin (equations : Nat → Nat → Prop) (i j s t : Nat) : Prop :=
  equations s t ∨ (s = i ∧ t = j)

private theorem flip_le : EqvGen (adjoin R x y) ≤ EqvGen (adjoin R y x) := by
  refine EqvGen.eqvGen_le (fun s t e => ?_)
  rcases e with prev | ⟨rfl, rfl⟩
  · exact .rel _ _ (.inl prev)
  · exact .symm _ _ (.rel _ _ (.inr ⟨rfl, rfl⟩))

private theorem Represents.join (rep : Represents h R)
    (left : Resolves h x a) (right : Resolves h y b)
    (free : h.read a = some .free) (lt : b < a) :
    Represents (h.write a (.alias b)) (adjoin R x y) := by
  have ab : Edge (h.write a (.alias b)) a b := Heap.read_write_same (h.read_bound free) _
  have sub : EqvGen R ≤ EqvGen (adjoin R x y) := EqvGen.mono fun _ _ e => Or.inl e
  have xa := (rep.classes _ _).mp (connected left)
  have yb := (rep.classes _ _).mp (connected right)
  have keep : EqvGen (Edge h) ≤ EqvGen (Edge (h.write a (.alias b))) := by
    refine EqvGen.mono fun u v e => ?_
    by_cases changed : u = a
    · subst u
      rw [Edge, free] at e
      cases e
    · exact (h.read_write_other _ changed).trans e
  refine ⟨write_backward_alias rep.ordered (h.read_bound free) lt, ?_⟩
  intro i j
  constructor
  · refine EqvGen.eqvGen_le (fun u v e => ?_) i j
    by_cases changed : u = a
    · subst u
      obtain rfl := Cell.alias.inj (Option.some.inj (e.symm.trans ab))
      exact .trans _ _ _ (.symm _ _ (sub _ _ xa))
        (.trans _ _ _ (.rel _ _ (.inr ⟨rfl, rfl⟩)) (sub _ _ yb))
    · exact sub _ _ ((rep.classes _ _).mp (.rel _ _ ((h.read_write_other _ changed).symm.trans e)))
  · refine EqvGen.eqvGen_le (fun u v e => ?_) i j
    rcases e with prev | ⟨rfl, rfl⟩
    · exact keep _ _ ((rep.classes _ _).mpr (.rel _ _ prev))
    · exact .trans _ _ _ (keep _ _ (connected left))
        (.trans _ _ _ (.rel _ _ ab) (.symm _ _ (keep _ _ (connected right))))

theorem Represents.link (rep : Represents h R)
    (left : Resolves h x a) (right : Resolves h y b) {next : Heap T}
    (linked : linkFree h a b = some next) : Represents next (adjoin R x y) := by
  have free : h.read a = some .free ∧ h.read b = some .free ∧ bindRepresentatives h a b = next := by
    unfold linkFree at linked
    split at linked
    · exact ⟨by assumption, by assumption, Option.some.inj linked⟩
    · cases linked
  obtain ⟨fa, fb, rfl⟩ := free
  unfold bindRepresentatives
  split
  · rename_i lt
    have swapped := rep.join right left fb lt
    refine ⟨swapped.ordered, fun i j => (swapped.classes i j).trans ?_⟩
    exact ⟨flip_le i j, flip_le i j⟩
  split
  · exact rep.join left right fa (by assumption)
  have same : a = b := by omega
  subst b
  refine ⟨rep.ordered, fun i j => (rep.classes i j).trans ?_⟩
  constructor
  · exact EqvGen.mono (fun _ _ e => Or.inl e) _ _
  · refine EqvGen.eqvGen_le (fun s t e => ?_) i j
    rcases e with prev | ⟨rfl, rfl⟩
    · exact .rel _ _ prev
    · exact (rep.classes _ _).mp (.trans _ _ _ (connected left) (.symm _ _ (connected right)))

/-- The read operations that shorten a path use the very same undo
interval as writes that add equations. The old partition is recovered
after any interleaving, even if a later link was already redundant. -/
theorem retry {m : Machine T} (rep : Represents m.heap R) (actions : List (LocalAction T)) :
    ∃ after, (m.push.performAll actions).backtrackTo 0 = some after ∧
      after.heap.top = m.heap.top ∧ Represents after.heap R := by
  obtain ⟨after, restored, _, frontier, read⟩ := backtrack_interval_exact m actions
  refine ⟨after, restored, frontier, ?_⟩
  have eq : Edge after.heap = Edge m.heap := by
    funext i j
    rw [Edge, read, Edge]
  constructor
  · unfold Backwards
    rw [eq]
    exact rep.ordered
  · rw [eq]
    exact rep.classes

namespace Examples

def base : Machine Nat := ⟨Heap.empty.allocate.allocate.allocate |>.write 2 (.alias 1), []⟩

def joined := base.push.write 1 (.alias 0)

def retryRoot (m : Machine Nat) : Option Nat := do
  let before ← m.backtrackTo 0
  derefFuel before.heap before.heap.top 2

theorem halving_trail_restores_the_original_class :
    retryRoot (joined.write 2 (.alias 0)) = some 1 := by decide

theorem an_unrecorded_lookup_loses_the_original_class :
    retryRoot { joined with heap := joined.heap.write 2 (.alias 0) } = some 0 ∧
    derefFuel base.heap base.heap.top 2 = some 1 := by decide

end Examples
end Mettapedia.Machines.OrderedAliasPartition
