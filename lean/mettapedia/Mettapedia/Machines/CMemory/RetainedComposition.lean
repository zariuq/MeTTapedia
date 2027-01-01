module

public import Mettapedia.Machines.CMemory.RetainedOwners
public import Mathlib.Data.List.Nodup

/-!
# Composition of retained ownership

A transferred holder preserves all dependency paths. A copy can outlive
the original provided nothing still borrows the original storage. Combining
several inputs preserves paths from every input through its captured fields.
The statements cover arbitrarily deep chains of owners.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.Retained

open Mettapedia.Machines.CMemory.Borrowing
open Mettapedia.Machines.ArenaHeldResources

variable {A : Type} {s : World A} {o p : Owner A} {os : List (Owner A)}
  {frame : List Loan} {actor family : Nat} {d : Origin A} {start : Stamp}

/-- A change of register or representation may enlarge the capture lists.
Every dependency path remains a path if each original edge has an image. -/
theorem Needs.transport {more : List (Owner A)} (path : Needs os start d)
    (preserve : ∀ x ∈ os, ∃ y ∈ more, y.place.stamp = x.place.stamp ∧ x.keeps ⊆ y.keeps) :
    Needs more start d := by
  induction path with
  | direct present kept =>
    obtain ⟨y, mem, same, covers⟩ := preserve _ present
    rw [← same]
    exact .direct mem (covers kept)
  | via present kept _ ih =>
    obtain ⟨y, mem, same, covers⟩ := preserve _ present
    rw [← same]
    exact .via mem (covers kept) ih

theorem Needs.extend (path : Needs os start d) (p : Owner A) :
    Needs (p :: os) start d :=
  path.transport fun x hx => ⟨x, List.mem_cons_of_mem _ hx, rfl, fun _ mem => mem⟩

theorem needs_move_iff (o : Owner A) (holder : Nat) :
    Needs (o.move holder :: os) start d ↔ Needs (o :: os) start d := by
  constructor
  · intro h
    apply h.transport
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ⟨o, List.mem_cons_self, rfl, fun _ m => m⟩
    · exact ⟨x, List.mem_cons_of_mem _ rest, rfl, fun _ m => m⟩
  · intro h
    apply h.transport
    intro x hx
    rcases List.mem_cons.mp hx with same | rest
    · subst x
      exact ⟨o.move holder, List.mem_cons_self, rfl, fun _ m => m⟩
    · exact ⟨x, List.mem_cons_of_mem _ rest, rfl, fun _ m => m⟩

/-- Only the first edge needs copying. Its target may itself have a
transitive dependency graph shared with other owners. -/
theorem Needs.inherit (path : Needs os start d) (ok : Valid s os)
    (source : o ∈ os) (identity : start = o.place.stamp) (covers : o.keeps ⊆ p.keeps) :
    Needs (p :: os) p.place.stamp d := by
  cases path with
  | direct present kept =>
    have same := List.inj_on_of_nodup_map ok.distinct present source (congrArg Prod.fst identity)
    subst o
    exact .direct List.mem_cons_self (covers kept)
  | via present kept tail =>
    have same := List.inj_on_of_nodup_map ok.distinct present source (congrArg Prod.fst identity)
    subst o
    exact .via List.mem_cons_self (covers kept) (tail.extend p)

theorem Needs.assemble {sources : List (Owner A)} (path : Needs os o.place.stamp d)
    (ok : Valid s os) (source : o ∈ os) (selected : o ∈ sources)
    (destination : Origin A) (holder family : Nat) (extra : List (Origin A)) :
    Needs (assemble destination holder family sources extra :: os) destination.stamp d := by
  refine path.inherit (p := Retained.assemble destination holder family sources extra)
      ok source rfl ?_
  intro x hx
  exact List.mem_append_left _ (mem_claims selected hx)

theorem Needs.copy_then_release (path : Needs os o.place.stamp d)
    (ok : Valid s os) (allowed : CanRelease os frame o actor family)
    {place : Origin A} (fresh : place.region.root ∉ os.map Owner.root) (holder : Nat) :
    Needs (o.copy place holder :: withoutOwner o os) place.stamp d := by
  have inherited := path.inherit (p := o.copy place holder) ok allowed.1 rfl (fun _ m => m)
  have different : (o.copy place holder).root ≠ o.root :=
    fun eq => fresh (List.mem_map.mpr ⟨o, allowed.1, eq.symm⟩)
  have kept := inherited.after_release (allowed.after_copy place holder) different
  change Needs (withoutOwner o (o.copy place holder :: os)) place.stamp d at kept
  simpa only [withoutOwner, List.filter_cons, bne_iff_ne.mpr different, ↓reduceIte] using kept

/-- Giving the result a fresh allocation does not change any incoming
storage. Its own stamp is now present and its dependencies are still live. -/
theorem Valid.allocate_owner [DecidableEq A] (ok : Valid s os)
    (a : A) (revision : Nat) (area : Region) (holder family : Nat)
    {sources : List (Owner A)} {extra : List (Origin A)}
    (registered : ∀ x ∈ sources, x ∈ os) (holds : Current s extra)
    (fresh : area.root ∉ os.map Owner.root)
    (notRetired : (area.root,revision) ∉ s.released) :
    Valid (alloc s a [(area.root,revision)])
      (Retained.assemble (next s a revision area) holder family sources extra :: os) := by
  have extended : Valid (alloc s a [(area.root,revision)]) os := by
    refine ⟨inv_alloc ok.memory _ _ ?_, ok.distinct, ok.current.alloc _ _⟩
    simpa using notRetired
  exact extended.assemble registered fresh (next_live _ _ _ _) (holds.alloc _ _) _ _

/-- A generation order on direct borrows rules out cycles of any length. -/
def Earlier (os : List (Owner A)) (rank : Stamp → Nat) : Prop :=
  ∀ x ∈ os, ∀ dep ∈ x.keeps, rank dep.stamp < rank x.place.stamp

theorem Earlier.older {rank : Stamp → Nat} (order : Earlier os rank) (path : Needs os start d) :
    rank d.stamp < rank start := by
  induction path with
  | direct mem held => exact order _ mem _ held
  | via mem held _ ih => exact lt_trans ih (order _ mem _ held)

theorem Earlier.no_cycle {rank : Stamp → Nat} (order : Earlier os rank) :
    ¬Needs os d.stamp d :=
  fun back => Nat.lt_irrefl _ (order.older back)

/-- The new owner needs to be later than its explicit dependencies and
the input owners. There is no need to traverse their dependency trees. -/
theorem Earlier.assemble {rank : Stamp → Nat} (order : Earlier os rank)
    {sources : List (Owner A)} {extra : List (Origin A)} {place : Origin A}
    (registered : ∀ x ∈ sources, x ∈ os)
    (younger : ∀ x ∈ sources, rank x.place.stamp < rank place.stamp)
    (direct : ∀ x ∈ extra, rank x.stamp < rank place.stamp) (holder family : Nat) :
    Earlier (assemble place holder family sources extra :: os) rank := by
  intro owner mem dep belongs
  rcases List.mem_cons.mp mem with rfl | old
  · change dep ∈ claims sources ++ extra at belongs
    rcases List.mem_append.mp belongs with copied | explicit
    · obtain ⟨x, hx, held⟩ := List.mem_flatMap.mp copied
      exact lt_trans (order x (registered x hx) _ held) (younger x hx)
    · exact direct dep explicit
  · exact order _ old _ belongs

end Mettapedia.Machines.CMemory.Retained
