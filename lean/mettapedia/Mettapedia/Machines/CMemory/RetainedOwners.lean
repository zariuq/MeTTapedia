module

public import Mettapedia.Machines.CMemory.RetainedArenas

/-!
# Transfer, composition and release of owners that retain borrows

An owner has a place of its own, exclusive release authority and a list
of shared dependencies. Borrowing an owner creates an edge to its place.
Copying its references preserves the dependencies in another allocation.
These operations have different consequences for when the source owner
can be released.

All the preservation results range over a list of simultaneous owners and
an arbitrary arena family. An ambient list of other loans may independently
prevent release.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.Retained

open Mettapedia.Machines.CMemory.Borrowing
open Mettapedia.Machines.ArenaHeldResources

structure Owner (A : Type) where
  place : Origin A
  holder : Nat
  family : Nat
  keeps : List (Origin A)
  deriving DecidableEq, Repr

variable {A : Type} {s : World A} {o p : Owner A} {os : List (Owner A)}
  {frame : List Loan} {actor family : Nat} {d : Origin A} {start : Stamp}

def Owner.root (o : Owner A) : Nat := o.place.region.root

def Owner.authority (o : Owner A) : ReleaseAuthority := ⟨o.root, o.holder, o.family⟩

def Owner.move (o : Owner A) (holder : Nat) : Owner A := { o with holder }

def Owner.copy (o : Owner A) (place : Origin A) (holder : Nat) : Owner A :=
  { o with place, holder }

def claims (os : List (Owner A)) : List (Origin A) := os.flatMap Owner.keeps

def resources (os : List (Owner A)) : List (Origin A) :=
  os.flatMap (fun x => x.place :: x.keeps)

/-- Simultaneous owners have distinct allocation roots. Their own storage
and every occurrence they depend on must be current. -/
structure Valid (s : World A) (os : List (Owner A)) : Prop where
  memory : Inv s
  distinct : (os.map Owner.root).Nodup
  current : Current s (resources os)

theorem mem_claims (present : o ∈ os) (member : d ∈ o.keeps) : d ∈ claims os :=
  List.mem_flatMap.mpr ⟨o, present, member⟩

theorem Valid.dependencies (ok : Valid s os) : Current s (claims os) := by
  intro d hd
  obtain ⟨x, hx, held⟩ := List.mem_flatMap.mp hd
  exact ok.current d (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_of_mem _ held⟩)

theorem Valid.restrict {kept : List (Owner A)} (ok : Valid s os)
    (smaller : kept.Sublist os) : Valid s kept := by
  refine ⟨ok.memory, (smaller.map Owner.root).nodup ok.distinct, ?_⟩
  intro d hd
  obtain ⟨x, hx, held⟩ := List.mem_flatMap.mp hd
  exact ok.current d (List.mem_flatMap.mpr ⟨x, smaller.subset hx, held⟩)

theorem Valid.reset_iff [DecidableEq A] (ok : Valid s os) (a : A) (cut : Nat)
    (candidates : Finset Stamp) :
    Valid (reset s a cut candidates) os ↔ horizon a (resources os) ≤ cut := by
  constructor
  · intro retained
    exact ((current_reset_iff _ _ _ _ _).mp retained.current).2
  · intro bound
    exact ⟨inv_reset ok.memory _ _ _, ok.distinct,
      (current_reset_iff _ _ _ _ _).mpr ⟨ok.current, bound⟩⟩

theorem Valid.revoke_iff (ok : Valid s os) (key : Stamp) :
    Valid (revoke s key) os ↔ ∀ x ∈ resources os, x.stamp ≠ key := by
  constructor
  · intro retained
    exact ((current_revoke_iff _ _ _).mp retained.current).2
  · intro separate
    exact ⟨inv_revoke ok.memory _, ok.distinct,
      (current_revoke_iff _ _ _).mpr ⟨ok.current, separate⟩⟩

/-- Transitive dependence follows the stamped allocation identity, even
when a reference reaches only a field of an intermediate owner. -/
inductive Needs (os : List (Owner A)) : Stamp → Origin A → Prop
  | direct {owner : Owner A} {part : Origin A} :
      owner ∈ os → part ∈ owner.keeps → Needs os owner.place.stamp part
  | via {owner : Owner A} {middle part : Origin A} :
      owner ∈ os → middle ∈ owner.keeps → Needs os middle.stamp part →
      Needs os owner.place.stamp part

theorem Needs.trans {e : Origin A} (first : Needs os start d)
    (second : Needs os d.stamp e) : Needs os start e := by
  induction first with
  | direct hm hd => exact .via hm hd second
  | via hm hd _ ih => exact .via hm hd (ih second)

theorem Needs.claimed (needed : Needs os start d) : d ∈ claims os := by
  induction needed with
  | direct hm hd => exact mem_claims hm hd
  | via _ _ _ ih => exact ih

theorem Needs.live (needed : Needs os start d) (ok : Valid s os) : Live s d :=
  ok.dependencies d needed.claimed

theorem Needs.excludes_write {part : Region} (needed : Needs os start d)
    (overlap : ¬part.Disjoint d.region) : ¬Writable (claims os) part :=
  fun write => overlap ((writable_iff _ _).mp write d needed.claimed)

/-- A result can contain references from several incoming owners as well
as fresh borrows of its own. The lists preserve occurrence multiplicity. -/
def assemble (place : Origin A) (holder family : Nat) (sources : List (Owner A))
    (extra : List (Origin A)) : Owner A :=
  ⟨place, holder, family, claims sources ++ extra⟩

theorem Valid.install (ok : Valid s os) (fresh : o.root ∉ os.map Owner.root)
    (storage : Live s o.place) (holds : Current s o.keeps) : Valid s (o :: os) := by
  refine ⟨ok.memory, List.nodup_cons.mpr ⟨fresh, ok.distinct⟩, ?_⟩
  change Current s ((o.place :: o.keeps) ++ resources os)
  exact current_append.mpr ⟨current_cons.mpr ⟨storage, holds⟩, ok.current⟩

theorem Valid.assemble {place : Origin A} {sources : List (Owner A)} {extra : List (Origin A)}
    (ok : Valid s os) (registered : ∀ x ∈ sources, x ∈ os)
    (fresh : place.region.root ∉ os.map Owner.root) (storage : Live s place)
    (holds : Current s extra) (holder family : Nat) :
    Valid s (assemble place holder family sources extra :: os) := by
  refine ok.install (o := Retained.assemble place holder family sources extra) fresh storage ?_
  apply current_append.mpr
  refine ⟨?_, holds⟩
  intro origin hd
  obtain ⟨x, hx, member⟩ := List.mem_flatMap.mp hd
  exact ok.dependencies _ (mem_claims (registered x hx) member)

theorem Valid.copy {place : Origin A} (ok : Valid s os) (source : o ∈ os)
    (fresh : place.region.root ∉ os.map Owner.root) (storage : Live s place)
    (holder : Nat) : Valid s (o.copy place holder :: os) :=
  ok.install fresh storage (fun _ hd => ok.dependencies _ (mem_claims source hd))

/-- Moving a holder changes neither the protected regions nor their
identity. A release must subsequently name the new holder. -/
theorem move_iff (o : Owner A) (holder : Nat) :
    Valid s (o.move holder :: os) ↔ Valid s (o :: os) := by
  constructor <;> intro ok <;> exact ⟨ok.memory, ok.distinct, ok.current⟩

theorem move_excludes_old_holder (o : Owner A) (next : Nat)
    (changed : o.holder ≠ next) (frame : List Loan) :
    ¬MayRelease (frame ++ reservations (claims os)) (o.move next).authority o.holder family :=
  moved_authority_rejects_old_holder o.authority next changed _ _

def CanRelease (os : List (Owner A)) (frame : List Loan) (o : Owner A)
    (actor family : Nat) : Prop :=
  o ∈ os ∧ MayRelease (frame ++ reservations (claims os)) o.authority actor family

def withoutOwner (o : Owner A) (os : List (Owner A)) : List (Owner A) :=
  os.filter (fun x => x.root != o.root)

theorem mem_withoutOwner : p ∈ withoutOwner o os ↔ p ∈ os ∧ p.root ≠ o.root := by
  simp [withoutOwner]

theorem CanRelease.disjoint (allowed : CanRelease os frame o actor family)
    (used : d ∈ claims os) : d.region.root ≠ o.root :=
  ((mayRelease_iff _ _ _ _ _).mp allowed.2).2 d used

theorem Needs.excludes_release (needed : Needs os start d) (same : d.region.root = o.root) :
    ¬CanRelease os frame o actor family :=
  fun allowed => allowed.disjoint needed.claimed same

/-- A legal release preserves every untouched owner and invalidates the
released occurrence, even if its address is subsequently recycled. -/
theorem Valid.release (ok : Valid s os) (allowed : CanRelease os frame o actor family) :
    Valid (revoke s o.place.stamp) (withoutOwner o os) := by
  have rest : Valid s (withoutOwner o os) := ok.restrict (List.filter_sublist)
  apply (rest.revoke_iff _).mpr
  intro origin h eq
  have same : origin.region.root = o.root := congrArg Prod.fst eq
  obtain ⟨owner, kept, site⟩ := List.mem_flatMap.mp h
  obtain ⟨mem, different⟩ := mem_withoutOwner.mp kept
  rcases List.mem_cons.mp site with rfl | borrow
  · exact different same
  · exact allowed.disjoint (mem_claims mem borrow) same

/-- An unrelated release cannot break a dependency path. The immediate
edge prevents the intermediate owner being removed at every depth. -/
theorem Needs.after_release (needed : Needs os start d) (allowed : CanRelease os frame o actor family)
    (other : start.1 ≠ o.root) : Needs (withoutOwner o os) start d := by
  induction needed with
  | direct mem held =>
    exact .direct (mem_withoutOwner.mpr ⟨mem, other⟩) held
  | via mem held _ ih =>
    exact .via (mem_withoutOwner.mpr ⟨mem, other⟩) held
      (ih (allowed.disjoint (mem_claims mem held)))

theorem CanRelease.after_copy (allowed : CanRelease os frame o actor family)
    (place : Origin A) (holder : Nat) :
    CanRelease (o.copy place holder :: os) frame o actor family := by
  refine ⟨List.mem_cons_of_mem _ allowed.1, (mayRelease_iff _ _ _ _ _).mpr ?_⟩
  refine ⟨((mayRelease_iff _ _ _ _ _).mp allowed.2).1, ?_⟩
  intro origin used
  change origin ∈ o.keeps ++ claims os at used
  rcases List.mem_append.mp used with copied | old
  · exact allowed.disjoint (mem_claims allowed.1 copied)
  · exact allowed.disjoint old

/-- An independent copy survives release of the original. Every captured
origin is still required by the new owner. -/
theorem copy_then_release (ok : Valid s os) (allowed : CanRelease os frame o actor family)
    {place : Origin A} (fresh : place.region.root ∉ os.map Owner.root)
    (storage : Live s place) (holder : Nat) :
    let remaining := o.copy place holder :: withoutOwner o os
    Valid (revoke s o.place.stamp) remaining ∧
      ∀ x ∈ o.keeps, Needs remaining place.stamp x := by
  have different : (o.copy place holder).root ≠ o.root :=
    fun eq => fresh (List.mem_map.mpr ⟨o, allowed.1, eq.symm⟩)
  have survived := (ok.copy allowed.1 fresh storage holder).release (allowed.after_copy place holder)
  refine ⟨?_, fun _ hx => .direct List.mem_cons_self hx⟩
  simpa only [withoutOwner, List.filter_cons, bne_iff_ne.mpr different, ↓reduceIte] using survived

end Mettapedia.Machines.CMemory.Retained
