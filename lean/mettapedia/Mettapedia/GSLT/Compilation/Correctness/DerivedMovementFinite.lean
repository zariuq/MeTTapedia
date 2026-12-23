module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementSuppress
public import Mettapedia.Logic.Relation.FiniteReachability
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# A finite graph for checking an interpretation for lost progress

The table contains the commands having at least one permitted silent
reply. Other replies may be infinite in number. Saturation need only
consider the endpoint terms of this table. The decision refers to the
entire map exactly when the table covers its suppressed commands.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Cycle

open Relation (ReflTransGen)
open Mettapedia.Logic.Relation (reachFrom mem_reachFrom_iff)
variable {X Y : Object}

def Covers (r : Map X Y) (table : Word) : Prop :=
  ∀ c, c ∈ table ↔ r.suppressed c

variable (table : Word)

def terms : Finset Pattern :=
  (table.map Command.first ++ table.map Command.last).toFinset

abbrev Point := ↥(terms table)

theorem endpoints {c : Command} (present : c ∈ table) :
    c.first ∈ terms table ∧ c.last ∈ terms table := by
  simp only [terms,List.mem_toFinset,List.mem_append]
  exact ⟨.inl (List.mem_map_of_mem present),.inr (List.mem_map_of_mem present)⟩

def arrow (x y : Point table) :=
  ∃ c ∈ table, c.first = x.val ∧ c.last = y.val

instance : DecidableRel (arrow table) := by
  intro x y
  unfold arrow
  infer_instance

def marked (x y : Point table) :=
  ∃ c ∈ table, c.first = x.val ∧ c.last = y.val ∧ c.event.isSome

instance : DecidableRel (marked table) := by
  intro x y
  unfold marked
  infer_instance

/-- Explore from the end of a suppressed firing and ask whether its
start can be reached. A finite loop of conversions alone is harmless. -/
def risk : Bool :=
  decide (∃ x y : Point table, marked table x y ∧ x ∈ reachFrom (arrow table) y)

variable {table} {r : Map X Y} (cover : Covers r table)

include cover in
theorem listed {x y : Pattern} (edge : r.leads x y) :
    x ∈ terms table ∧ y ∈ terms table := by
  obtain ⟨c,yes,rfl,rfl⟩ := edge
  exact endpoints table ((cover c).mpr yes)

include cover in
theorem recorded {x y : Pattern} (route : ReflTransGen r.leads x y)
    (start : x ∈ terms table) :
    ∃ endAt : y ∈ terms table, ReflTransGen (arrow table) ⟨x,start⟩ ⟨y,endAt⟩ := by
  induction route with
  | refl => exact ⟨_,.refl⟩
  | tail _ edge ih =>
    obtain ⟨c,yes,rfl,rfl⟩ := edge
    obtain ⟨_,walk⟩ := ih
    have mem := (cover c).mpr yes
    exact ⟨(endpoints table mem).2,.tail walk ⟨c,mem,rfl,rfl⟩⟩

include cover in
theorem exact_at (x y : Point table) :
    y ∈ reachFrom (arrow table) x ↔ ReflTransGen r.leads x.val y.val := by
  rw [mem_reachFrom_iff]
  constructor
  · intro yes
    induction yes with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨c,mem,here,there⟩ := e
      exact .tail ih ⟨c,(cover c).mp mem,here,there⟩
  intro route
  exact (recorded cover route x.property).choose_spec

include cover in
theorem iff_loop : risk table ↔ ∃ x, r.Hidden x x := by
  rw [risk,decide_eq_true_eq,r.loop_iff]
  constructor
  · rintro ⟨x,y,⟨c,mem,h,k,pos⟩,back⟩
    exact ⟨c,(cover c).mp mem,pos,by rw [h,k];exact (exact_at cover y x).mp back⟩
  rintro ⟨c,quiet,active,reach⟩
  have mem := (cover c).mpr quiet
  obtain ⟨a,b⟩ := endpoints _ mem
  exact ⟨⟨_,a⟩,⟨_,b⟩,⟨c,mem,rfl,rfl,active⟩,(exact_at cover _ _).mpr reach⟩

end Cycle

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
