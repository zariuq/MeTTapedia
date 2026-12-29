module

public import Mettapedia.OSLF.Syntax.ParallelContextInventory
public import Mettapedia.OSLF.Syntax.OccurrenceScheduleControls
public import Mettapedia.CategoryTheory.GroundMultisetRelativePushout
public import Mettapedia.GSLT.Logic.RelativePushoutFunctor

/-!
# Least enabling labels for the parallel fragment

The category of processes and linear context classes compares fully and
faithfully with the multiset action category. The comparison covers all
objects, so every competing factorization is accounted for. Relative
pushouts exist, and the categorical test for a least label is exactly
disjointness from the reaction context. Counts give both the missing
part and the unchanged part, retaining multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Inventory

open _root_.CategoryTheory
open Mettapedia.CategoryTheory
open Mettapedia.GSLT.RelativePushout

abbrev Scope := LinearClass.Obj ac1 []
abbrev Ground := GroundFunctor.Object (LinearClass.states ac1 [])
abbrev Bag := Multiset (Fin 3)

def valueBag : {a : Scope} → (LinearClass.states ac1 []).obj a → Bag
  | ⟨PSrt.proc⟩, x => read x

def frameBag : {a b : Scope} → (a ⟶ b) → Bag
  | ⟨PSrt.proc⟩, ⟨PSrt.proc⟩, k => outside k

def inventory : Ground ⥤ GroundMultiset.Category (Fin 3) where
  obj
    | .origin => .origin
    | .interface _ => .interface
  map
    | .identity => .identity
    | .value p => GroundMultiset.closed (valueBag p)
    | .context K => GroundMultiset.parallel (frameBag K)
  map_id X := by
    match X with
    | .origin => rfl
    | .interface ⟨PSrt.proc⟩ => exact congrArg GroundMultiset.parallel outside_empty
  map_comp f g := by
    cases f with
    | identity => rfl
    | @value a x =>
      cases g with
      | @context _ b K =>
        obtain ⟨a⟩ := a
        cases a
        obtain ⟨b⟩ := b
        cases b
        exact (congrArg GroundMultiset.closed (read_plug K x)).trans
          (GroundMultiset.closed_parallel _ _).symm
    | @context a b K =>
      cases g with
      | @context _ c L =>
        obtain ⟨a⟩ := a
        cases a
        obtain ⟨b⟩ := b
        cases b
        obtain ⟨c⟩ := c
        cases c
        exact (congrArg GroundMultiset.parallel (outside_comp L K)).trans
          (GroundMultiset.parallel_comp _ _).symm

theorem inventory_objects : Function.Surjective inventory.obj
  | .origin => ⟨.origin, rfl⟩
  | .interface => ⟨.interface ⟨PSrt.proc⟩, rfl⟩

instance : inventory.Faithful where
  map_injective := by
    intro X Y f g h
    cases f with
    | identity => cases g; rfl
    | @value a x =>
      cases g with
      | value y =>
        obtain ⟨a⟩ := a
        cases a
        exact congrArg GroundFunctor.Arrow.value
          (read_injective (GroundMultiset.closed_injective h))
    | @context a b K =>
      cases g with
      | context L =>
        obtain ⟨a⟩ := a
        obtain ⟨b⟩ := b
        cases a
        cases b
        exact congrArg GroundFunctor.Arrow.context
          (outside_injective (GroundMultiset.parallel_injective h))

instance : inventory.Full where
  map_surjective := by
    intro X Y f
    match X, Y with
    | .origin, .origin =>
      change (GroundMonoidAction.Object.origin : GroundMultiset.Category (Fin 3)) ⟶ .origin at f
      cases f
      exact ⟨.identity, rfl⟩
    | .interface _, .origin =>
      change (GroundMonoidAction.Object.interface : GroundMultiset.Category (Fin 3)) ⟶ .origin at f
      cases f
    | .origin, .interface ⟨PSrt.proc⟩ =>
      change (GroundMonoidAction.Object.origin : GroundMultiset.Category (Fin 3)) ⟶ .interface at f
      cases f with
      | value m => exact ⟨.value (write m), congrArg GroundMultiset.closed (read_write m)⟩
    | .interface ⟨PSrt.proc⟩, .interface ⟨PSrt.proc⟩ =>
      change (GroundMonoidAction.Object.interface : GroundMultiset.Category (Fin 3)) ⟶ .interface at f
      cases f with
      | context m =>
        obtain ⟨K,h⟩ := outside_surjective m.toAdd
        exact ⟨.context K, congrArg GroundMultiset.parallel h⟩

open LinearClass

theorem all_bounds (x r : Value) : HasRelativePushouts (agent x) (agent r) :=
  reflects_hasRelativePushouts inventory inventory_objects
    (GroundMultiset.closed_hasRelativePushouts (read x) (read r))

theorem minimal_iff (x r : Value) (K D : Frame)
    (w : LinearClass.plug ac1 K x = LinearClass.plug ac1 D r) :
    Minimal x r K D w ↔ outside K ∩ outside D = 0 := by
  have sq : agent x ≫ frame K = agent r ≫ frame D :=
    congrArg (fun z : Value => agent z) w
  have image : GroundMultiset.closed (read x) ≫ GroundMultiset.parallel (outside K) =
      GroundMultiset.closed (read r) ≫ GroundMultiset.parallel (outside D) := by
    rw [GroundMultiset.closed_parallel, GroundMultiset.closed_parallel]
    apply congrArg GroundMultiset.closed
    rw [← read_plug, ← read_plug, w]
  rw [← GroundMultiset.closed_ipo_iff _ _ _ _ image]
  exact ⟨preserves_idemPushout inventory inventory_objects sq,
    reflects_idemPushout inventory sq⟩

theorem no_proper_retraction : NoProperRetraction ac1 [] PSrt.proc := by
  rintro ⟨s⟩ f g law
  cases s
  apply outside_injective
  change outside (LinearClass.comp ac1 f g) = outside (emptyFrame ac1 [] PSrt.proc)
  change LinearClass.comp ac1 g f = emptyFrame ac1 [] PSrt.proc at law
  rw [outside_comp, add_comm, ← outside_comp, law]

/-- Every equation-class reduction of the dropping language is an
identity-labelled transition, and conversely. -/
theorem identity_transitions (x y : Value) :
    dropping.labelled x (emptyFrame ac1 [] PSrt.proc) y ↔
      StepQ ac1 dropRight x y := by
  refine (dropping.identity_iff_steps x y no_proper_retraction).trans ?_
  constructor
  · rintro ⟨⟨n,h⟩,step⟩
    have hn : n < 1 := h
    have eq : n = 0 := by omega
    subst n
    exact step
  · intro step
    exact ⟨⟨0,by decide⟩,step⟩

/-- The unique linear context presenting this many occurrences. -/
def beside (m : Bag) : Frame := around (rep (m.count 0) (m.count 1) (m.count 2))

theorem outside_beside (m : Bag) : outside (beside m) = m :=
  (outside_around _).trans (read_write m)

/-- Supply the missing occurrences, leaving the excess on the other
side. Labels and remainders are elements of the syntax quotient. -/
def missing (x r : Value) : Frame := beside (read r - read x)

theorem difference_square (x r : Value) :
    LinearClass.plug ac1 (missing x r) x = LinearClass.plug ac1 (missing r x) r := by
  apply read_injective
  rw [read_plug, read_plug, missing, missing, outside_beside, outside_beside]
  ext i
  simp only [Multiset.count_add, Multiset.count_sub]
  omega

theorem difference_minimal (x r : Value) :
    Minimal x r (missing x r) (missing r x) (difference_square x r) := by
  rw [minimal_iff, missing, missing, outside_beside, outside_beside]
  ext i
  simp only [Multiset.count_inter, Multiset.count_sub, Multiset.count_zero]
  omega

theorem minimal_exactly (x r : Value) (K D : Frame)
    (w : LinearClass.plug ac1 K x = LinearClass.plug ac1 D r) :
    Minimal x r K D w ↔ K = missing x r ∧ D = missing r x := by
  constructor
  · intro least
    have disjoint := (minimal_iff _ _ _ _ w).mp least
    have square := congrArg read w
    rw [read_plug, read_plug] at square
    have left := Multiset.inter_add_sub_of_add_eq_add square
    have right := Multiset.inter_add_sub_of_add_eq_add square.symm
    rw [disjoint, zero_add] at left
    rw [Multiset.inter_comm, disjoint, zero_add] at right
    exact ⟨outside_injective (left.symm.trans (outside_beside _).symm),
      outside_injective (right.symm.trans (outside_beside _).symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact difference_minimal x r

theorem least_firing (x : Value) (p : dropping.Root IndependentOccurrences.Controls.label) :
    dropping.labelled x (missing x (dropping.state p.source))
      (LinearClass.plug ac1 (missing (dropping.state p.source) x) (dropping.state p.target)) := by
  apply (dropping.labelled_iff _ _ _).mpr
  exact ⟨⟨IndependentOccurrences.Controls.label,p⟩, _, difference_square _ _, difference_minimal _ _, rfl⟩

/-- With one output supplied, a two-copy redex requires one more copy. -/
theorem second_copy_required :
    (outside (missing (dropping.state (u 0)) (dropping.state (parT (u 0) (u 0))))).count 0 = 1 := by
  change (outside (beside (outputs (parT (u 0) (u 0)) - outputs (u 0)))).count 0 = 1
  rw [outside_beside, Multiset.count_sub]
  rw [count_outputs, count_outputs, countOut_par]
  decide +kernel

/-- An extra output that occurs on both sides is wasted environment,
even when the two sides already describe equal values. -/
theorem shared_not_minimal (x : Value) :
    ¬ Minimal x x (around (u 0)) (around (u 0)) rfl := by
  rw [minimal_iff, outside_around]
  intro empty
  have wrong := congrArg (Multiset.count 0) empty
  rw [Multiset.count_inter, Multiset.count_zero] at wrong
  change min ((outputs (u 0)).count 0) ((outputs (u 0)).count 0) = 0 at wrong
  rw [count_outputs, min_self] at wrong
  exact (by decide +kernel : countOut 0 (u 0) ≠ 0) wrong

end Mettapedia.OSLF.Binding.ParallelFragment.Inventory
