module

public import Mettapedia.GSLT.Dynamics.RegionRecipes

/-!
# Disjoint recipe regions

Two regions can keep their preparations across one another's writes if
their class footprints do not interfere. The theorem follows the
already selected order of publication; it does not permute the trace.
An exact versioning gives completeness of the intervening stamp check,
whereas its soundness needs only a covering versioning.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.Machines.ReadOnlyQuery (Program run)
open Mettapedia.Machines.VersionedValidation

variable {Input Ticket Key Cell Class : Type} {steps : Nat} [DecidableEq Class]
  {read : Ticket → Program Key Cell Input} {history : History steps Key Cell}
  {classOf : Key → Class} {version : Cut steps → Class → Nat}

def Prepared.observed (region : Prepared read history classOf version) : Finset Class :=
  (region.saved.stamp.map Prod.fst).toFinset

/-- All changed classes in the intervening history are covered, not only
the classes of values a query happened to return. -/
def ChangesWithin (history : History steps Key Cell) (classOf : Key → Class)
    (before after : Cut steps) (writes : Finset Class) : Prop :=
  ∀ (i : Fin steps), before ≤ i.castSucc → i.succ ≤ after →
    ∀ key, ClassChangedAt history classOf key i → key ∈ writes

omit [DecidableEq Class] in
theorem ChangesWithin.of_single_class {before after : Cut steps} {writes : Finset Class}
    (changed : ∀ (i : Fin steps), before ≤ i.castSucc → i.succ ≤ after →
      ∀ key, history i.succ key ≠ history i.castSucc key → classOf key ∈ writes) :
    ChangesWithin history classOf before after writes := by
  intro i lo hi key grew
  rcases grew with ⟨n, rfl, grows⟩
  exact changed i lo hi n grows

/-- A sufficient simultaneous-admission footprint. Read/read overlap is
allowed. A write may not overlap the other region's reads or writes. -/
def Independent (first second : Prepared read history classOf version)
    (firstWrites secondWrites : Finset Class) : Prop :=
  Disjoint firstWrites (second.observed ∪ secondWrites) ∧ Disjoint secondWrites first.observed

instance (first second : Prepared read history classOf version) (firstWrites secondWrites : Finset Class) :
    Decidable (Independent first second firstWrites secondWrites) := by
  unfold Independent
  infer_instance

theorem Prepared.current_after_disjoint (region : Prepared read history classOf version)
    (exactVersions : IsExact history classOf version) {after : Cut steps} (forward : region.entered ≤ after)
    {writes : Finset Class} (changed : ChangesWithin history classOf region.entered after writes)
    (separate : Disjoint writes region.observed) :
    region.current after = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true forward, (checkStamp_iff _ _ _).mpr ?_⟩
  intro entry present
  have seen : entry.1 ∈ region.observed := by
    exact List.mem_toFinset.mpr (List.mem_map_of_mem present)
  have tagged : entry.2 = version region.entered entry.1 := by
    rw [region.recorded] at present
    change entry ∈ (classes classOf (run (history region.entered) (read region.ticket)).reads).map
      (fun c => (c, version region.entered c)) at present
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp present
    rfl
  rw [tagged]
  apply exactVersions.version_eq forward
  intro index lo hi growth
  exact (Finset.disjoint_left.mp separate (changed index lo hi entry.1 growth)) seen

variable {A Retained Regime : Type}
  {source : Input → Mettapedia.GSLT.Contracts.OccurrenceObservers.Trace A × Retained}

/-- After a disjoint publication, the second recipe is still the very same
candidate. It is not re-matched against a newly fabricated input. -/
theorem offer_after_disjoint (first second : Prepared read history classOf version)
    (firstWrites secondWrites : Finset Class) (separate : Independent first second firstWrites secondWrites)
    {after : Cut steps} (forward : second.entered ≤ after)
    (changed : ChangesWithin history classOf second.entered after firstWrites)
    (exactVersions : IsExact history classOf version)
    (recipe : Recipe source Regime) (demand : Demand)
    (candidate : Candidate (boundary source demand) Regime)
    (offered : recipe.offer second second.entered demand = some candidate) :
    recipe.offer second after demand = some candidate := by
  have disjoint : Disjoint firstWrites second.observed :=
    separate.1.mono_right Finset.subset_union_left
  have later := second.current_after_disjoint exactVersions forward changed disjoint
  have initial := (recipe.offered second second.entered demand candidate offered).1
  unfold Recipe.offer at offered ⊢
  rw [later]
  simpa only [initial] using offered

/-- Two prepared runs in a (not permuted) source schedule have the same
reports, including their retained effects. Disjointness provides acceptance
of the second one even after the first has published. -/
theorem compose_disjoint (first second : Prepared read history classOf version)
    (firstWrites secondWrites : Finset Class) (separate : Independent first second firstWrites secondWrites)
    {after : Cut steps} (forward : second.entered ≤ after)
    (changed : ChangesWithin history classOf second.entered after firstWrites)
    (law : IsVersioning history classOf version) (exactVersions : IsExact history classOf version)
    (firstRecipe secondRecipe : Recipe source Regime) (a b : Demand)
    (left : Candidate (boundary source a) Regime) (right : Candidate (boundary source b) Regime)
    (acceptedFirst : firstRecipe.offer first first.entered a = some left)
    (acceptedSecond : secondRecipe.offer second second.entered b = some right) :
    secondRecipe.offer second after b = some right ∧
      (left.region.execute first.input, right.region.execute second.input) =
        ((boundary source a).reference (first.liveInput first.entered),
          (boundary source b).reference (second.liveInput after)) := by
  have later := offer_after_disjoint first second firstWrites secondWrites separate forward changed exactVersions
    secondRecipe b right acceptedSecond
  have firstLive := (firstRecipe.offered first first.entered a left acceptedFirst).1
  have secondLive := (secondRecipe.offered second after b right later).1
  refine ⟨later, ?_⟩
  rw [left.region.execute_eq_reference, right.region.execute_eq_reference,
    first.input_eq_live first.entered law firstLive, second.input_eq_live after law secondLive]

end Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes
