module

public import Mettapedia.GSLT.Contracts.ReadWindowCuts
public import Mathlib.Data.Finset.Union

/-!
# A closed dependency footprint at a coherent read cut

A finite footprint can grow as reads reveal providers. Closure is tested
on the edges observed at the accepted cut. Earlier edge samples can
participate when their checked read windows still contain that cut.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Contracts.DependencyClosureRead

open ReadWindowCuts

universe u v w z

variable {Site : Type u} [DecidableEq Site]

/-- The guard set has set semantics. The observations and the lists of
providers keep their order and multiplicity. -/
def expand (links : Site → List Site) (held : Finset Site) : Finset Site :=
  held ∪ held.biUnion (fun site => (links site).toFinset)

def Closed (links : Site → List Site) (held : Finset Site) : Prop :=
  ∀ site ∈ held, ∀ provider ∈ links site, provider ∈ held

theorem subset_expand (links : Site → List Site) (held : Finset Site) :
    held ⊆ expand links held := Finset.subset_union_left

theorem expand_eq_iff_closed (links : Site → List Site) (held : Finset Site) :
    expand links held = held ↔ Closed links held := by
  constructor
  · intro fixed site member provider linked
    rw [← fixed]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨site, member, List.mem_toFinset.mpr linked⟩)
  · intro closed
    apply Finset.Subset.antisymm _ (subset_expand links held)
    intro provider member
    rcases Finset.mem_union.mp member with included | discovered
    · exact included
    · obtain ⟨site, included, linked⟩ := Finset.mem_biUnion.mp discovered
      exact closed site included provider (List.mem_toFinset.mp linked)

/-- Reflexive transitive reachability allows callers and cyclic
dependency graphs to remain in the same closure. -/
def Reachable (links : Site → List Site) : Site → Site → Prop :=
  Relation.ReflTransGen (fun site provider => provider ∈ links site)

omit [DecidableEq Site] in
theorem Closed.covers {links : Site → List Site} {held : Finset Site}
    (closed : Closed links held) {root site : Site}
    (inside : root ∈ held) (along : Reachable links root site) : site ∈ held := by
  induction along with
  | refl => exact inside
  | tail _ edge reached => exact closed _ reached _ edge

omit [DecidableEq Site] in
/-- Within a finite provider universe, every round which discovers a new
site strictly decreases the number of sites still available to discover.
The edges can change between rounds. -/
theorem strict_growth (carrier : Finset Site) :
    WellFounded (fun (later earlier : {held : Finset Site // held ⊆ carrier}) =>
      earlier.val ⊂ later.val) := by
  apply Subrelation.wf _ (measure (fun held : {held : Finset Site // held ⊆ carrier} =>
    carrier.card - held.val.card)).wf
  intro later earlier growth
  have bigger := Finset.card_lt_card growth
  have within := Finset.card_le_card later.property
  change carrier.card - later.val.card < carrier.card - earlier.val.card
  omega

section Validity

/-! ## Exactly which observations matter

An edge points to a result that was used, even if it had no answers. Local validity
can mean that every directly observed source still has its original revision.
The edges describe one evaluation, independent of how producers were scheduled.
-/

variable (links : Site → List Site) (ok : Site → Prop)

/-- Local observations agree throughout the footprint of a result. -/
def Current (root : Site) : Prop :=
  ∀ site, Reachable links root site → ok site

omit [DecidableEq Site] in
theorem Current.below {root child : Site} (valid : Current links ok root)
    (path : Reachable links root child) : Current links ok child :=
  fun site later => valid site (path.trans later)

omit [DecidableEq Site] in
/-- A finite certificate needs only closure under direct reads and the observations
at its members. Even cyclic dependencies need no table of all reachable pairs. -/
theorem current_iff_closed {root : Site} {carrier : Finset Site}
    (contains : root ∈ carrier) (finite : Closed links carrier) :
    Current links ok root ↔
      ∃ held ⊆ carrier, root ∈ held ∧ Closed links held ∧ ∀ site ∈ held, ok site := by
  classical
  constructor
  · intro valid
    refine ⟨carrier.filter (Reachable links root), Finset.filter_subset _ _,
      Finset.mem_filter.mpr ⟨contains, .refl⟩, ?_, ?_⟩
    · intro site mem child edge
      obtain ⟨inside, path⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨finite _ inside _ edge, path.tail edge⟩
    · exact fun site mem => valid site (Finset.mem_filter.mp mem).2
  · rintro ⟨held, _, inside, closed, good⟩ site path
    exact good site (closed.covers inside path)

/-- Once a whole footprint is known current at this observation, a new walk
can stop there. A vertex seen on an unfinished walk has no such guarantee. -/
theorem current_iff_stop_at_checked (root : Site) (checked : Finset Site)
    (sound : ∀ site ∈ checked, Current links ok site) :
    Current links ok root ↔
      ∀ site, Reachable (fun x => if x ∈ checked then [] else links x) root site →
        site ∉ checked → ok site := by
  let next := fun x => if x ∈ checked then [] else links x
  constructor
  · intro valid site path
    refine fun _ => valid site ?_
    induction path with
    | refl => exact .refl
    | @tail x y _ edge ih =>
      by_cases cached : x ∈ checked
      · simp [cached] at edge
      · exact (ih cached).tail (by simpa [cached] using edge)
  · intro test site path
    have step : Reachable next root site ∨ Current links ok site := by
      induction path with
      | refl => exact .inl .refl
      | @tail x y _ edge ih =>
        rcases ih with seen | good
        · by_cases cached : x ∈ checked
          · exact .inr ((sound x cached).below links ok (.single edge))
          · exact .inl (seen.tail (by simpa [next, cached] using edge))
        · exact .inr (good.below links ok (.single edge))
    rcases step with seen | good
    · by_cases cached : site ∈ checked
      · exact sound site cached site .refl
      · exact test site seen cached
    · exact good site .refl

omit [DecidableEq Site] in
/-- Requiring a whole group to stay current is exact for a given root under
all changes precisely when every member is reachable from it. Applying this
at every member gives the mutual reachability criterion for sharing. -/
theorem group_exact_iff {root : Site} {group : Finset Site} (member : root ∈ group) :
    (∀ valid : Site → Prop, Current links valid root ↔ ∀ x ∈ group, Current links valid x) ↔
      ∀ x ∈ group, Reachable links root x := by
  constructor
  · intro exactAt x hx
    have own : Current links (Reachable links root) root := fun _ path => path
    exact (exactAt _).mp own x hx x .refl
  · intro paths valid
    exact ⟨fun current x hx => current.below links valid (paths x hx),
      fun all => all root member⟩

/-- A parent reads its child. A change at the parent alone cannot invalidate
the child, even if they finished in the same round. -/
theorem parent_only_change :
    let reads : Bool → List Bool := fun parent => if parent then [false] else []
    let unchanged : Bool → Prop := fun site => site = false
    Current reads unchanged false ∧ ¬ Current reads unchanged true := by
  intro reads unchanged
  have closed : Closed reads {false} := by
    intro x hx y hy
    obtain rfl := Finset.mem_singleton.mp hx
    exact (List.not_mem_nil hy).elim
  exact ⟨fun _ path => Finset.mem_singleton.mp
    (closed.covers (Finset.mem_singleton_self false) path), fun h => Bool.noConfusion (h true .refl)⟩

end Validity

section StampedRead

variable {Payload : Type v} {Region : Type w} {Stamp : Type z} [PartialOrder Stamp] {steps : Nat}
  {view : Cut steps → Site → Payload} {support : Site → Set Region}
  {stamp : Cut steps → Region → Stamp}

def sampled (view : Cut steps → Site → Payload) (windows : Site → Window (Cut steps)) :
    Site → Payload :=
  fun site => view (windows site).sample site

omit [DecidableEq Site] in
theorem replays_in_footprint (disciplined : Discipline view support stamp)
    (held : Finset Site) (windows : Site → Window (Cut steps)) (cut : Cut steps)
    (same : ∀ site ∈ held,
      Set.EqOn (stamp (windows site).start) (stamp (windows site).finish) (support site))
    (overlap : ∀ site ∈ held, (windows site).Contains cut) :
    ∀ site ∈ held, sampled view windows site = view cut site := by
  intro site member
  exact (disciplined.stable_in_window site (windows site) (same site member) (overlap site member)).symm

/-- A successful closure check covers every actual provider of the root.
Stamps transport the discovered edges to the accepted cut, including
edges examined before a section had to reacquire some of its guards. -/
theorem closes_at_cut (disciplined : Discipline view support stamp) (providers : Payload → List Site)
    (held : Finset Site) (windows : Site → Window (Cut steps)) (cut : Cut steps)
    (same : ∀ site ∈ held,
      Set.EqOn (stamp (windows site).start) (stamp (windows site).finish) (support site))
    (overlap : ∀ site ∈ held, (windows site).Contains cut)
    (fixed : expand (providers ∘ sampled view windows) held = held)
    (root : Site) (inside : root ∈ held) :
    Closed (providers ∘ view cut) held ∧
      ∀ site, Reachable (providers ∘ view cut) root site →
        site ∈ held ∧ sampled view windows site = view cut site := by
  have replay := replays_in_footprint disciplined held windows cut same overlap
  have discovered := (expand_eq_iff_closed _ _).mp fixed
  have closed : Closed (providers ∘ view cut) held := by
    intro site member provider sees
    apply discovered site member provider
    simpa only [Function.comp_apply, replay site member] using sees
  exact ⟨closed, fun site along =>
    let member := closed.covers inside along
    ⟨member, replay site member⟩⟩

end StampedRead

end Mettapedia.GSLT.Contracts.DependencyClosureRead
