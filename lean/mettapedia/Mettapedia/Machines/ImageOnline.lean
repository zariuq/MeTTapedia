module

public import Mettapedia.Machines.ImageForecast

/-!
# A retention policy with one initial state for a family of comparisons

The policy uses the observed prefix, never the identity of the input
or the remaining caller work. The possible suffixes can be represented
by a finite control state. Only the table can supply a comparison.
If a request arrives outside the language the policy is still safe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

namespace Reuse
variable {K : Type}

def bounded (cap : Nat) (stored : Finset K) :=
  if stored.card ≤ cap then stored else ∅

theorem bounded_sub {cap : Nat} {stored : Finset K} : bounded cap stored ⊆ stored := by
  unfold bounded
  split
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

theorem bounded_size (cap : Nat) (stored : Finset K) : (bounded cap stored).card ≤ cap := by
  unfold bounded
  split
  · assumption
  · simp

end Reuse

open Forecast Reuse

variable {V T L : Type} [DecidableEq V] {M : Machine T V L}
  {cap : Nat} {book candidates : List (List (V × V))}
  {past : Finset (V × V)} {charge : V × V → Bool} {p : V × V}
  {work xs qs : List (V × V)}

namespace History

abbrev ForecastState (V : Type) := List (List (V × V)) × Finset (V × V)

def online (charge : V × V → Bool) (cap : Nat) (book : List (List (V × V))) :
    History V (ForecastState V) where
  start := (book, ∅)
  entries s := ↑(bounded cap s.2)
  empty p := by simp [bounded]
  find s q := if q ∈ bounded cap s.2 then some q else none
  found := by
    intro s p q found
    split at found
    · cases found
      assumption
    · contradiction
  record s p _ :=
    let next := Forecast.advance s.1 p
    (next, required charge (insert p (bounded cap s.2)) next)
  kept := by
    intro s p q next hit
    have old := bounded_sub (Finset.mem_coe.mp hit)
    exact Finset.mem_insert.mp ((required_iff _).mp old).1

theorem online_exact (charge : V × V → Bool) (cap : Nat) (book : List (List (V × V))) :
    (online charge cap book).Exact := by
  rintro a b ⟨s,hit⟩
  simp only [online] at hit
  split at hit
  · cases hit; rfl
  · contradiction

theorem online_space (charge : V × V → Bool) (cap : Nat) (book : List (List (V × V))) :
    (online charge cap book).Capacity cap :=
  fun s => ⟨_, bounded_size cap s.2, fun _ h => h⟩

theorem online_find (book : List (List (V × V))) (possible : p :: qs ∈ candidates)
    (room : Fits charge cap past candidates) :
    (online charge cap book).find (candidates, required charge past candidates) p =
      if p ∈ past ∧ charge p then some p else none := by
  have within : bounded cap (required charge past candidates) = required charge past candidates :=
    ite_eq_left room.current
  have nextUse : ∃ more ∈ candidates, p ∈ more := ⟨_,possible,List.mem_cons_self⟩
  simp only [online,within,required_iff,nextUse,and_true]

theorem online_next (book : List (List (V × V))) (p : V × V) (children : List (V × V))
    (room : Fits charge cap past candidates) :
    (online charge cap book).record (candidates, required charge past candidates) p children =
      (Forecast.advance candidates p, required charge (insert p past) (Forecast.advance candidates p)) := by
  have within : bounded cap (required charge past candidates) = required charge past candidates :=
    ite_eq_left room.current
  simp only [online,within,Forecast.update]

end History

namespace Machine
namespace Requests

theorem follow (book : List (List (V × V))) (silent : M.FreeLeaves charge)
    (plan : M.Requests past work qs) (possible : qs ∈ candidates)
    (room : Fits charge cap past candidates)
    (seenLeaf : ∀ q ∈ past, charge q = false → M.expand q.1 q.2 = some []) :
    ∃ ys, M.Cost (History.online charge cap book) (candidates,required charge past candidates)
      work ys qs.length ∧ (ys.filter charge).Nodup ∧ ∀ p ∈ ys.filter charge, p ∉ past := by
  induction plan generalizing candidates with
  | empty => exact ⟨[], .empty _, List.nodup_nil, by simp⟩
  | @hit past p work rest seen _ ih =>
    have fits := room.step p
    rw [Finset.insert_eq_of_mem seen] at fits
    obtain ⟨ys,run,distinct,first⟩ := ih (Forecast.next.mpr possible) fits seenLeaf
    have query := History.online_find book possible room
    have next := History.online_next book p [] room
    rw [Finset.insert_eq_of_mem seen] at next
    rw [← next] at run
    cases paid : charge p with
    | true =>
      rw [ite_eq_left ⟨seen,paid⟩] at query
      exact ⟨ys,.hit query run,distinct,first⟩
    | false =>
      rw [ite_eq_right (by simp [paid])] at query
      have skipped := seenLeaf p seen paid
      refine ⟨p :: ys, .visit query skipped run, ?_, ?_⟩ <;> simp only [List.filter_cons, paid,
        Bool.false_eq_true, ite_false] <;> assumption
  | @first past p work rest children unseen step _ ih =>
    obtain ⟨ys,run,distinct,first⟩ := ih (Forecast.next.mpr possible) (room.step p) (by
      intro q known free
      rcases Finset.mem_insert.mp known with rfl | old
      · rwa [← silent q free children step]
      · exact seenLeaf q old free)
    have query := History.online_find book possible room
    rw [ite_eq_right (by simp [unseen])] at query
    refine ⟨p :: ys, .visit query step ?_, ?_, ?_⟩
    · rwa [History.online_next _ _ _ room]
    · have ne : p ∉ ys.filter charge := fun hit => first p hit (Finset.mem_insert_self _ _)
      cases paid : charge p <;> simp [paid,ne,distinct]
    · intro a h
      obtain ⟨member,paid⟩ := List.mem_filter.mp h
      rcases List.mem_cons.mp member with rfl | later
      · exact unseen
      · exact fun before => first a (List.mem_filter.mpr ⟨later,paid⟩) (Finset.mem_insert_of_mem before)

end Requests

theorem uniform_iff (possible : M.Covers book) (silent : M.FreeLeaves charge) :
    (∃ (S : Type) (cache : History V S), cache.Exact ∧ cache.Capacity cap ∧
        M.Uniform charge book cache) ↔ Fits charge cap ∅ book := by
  constructor
  · rintro ⟨_,_,keys,space,universal⟩
    exact necessary possible silent keys space universal
  · intro room
    refine ⟨_, History.online charge cap book, History.online_exact _ _ _,
      History.online_space _ _ _, ?_⟩
    intro qs given work plan
    obtain ⟨ys,run,once,_⟩ := plan.follow book silent given room (by simp)
    have atStart : required charge ∅ book = ∅ := by simp [required,live]
    rw [atStart] at run
    exact ⟨ys,qs.length,run,once⟩

end Machine
end Mettapedia.Machines.ImageAgreement
