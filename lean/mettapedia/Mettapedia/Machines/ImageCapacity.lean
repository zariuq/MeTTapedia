module

public import Mettapedia.Machines.ImageLiveness

/-!
# A space lower bound for comparing shared images

A retained comparison can be evicted if it will never be requested
again. Conversely, in the absence of an equivalent substitute, a key
cannot reappear in the table before the next request for it. Thus an
execution attaining one expansion per charged pair simultaneously
stores every comparison live across each cut of the ideal sequence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

open Reuse

variable {V T L State : Type} {M : Machine T V L}
    {h : History V State} {s : State} {cap n : Nat} {past : Finset (V × V)}
    {work requests xs : List (V × V)}

theorem History.Capacity.bounds (space : h.Capacity cap) {keys : Finset (V × V)}
    (present : ∀ p ∈ keys, p ∈ h.entries s) : keys.card ≤ cap := by
  obtain ⟨tab, size, stored⟩ := space s
  exact le_trans (Finset.card_le_card fun p hit => stored p (present p hit)) size

namespace Machine.Requests

variable {charge : V × V → Bool}

private theorem repeated {p : V × V} (exactKey : h.Exact)
    (silent : M.FreeLeaves charge) (seen : p ∈ past)
    (run : M.Cost h s (p :: work) xs n)
    (fresh : ∀ q ∈ xs.filter charge, q ∉ past) :
    (charge p → p ∈ h.entries s) ∧ ∃ ys spent, M.Cost h (h.record s p []) work ys spent ∧
      ys.filter charge = xs.filter charge := by
  cases run with
  | @hit _ _ old _ _ _ found later =>
    exact ⟨fun _ => exactKey old p ⟨s,found⟩ ▸ h.found found, _, _, later, rfl⟩
  | @visit _ _ _ children _ _ _ step later =>
    have free : charge p = false := Bool.eq_false_iff.mpr fun paid =>
      fresh p (List.mem_filter.mpr ⟨List.mem_cons_self,paid⟩) seen
    obtain rfl := silent p free children step
    exact ⟨by simp [free], _, _, later, by simp [free]⟩

variable [DecidableEq V]

theorem lower (exactKey : h.Exact) (space : h.Capacity cap) (silent : M.FreeLeaves charge)
    (plan : M.Requests past work requests) (run : M.Cost h s work xs n)
    (unique : (xs.filter charge).Nodup) (fresh : ∀ p ∈ xs.filter charge, p ∉ past)
    (fromPast : ∀ p ∈ h.entries s, p ∈ past) :
    (∀ p ∈ live charge past requests, p ∈ h.entries s) ∧ width charge past requests ≤ cap := by
  induction plan generalizing s xs n with
  | empty => simp [width]
  | @hit past p work rest seen _ ih =>
    obtain ⟨here, _, _, later, same⟩ := repeated exactKey silent seen run fresh
    obtain ⟨after,cost⟩ := ih later (by rwa [same]) (by rwa [same]) (by
      intro q entry
      rcases h.kept entry with rfl | earlier
      · exact seen
      · exact fromPast q earlier)
    have before : ∀ q ∈ live charge past (p :: rest), q ∈ h.entries s := by
      intro q query
      obtain ⟨⟨left, right⟩,paid⟩ := (mem_live _).mp query
      rcases List.mem_cons.mp right with rfl | more
      · exact here paid
      rcases h.kept (after q ((mem_live _).mpr ⟨⟨left,more⟩,paid⟩)) with rfl | prior
      · exact here paid
      · exact prior
    rw [width,Finset.insert_eq_of_mem seen]
    exact ⟨before, max_le (space.bounds before) cost⟩
  | @first past p work rest children unseen step _ ih =>
    cases run with
    | @hit _ _ old _ _ _ found _ =>
      exact (unseen (exactKey old p ⟨s,found⟩ ▸ fromPast old (h.found found))).elim
    | @visit _ _ _ next later _ _ alt run =>
      obtain rfl := Option.some.inj (step.symm.trans alt)
      have once : (later.filter charge).Nodup ∧ p ∉ later.filter charge := by
        cases paid : charge p with
        | true =>
          simp only [List.filter_cons, paid, ite_true, List.nodup_cons] at unique
          exact unique.symm
        | false =>
          exact ⟨by simpa [paid] using unique, by simp [paid]⟩
      obtain ⟨after,cost⟩ := ih run once.1 (by
        intro q used older
        rcases Finset.mem_insert.mp older with rfl | known
        · exact once.2 used
        · obtain ⟨inc,paid⟩ := List.mem_filter.mp used
          exact fresh q (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ inc, paid⟩) known) (by
        intro q entry
        rcases h.kept entry with rfl | before
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (fromPast q before))
      have before : ∀ q ∈ live charge past (p :: rest), q ∈ h.entries s := by
        intro q query
        obtain ⟨⟨left, right⟩,paid⟩ := (mem_live _).mp query
        have ne : q ≠ p := fun eq => unseen (eq ▸ left)
        have more := (List.mem_cons.mp right).resolve_left ne
        have liveNext := after q ((mem_live _).mpr ⟨⟨Finset.mem_insert_of_mem left,more⟩,paid⟩)
        exact (h.kept liveNext).resolve_left ne
      exact ⟨before, max_le (space.bounds before) cost⟩

theorem minimum (exactKey : h.Exact) (space : h.Capacity cap) (silent : M.FreeLeaves charge)
    (plan : M.Requests ∅ work requests) (run : M.Cost h h.start work xs n)
    (unique : (xs.filter charge).Nodup) : width charge ∅ requests ≤ cap :=
  (lower exactKey space silent plan run unique (by simp) (fun p hit => (h.empty p hit).elim)).2

end Machine.Requests
end Mettapedia.Machines.ImageAgreement
