module

public import Mettapedia.Machines.TIsa.Places.Preload
public import Mettapedia.Machines.TIsa.FrameForecast

/-!
# When a ranked frame bank can coexist with delayed reads

The ranked selection over fixed frame slots has a particularly
simple instance for region bases. With a fixed cost of one, the
sorted algorithm makes a legal sequence of the greedy choices.
The installation also has to protect every register which a
pending address, condition or masked value can still read.

The estimate governs allocation. The physical result agrees with
the resident semantics even on calls for which the estimate was
poor. Its price bound counts successful frame reads and slot costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop


open Mettapedia.Machines ResourceSelection

namespace Bases

variable {P F A : Type} [DecidableEq P]

theorem ranked_pick [DecidableEq A] (reads : A → ℕ) {items : List A} (slots : List P)
    (fresh : items.Nodup) (hot : items.Pairwise (fun i j => reads j ≤ reads i)) :
    Pick (saved reads) slots.length items.toFinset
      (ResourceSelection.choose reads (fun _ => 1) items slots).kept := by
  induction items generalizing slots with
  | nil =>
    cases slots <;> exact .stop (by intro i hi; simp at hi)
  | cons i rest ih =>
    cases slots with
    | nil => exact .full
    | cons j slots =>
      obtain ⟨unused,distinct⟩ := List.nodup_cons.mp fresh
      obtain ⟨best,order⟩ := List.pairwise_cons.mp hot
      rw [ResourceSelection.choose,List.toFinset_cons]
      split
      · next good =>
        refine .take (x := i) (Finset.mem_insert_self ..) ((worth_iff _ _).mpr good) ?_ ?_
        · intro x member
          rcases Finset.mem_insert.mp member with rfl | inRest
          · exact le_rfl
          exact Nat.sub_le_sub_right (best x (List.mem_toFinset.mp inRest)) 1
        · rw [Finset.erase_insert (by simpa using unused)]
          exact ih slots distinct order
      · next bad =>
        apply Pick.stop
        intro x member
        rcases Finset.mem_insert.mp member with rfl | inRest
        · unfold saved; omega
        · have := best x (List.mem_toFinset.mp inRest)
          unfold saved
          omega

/-- Preloading writes only the selected cells. The resource check is
on the entire old view, including its nonlocal dependencies. -/
def mounted (L : FrameRegisters.Layout P) (s : State) (m : Frame P F) : Frame P F :=
  {m with cpu := {m.cpu with reg := FrameRegisters.preload L s m.cpu.reg}}

theorem mount {L : FrameRegisters.Layout P} {plan : Plan FrameRegisters.Slot P}
    {a : Edge P F} {s : State} {m : Frame P F} (ready : Fits a s m)
    (layout : FrameRegisters.Implements plan L)
    (room : ∀ i ∈ a.live, ∀ p ∈ plan.used, Key.reg p ∉ (a.layout i).uses m.cpu) :
    Fits a s (mounted L s m) ∧ FrameRegisters.Holds L s (mounted L s m).cpu.reg := by
  refine ⟨⟨?_,ready.regions,ready.frame,ready.memory,ready.budget,ready.spent⟩,
    FrameRegisters.ready (layout.coherent s) _⟩
  intro i hi
  have fixed : Fixed m.cpu (mounted L s m).cpu ((a.layout i).uses m.cpu) := by
    intro k present
    cases k with
    | byte | flag => rfl
    | reg p =>
      exact Eq.symm (FrameRegisters.untouched L s m.cpu.reg p
        (fun slot hit => room i hi p ((layout.physical p).mp ⟨slot,hit⟩) present) _)
  exact ((a.layout i).frame fixed).1.symm.trans (ready.words i hi)

/-- Two models of the run with one and the same initial physical
bank. Only the resident model carries counters. -/
theorem coexist {ops : A → Block} {a b r : Edge P F} {t : RegionCode P F} {s m}
    {keys : List FrameRegisters.Slot} {pool : List P} {c : Stmt}
    (placed : Emits ops r c.toStore a b b t) (ready : Fits a s m)
    (distinct : keys.Nodup) (positions : pool.Nodup) (stable : (21 : FrameRegisters.Slot) ∉ keys)
    (hot : keys.Pairwise (fun i j => FrameRegisters.estimate c j ≤ FrameRegisters.estimate c i))
    (spare : ∀ i ∈ a.live, ∀ p ∈ pool, Key.reg p ∉ (a.layout i).uses m.cpu) :
    let gain := FrameRegisters.estimate c
    let plan := ResourceSelection.choose gain (fun _ => 1) keys pool
    Pick (saved gain) pool.length keys.toFinset plan.kept ∧
    ∃ L, FrameRegisters.Implements plan L ∧ Fits a s (mounted L s m) ∧
      (∃ start : FrameRegisters.Resident L (mounted L s m).cpu.reg,
        start.core = s ∧ start.calls = (fun _ => 0) ∧
        Matches b r ((FrameRegisters.executeFrom start c).map FrameRegisters.Resident.core)
          (t pass (mounted L s m))) ∧
      (∀ (fee : P → ℕ) q, Feasible keys.toFinset pool.toFinset q →
        (FrameRegisters.cost keys.toFinset s c fee plan : ℤ) - FrameRegisters.cost keys.toFinset s c fee q ≤
          error keys.toFinset (FrameRegisters.calls s c) gain + error pool.toFinset fee (fun _ => 1)) := by
  intro gain plan
  have best := FrameRegisters.estimated_best distinct positions hot
  obtain ⟨e⟩ := best.1.assignment
  have absent : (21 : FrameRegisters.Slot) ∉ plan.kept :=
    fun m => stable (List.mem_toFinset.mp (best.1.values m))
  let L := FrameRegisters.assign e absent
  have ok : FrameRegisters.Implements plan L := FrameRegisters.realization e absent
  obtain ⟨fit,lookup⟩ := mount ready ok
    (fun i hi p hp => spare i hi p (List.mem_toFinset.mp (best.1.positions hp)))
  refine ⟨ranked_pick gain pool distinct hot,L,ok,fit,⟨⟨s,fun _ => 0,lookup⟩,rfl,rfl,?_⟩,
    fun _ _ h => FrameRegisters.penalty best h⟩
  rw [FrameRegisters.forget]
  exact placed.ordinary fit

end Bases

end Mettapedia.Machines.TIsa.Places
