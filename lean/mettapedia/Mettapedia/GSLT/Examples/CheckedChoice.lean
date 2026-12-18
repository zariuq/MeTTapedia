module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.FrontierProposals
public import Mettapedia.GSLT.Compilation.Correctness.SelectedObservations

/-!
# A pruned reply, a lost loop and a checked fallback

Interpret a returned state as the next request. At 0, the first
alternative returns 1. Later alternatives return 2 and 0. At 3 a
second alternative can also return 1. Keeping the first occurrence
therefore changes both successor and predecessor tests, even at
states where the restricted relation still has an edge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Examples.CheckedChoice

open Mettapedia.GSLT.Compilation.Hosting.Premises
open BranchReplay ReturnReplay
open Mettapedia.GSLT.Compilation.Correctness.SelectedObservations
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search (Space)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.IndexedOperational

def facts (rows : Nat → List Nat) : Space Nat Nat where
  unfold q := (rows q).map Sum.inl

theorem fact_iff (rows : Nat → List Nat) (q v : Nat) :
    (program (facts rows)).leastModel q v ↔ v ∈ rows q := by
  rw [← CallReturn.Program.consequence_leastModel]
  constructor
  · rintro ⟨i,_,⟨t,slot,rfl⟩,ok⟩
    obtain ⟨a,yes,rfl⟩ := Option.map_eq_some_iff.mp
      (show (rows q)[i]?.map Sum.inl = some t by simpa [facts] using slot)
    change a = v at ok
    exact ok ▸ List.mem_of_getElem? yes
  · intro mem
    obtain ⟨i,slot⟩ := List.mem_iff_get.mp mem
    exact ⟨i.val,_,⟨.inl v,by simp [facts,i.isLt,← slot],rfl⟩,rfl⟩

def menu (x : Nat) : List Nat :=
  if x = 0 then [1,2,0] else if x = 3 then [4,1] else []

abbrev calls := facts menu
abbrev raw := (program calls).leastModel

def firstOnly (ms : List (Move Nat Nat Nat)) : Bool :=
  (ms.filterMap Move.entry?).all (fun i => decide (i < 1))

abbrev kept := accepted (reader calls) #[] (fun _ _ => 1) (fun _ => firstOnly)

theorem kept_iff (x y : Nat) :
    kept x y ↔ (x = 0 ∧ y = 1) ∨ (x = 3 ∧ y = 4) := by
  have crop : initial calls 1 = facts (fun q => (menu q).take 1) := by
    simp [initial,calls,facts,List.map_take]
  unfold kept firstOnly
  rw [initial_iff,crop,fact_iff]
  by_cases a : x = 0
  · simp [a,menu]
  · by_cases b : x = 3 <;> simp [menu,a,b]

theorem universal_successors :
    kept 0 1 ∧ allNext (test kept (· = 1)) (0 : Nat) ∧ ¬allNext (test raw (· = 1)) (0 : Nat) := by
  refine ⟨(kept_iff ..).mpr (.inl ⟨rfl,rfl⟩),?_,?_⟩
  · intro y h
    change @Eq Nat y 1
    simpa using (kept_iff ..).mp h
  · intro all
    have wrong : 2 = 1 := all (2 : Nat) ((fact_iff menu 0 2).mpr (by simp [menu]))
    contradiction

theorem universal_predecessors :
    kept 0 1 ∧ semanticBox (theory kept) (test kept (· = 0)) (1 : Nat) ∧
      ¬semanticBox (theory raw) (test raw (· = 0)) (1 : Nat) := by
  refine ⟨(universal_successors).1,(gsltBox_spec ..).mpr ?_,?_⟩
  · intro x edge
    change @Eq Nat x 0
    simpa using (kept_iff ..).mp edge
  · intro all
    have wrong : 3 = 0 := (gsltBox_spec ..).mp all (3 : Nat) ((fact_iff menu 3 1).mpr (by simp [menu]))
    contradiction

private theorem confined {x y : (theory kept).Term} (path : (theory kept).MultiStep x y) :
    x = (0 : Nat) ∨ x = (1 : Nat) → y = (0 : Nat) ∨ y = (1 : Nat) := by
  induction path with
  | refl => exact id
  | step edge _ ih =>
    rintro (rfl | rfl)
    · exact ih (.inr (universal_successors.2.1 _ edge))
    · have impossible := (kept_iff ..).mp edge
      simp at impossible

theorem lost_reach :
    semanticReach (theory raw) (test raw (· = 2)) (0 : Nat) ∧
      ¬semanticReach (theory kept) (test kept (· = 2)) (0 : Nat) := by
  refine ⟨⟨(2 : Nat),.step ((fact_iff menu 0 2).mpr (by simp [menu])) (.refl _),rfl⟩,?_⟩
  rintro ⟨y,path,hit⟩
  change y = (2 : Nat) at hit
  have confined := confined path (.inl rfl)
  rw [hit] at confined
  exact (by decide : ¬((2 : Nat) = 0 ∨ 2 = 1)) confined

theorem removed_loop :
    Acc (flip kept) 0 ∧ ¬Acc (flip raw) 0 ∧
    mustReach (test kept (· = 1)) (0 : Nat) ∧ ¬mustReach (test raw (· = 1)) (0 : Nat) := by
  have loop : raw 0 0 := (fact_iff ..).mpr (by simp [menu])
  obtain ⟨edge,only,_⟩ := universal_successors
  refine ⟨.intro _ ?_,not_acc_iff_exists_descending_chain.mpr
    ⟨fun _ => 0,rfl,fun _ => loop⟩,.progress ⟨(1 : Nat),edge⟩ (fun y step => .hit (only y step)),?_⟩
  · intro y move
    have reached : y = 1 := only y move
    subst y
    refine .intro _ fun z step => ?_
    have impossible := (kept_iff ..).mp step
    simp at impossible
  · intro must
    exact ((InevitableObservation.maximal_runs_iff (step := raw) (goal := (· = 1)) 0).mp must).1
      ⟨fun _ => 0,rfl,fun _ => ⟨by simp,loop⟩⟩

abbrev offer (value i : Nat) : Proposal Nat Nat Nat Stop := .ok [.enter i,.yield value]

def run := functional (Reason := Stop) (reader calls) #[] (fun _ _ => 1) 0 firstOnly

/-- Declining and claiming an incorrect endpoint both require a fresh
base proof. An interrupted or withheld call cannot use that escape. -/
theorem fallback :
    run (.ok none) (fun _ => offer 1 0) = .checked 1 [.enter 0,.yield 1] 2 ∧
    run (.ok (some (2,[.enter 0,.yield 1]))) (fun _ => offer 1 0) =
      .checked 1 [.enter 0,.yield 1] 2 ∧
    run (.ok (some (2,[.enter 1,.yield 2]))) (fun _ => offer 1 0) = .withheld ∧
    run (.error .pending) (fun _ => offer 1 0) = .refused .pending ∧
    run (.ok none) (fun _ => offer 9 0) = .invalid := by
  decide +kernel

/-- Even exhaustive failure of a goal cannot introduce a positive
answer to that goal. A rule for a separate negative claim would have
to be part of the presentation. -/
theorem no_success_from_failure :
    inspect calls .dfs 1 1 (fun _ => true) = .refused .exhausted ∧
      ∀ (fast : Claim Nat Nat Nat Stop) backup v ms n,
        functional (reader calls) #[] (fun _ _ => 1) 1 (fun _ => true) fast backup ≠
          .checked v ms n := by
  have stopped : inspect calls .dfs 1 1 (fun _ => true) = .refused .exhausted := by decide +kernel
  refine ⟨stopped,fun fast backup v ms n yes => ?_⟩
  exact no_answer _ _ _ _ _ stopped ⟨v,functional_sound _ _ _ _ _ _ _ (empty calls) yes⟩

#print axioms universal_successors
#print axioms universal_predecessors
#print axioms lost_reach
#print axioms removed_loop
#print axioms fallback
#print axioms no_success_from_failure

end Mettapedia.GSLT.Examples.CheckedChoice
