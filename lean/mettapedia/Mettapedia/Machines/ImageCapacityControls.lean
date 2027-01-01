module

public import Mettapedia.Machines.TwoProbeImages
public import Mettapedia.Machines.ImageOnlineWork
public import Mettapedia.Machines.ImageReuseControls

/-!
# The cost of collisions on a suspended substitution

The left term has a hole filled by one argument. The right term
already contains the value. The child of the root occurs twice.
Changing the placement of retained pairs changes how many visits
will settle the comparison, but never changes a successful answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Controls.Capacity

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed.BindingTrees
open TwoProbe Reuse

local instance : DecidableEq Tree := fun a b =>
  decidable_of_iff (SingleSort.encode a = SingleSort.encode b) SingleSort.encode_injective.eq_iff
local instance : DecidableEq Input := fun a b =>
  decidable_of_iff (descriptor a = descriptor b) descriptor_injective.eq_iff

abbrev Key := Input × Input
abbrev M := Images.machine (H := Nat)

def chain : Nat → Tree → Tree
  | 0, t => t
  | n+1, t => beneath 0 (chain n t)

def item (n : Nat) : Key :=
  (openOne (chain n (.idx 0)) (leaf 6), plain (chain n (leaf 6)))

def root (n : Nat) : Key :=
  (openOne (twice (chain n (.idx 0))) (leaf 6), plain (twice (chain n (leaf 6))))

def requests (n : Nat) := root n :: ((List.range (n+1)).reverse.map item ++ [item n])

theorem terminal : M.Requests ∅ [root 0] (requests 0) := by
  refine .first (children := [item 0, item 0]) (by decide) rfl ?_
  refine .first (children := []) (by decide +kernel) rfl ?_
  exact .hit (by decide +kernel) (.empty _)

theorem chain_three : M.Requests ∅ [root 3] (requests 3) := by
  refine .first (children := [item 3, item 3]) (by decide) rfl ?_
  refine .first (children := [item 2]) (by decide +kernel) rfl ?_
  refine .first (children := [item 1]) (by decide +kernel) rfl ?_
  refine .first (children := [item 0]) (by decide +kernel) rfl ?_
  refine .first (children := []) (by decide +kernel) rfl ?_
  exact .hit (by decide +kernel) (.empty _)

def allKeys (_ : Key) := true
def internal := charged M.edges

/-- Two visits to one terminal have the same cost as a visit and
a hit. They do have a different count of distinct expansions. -/
theorem leaves :
    width allKeys ∅ (requests 0) = 1 ∧ width internal ∅ (requests 0) = 0 ∧
    M.walk (memos 0) 2 3 [] [root 0] = true := by decide +kernel

theorem one_useful_entry :
    width allKeys ∅ (requests 3) = 1 ∧ width internal ∅ (requests 3) = 1 := by decide +kernel

def collide : Routes Key (Fin 4) := ⟨fun _ => 0, fun _ => 1⟩
def distribute : Routes Key (Fin 4) :=
  ⟨fun q => if q = item 3 then 2 else 0, fun q => if q = item 3 then 3 else 1⟩

def trial (route : Routes Key (Fin 4)) (delay fuel : Nat) :=
  let cache := policy route internal delay
  M.walk cache 2 fuel cache.start [root 3]

/-- The third internal comparison can evict the only key wanted
again. The second probe then retains the middle comparison. -/
theorem conflicting :
    trial distribute 0 6 = true ∧ trial collide 0 6 = false ∧ trial collide 0 7 = true ∧
    trial distribute 7 6 = false ∧ trial distribute 7 9 = true := by decide +kernel

theorem hit_and_evict :
    let b := put collide (fun _ => none) (item 3)
    let c := put collide b (item 2)
    let d := put collide c (item 1)
    probe collide c (item 3) ∧ probe collide c (item 2) ∧
      ¬probe collide d (item 3) ∧ probe collide d (item 2) ∧ probe collide d (item 1) := by
  decide +kernel

theorem equal_images :
    M.read (root 3).1 = M.read (root 3).2 :=
  M.attempt_sound (policy collide internal 0) ((exact_keys collide internal 0).safe M)
    (space := 2) (fuel := 7) conflicting.2.2.1

theorem distinct_images :
    M.walk (policy collide allKeys 0) 2 16 (policy collide allKeys 0).start
      [(openOne (twice (.idx 0)) (leaf 4),plain (twice (leaf 8)))] = false ∧
    Images.read (openOne (twice (.idx 0)) (leaf 4)) ≠ Images.read (plain (twice (leaf 8))) := by
  decide +kernel

/-- The measured stack of two is sufficient even with only one
stored pair. Neither an extra table slot nor a larger stack can
compensate for a shortage of the other at the six-visit optimum. -/
theorem six_visits (cap stack : Nat) :
    (∃ (S : Type) (cache : History Input S), cache.Exact ∧ cache.Capacity cap ∧
      M.walk cache stack 6 cache.start [root 3] = true) ↔ 1 ≤ cap ∧ 2 ≤ stack := by
  have room : M.peak ∅ [root 3].length (requests 3) = 2 := by decide +kernel
  have width_eq : width (charged M.edges) ∅ (requests 3) = 1 := one_useful_entry.2
  have answer := chain_three.optimal_iff (cap := cap) (space := stack)
  rw [room,width_eq] at answer
  exact answer

theorem at_least_six {S : Type} {cache : History Input S} {stack fuel : Nat}
    (exactKey : cache.Exact) (ok : M.walk cache stack fuel cache.start [root 3] = true) :
    6 ≤ fuel :=
  chain_three.least_fuel exactKey ok

/-- Two keys can occupy one cell at different times. Storing both
together, or storing every node ever reached, is unnecessary. -/
theorem intervals :
    width (fun _ : Nat => true) ∅ [0,1,1,2,2,3] = 1 ∧
    width (fun _ : Nat => true) ∅ [0,1,2,1,2,3] = 2 := by decide +kernel

section UnknownContinuation

/-- Two successive suspended comparisons. The caller follows by
asking for one of them again, without saying which in advance. -/
def other (n : Nat) : Key :=
  (openOne (chain n (.idx 0)) (leaf 8), plain (chain n (leaf 8)))

def shared := [item 1, item 0, other 1, other 0]
def askLeft := shared ++ [item 1]
def askRight := shared ++ [other 1]
def choices := [askLeft, askRight]

theorem left_plan : M.Requests ∅ [item 1,other 1,item 1] askLeft := by
  refine .first (children := [item 0]) (by decide) rfl ?_
  refine .first (children := []) (by decide +kernel) rfl ?_
  refine .first (children := [other 0]) (by decide +kernel) rfl ?_
  refine .first (children := []) (by decide +kernel) rfl ?_
  exact .hit (by decide +kernel) (.empty _)

theorem right_plan : M.Requests ∅ [item 1,other 1,other 1] askRight := by
  refine .first (children := [item 0]) (by decide) rfl ?_
  refine .first (children := []) (by decide +kernel) rfl ?_
  refine .first (children := [other 0]) (by decide +kernel) rfl ?_
  refine .first (children := []) (by decide +kernel) rfl ?_
  exact .hit (by decide +kernel) (.empty _)

theorem possible : M.Covers choices := by
  intro qs h
  simp only [choices,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_, left_plan⟩
  · exact ⟨_, right_plan⟩

theorem one_if_known :
    width internal ∅ askLeft = 1 ∧ width internal ∅ askRight = 1 := by decide +kernel

theorem both_if_unknown (cap : Nat) :
    (∃ (S : Type) (cache : History Input S), cache.Exact ∧ cache.Capacity cap ∧
      M.OptimalOn choices cache) ↔ 2 ≤ cap := by
  rw [Machine.uniform_minimum possible]
  constructor
  · intro bound
    have both : (Forecast.required internal (∅ ∪ shared.toFinset)
        (shared.foldl Forecast.advance choices)).card = 2 := by decide +kernel
    exact both ▸ bound shared
  · intro large prior
    have cover : Forecast.required internal (∅ ∪ prior.toFinset)
        (prior.foldl Forecast.advance choices) ⊆ {item 1, other 1} := by
      intro q needed
      obtain ⟨_,paid,more,found,used⟩ := (Forecast.required_iff _).mp needed
      have which := Forecast.after.mp found
      have fromList : q ∈ prior ++ more := List.mem_append_right _ used
      have keys : ∀ a ∈ choices.flatten, internal a → a ∈ ({item 1,other 1} : Finset Key) := by
        decide +kernel
      exact keys q (List.mem_flatten.mpr ⟨_,which,fromList⟩) paid
    have size : ({item 1,other 1} : Finset Key).card = 2 := by decide +kernel
    exact le_trans (Finset.card_le_card cover) (by rwa [size])

end UnknownContinuation

end Mettapedia.Machines.ImageAgreement.Controls.Capacity
