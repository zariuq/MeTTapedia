module

public import Mettapedia.OSLF.PathMap.Trie.ZipperPolling
public import Mettapedia.OSLF.PathMap.Trie.Morphisms

/-!
# Live frame bound and explicit path materialization

At most one frame per ancestor is live. Each frame consists of an
incoming byte and a pointer into an immutable sibling list. Neither
the number of remaining siblings nor the number of results delivered
is a multiplier for the frame count. A consumer that retains all
answers should separately account for its own accumulated output.

The node budget charges polls. When paths must be materialized, the
exact additional output length is the sum of depths of emitted keys.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.Trie.ZipperPolling

open Mettapedia.Machines.Cursor.Polling

variable {V : Type}

def height (t : FTrie V) := t.cata depthAlgebra

private theorem max_all (xs : List Nat) (k : Nat) :
    k ≤ xs.foldl max k ∧ ∀ x ∈ xs, x ≤ xs.foldl max k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le,upper⟩ := ih (max k x)
    refine ⟨(le_max_left ..).trans le,?_⟩
    intro y member
    rcases List.mem_cons.mp member with rfl | m
    · exact (le_max_right ..).trans le
    · exact upper _ m

theorem child_height {cs : Children V} {v : Option V} {pair : UInt8 × FTrie V}
    (mem : pair ∈ cs) : height pair.2 < height (.node v cs) := by
  have found : height pair.2 ∈ FTrie.cataChildren depthAlgebra cs := by
    induction cs with
    | nil => cases mem
    | cons h tail ih =>
      rcases h with ⟨b,t⟩
      rw [FTrie.cataChildren]
      rcases List.mem_cons.mp mem with rfl|later
      · exact .head _
      · exact .tail _ (ih later)
  have le := (max_all _ 0).2 _ found
  change _ < 1 + (FTrie.cataChildren depthAlgebra cs).foldl max 0
  omega

def trailLimit (h : Nat) : Trail V → Prop
  | [] => True
  | (_,rest)::trail => trailLimit h trail ∧ trail.length + 1 ≤ h ∧
      ∀ p ∈ rest, trail.length + 1 + height p.2 ≤ h

def valid (h : Nat) : State V → Prop
  | .leave trail => trailLimit h trail
  | .enter t trail => trailLimit h trail ∧ trail.length + height t ≤ h

def frames : State V → Nat
  | .enter _ trail | .leave trail => trail.length

theorem trail_bound {h : Nat} {cs : Trail V} (ok : trailLimit h cs) : cs.length ≤ h := by
  rcases cs with _ | ⟨⟨b,r⟩,tl⟩
  · exact Nat.zero_le _
  · exact ok.2.1

theorem below_bound {h : Nat} {trail : Trail V} {cs : Children V}
    (ok : trailLimit h trail) (bound : ∀ p ∈ cs, trail.length+1+height p.2 ≤ h) :
    valid h (below trail cs) := by
  cases cs with
  | nil => exact ok
  | cons x xs =>
    obtain ⟨b,t⟩ := x
    have le : trail.length+1+height t ≤ h := bound _ (.head _)
    exact ⟨⟨ok,by omega,fun y e => bound _ (.tail _ e)⟩,le⟩

theorem preserved {h : Nat} {s : State V} (ok : valid h s) : valid h (pull s).2 := by
  rcases s with ⟨_|⟨_|v,cs⟩,trail⟩ | (_|⟨⟨b,rest⟩,trail⟩)
  · exact ok.1
  · refine below_bound ok.1 ?_
    intro p hp
    have le := ok.2
    have := child_height (v := none) hp
    omega
  · refine below_bound ok.1 ?_
    intro p hp
    have le := ok.2
    have := child_height (v := some v) hp
    omega
  · exact ok
  · exact below_bound ok.1 ok.2.2

theorem space_bound (t : FTrie V) (polls : Nat) :
    frames ((fun s => (pull s).2)^[polls] (start t)) ≤ height t := by
  have inv : valid (height t) ((fun s => (pull s).2)^[polls] (start t)) := by
    induction polls with
    | zero => exact ⟨trivial,by simp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact preserved ih
  generalize (fun s => (pull s).2)^[polls] (start t) = s at *
  cases s with
  | enter _ trail => exact trail_bound inv.1
  | leave trail => exact trail_bound inv

/-- Count emitted path bytes independently of output buffering. -/
def keyBytes (s : State V) : Nat :=
  ((visible s).map fun x => x.1.length).sum

theorem key_charge (s : State V) :
    keyBytes s =
      (match (pull s).1 with | .item _ => frames s | _ => 0) + keyBytes (pull s).2 := by
  rcases s with ⟨_|⟨_|v,cs⟩,trail⟩ | (_|⟨⟨b,rest⟩,trail⟩)
  · simp [keyBytes,visible,pull,FTrie.entries]
  · simp only [keyBytes,pull,after_children,Nat.zero_add]
    rfl
  · simp only [keyBytes,pull,after_children]
    simp only [visible,FTrie.entries,List.singleton_append,
      prepend,List.map_cons,List.sum_cons,List.append_nil,frames,path,List.length_reverse,List.length_map]
  · simp [keyBytes,pull]
  · simp only [keyBytes,pull,after_children,Nat.zero_add]
    rfl

end Mettapedia.OSLF.PathMap.Trie.ZipperPolling
