module

public import Mettapedia.Machines.OccupancyStorage
public import Mettapedia.Machines.OccupancySchedule

/-!
# Word boundaries, capacity, reuse and aborted edits
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SparseOccupancy.Controls

theorem empty (n : Nat) : (Index.empty 5).scan n = [] := by
  rw [Index.exact_scan (Index.empty_exact 5)]
  simp [reference]

theorem dense : Word.bits (BitVec.allOnes 64) = List.range 64 := by
  rw [Word.scan]
  apply List.filter_eq_self.mpr
  intro i m
  rw [BitVec.getLsbD_allOnes]
  exact decide_eq_true (List.mem_range.mp m)

def edges : List (Nat × Bool) :=
  [(63,true),(64,true),(4095,true),(4096,true),(65,true),(64,false),(4096,false)]

def flags := edges.foldl (fun (f : Flags) p => Function.update f p.1 p.2) (fun _ => false)
def index := edges.foldl (fun x p => x.set p.1 p.2) (Index.empty 2)

theorem exact_edges : index.Exact flags :=
  Index.set_many (Index.empty_exact 2) edges

/-- Deleting 64 leaves a sibling in the same word. Deleting 4096
empties a whole subtree. The visit sees each surviving slot once. -/
theorem crossed : index.scan 4097 = [63,65,4095] := by
  apply (index.ordered _).eq_of_mem_iff (by decide)
  intro j
  rw [Index.mem exact_edges]
  simp [flags,edges,Function.update_apply]
  omega

theorem no_stale_summary :
    match index with
    | .top _ => False
    | .layer _ above => above.scan (ProducerBitmapLayout.wordsFor 4097) = [0,1,63] := by
  have good : index.Valid 4097 flags := by
    refine ⟨exact_edges,?_,?_⟩
    · intro i
      simp [flags,edges,Function.update_apply]
      omega
    · have h : index.height = 3 := by
        simp only [index,edges,List.foldl_cons,List.foldl_nil,Index.set_height]
        rfl
      rw [Index.capacity,h]
      decide
  have list := crossed
  generalize index = x at good list ⊢
  cases x with
  | top row =>
    have small := good.fits
    simp [Index.capacity,Index.height] at small
  | layer row above =>
    apply (above.ordered _).eq_of_mem_iff (by decide)
    intro j
    rw [Index.Valid.precise good,list]
    simp [eq_comm]

def firstWord := (Index.empty 0).set 63 true

theorem grew :
    (firstWord.push 64 true).height = 2 ∧
    (firstWord.push 64 true).scan 65 = [63,64] := by
  have h : firstWord.Valid 64 (Function.update (fun _ => false) 63 true) := by
    refine ⟨Index.set_exact (Index.empty_exact 0) _ _,?_,?_⟩
    · simp [Bounded,Function.update_apply]
    · simp [firstWord,Index.capacity,Index.set_height,Index.empty,Index.height]
  constructor
  · rw [Index.push,Index.set_height,Index.reserveOne,ite_eq_right,Index.raised]
    · rw [firstWord,Index.set_height]
      rfl
    · simp [firstWord,Index.capacity,Index.set_height,Index.empty,Index.height]
  · apply (Index.ordered _ _).eq_of_mem_iff (by decide)
    intro j
    rw [Index.mem (h.push true).correct]
    simp [Function.update_apply]
    omega

/-- Truncating the logical length alone can hide a stale bit that
will reappear on growth. A fresh index clears it. -/
theorem stale :
    firstWord.scan 0 = [] ∧ firstWord.scan 64 = [63] ∧ (Index.empty 0).scan 64 = [] := by
  have h := Index.set_exact (Index.empty_exact 0) 63 true
  rw [firstWord,Index.exact_scan h,Index.exact_scan h,Index.exact_scan (Index.empty_exact 0)]
  decide +kernel

open Storage

def aliases : List (Edit Nat) := [.reserve true (some 17),.reserve true (some 17)]
def cleared := aliases ++ [.write 0 none]
def recycled := cleared ++ [.write 0 (some 42)]

def ids (changes : List (Edit Nat)) :=
  let s := commit initial changes
  s.index.scan s.size

theorem ids_correct (updates : List (Edit Nat)) :
    ids updates = reference (commit initial updates).size
      (Retention.active (commit initial updates).lookup) :=
  (Storage.start.commit updates).scans.1

theorem reuse :
    ids aliases = [0,1] ∧ ids cleared = [1] ∧ ids recycled = [0,1] ∧
    (commit initial recycled).lookup 0 = some 42 ∧
    (commit initial recycled).lookup 1 = some 17 ∧
    ids (recycled ++ [.reset]) = [] := by
  rw [ids_correct,ids_correct,ids_correct,ids_correct]
  decide +kernel

theorem dense_changes_order : (commit initial aliases).dense = [1,0] ∧ ids aliases = [0,1] := by
  rw [ids_correct]
  decide +kernel

theorem aborted :
    let s := commit initial aliases
    commit s [.write 0 none,.reserve false (some 29),.reset] = s :=
  rollback _ [.write 0 none] [.reset] _

end Mettapedia.Machines.SparseOccupancy.Controls
