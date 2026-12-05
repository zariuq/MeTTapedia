module
public import Mathlib.Data.Finset.Basic

/-! Backwards closure on a finite list whose dependencies refer to earlier rows. -/
@[expose] public section
namespace Mettapedia.Logic.TierZero.ChronologicalClosure
universe u
variable {α : Type u} (parents : α → List Nat)

def Earlier (pc : Nat) : List α → Prop
  | [] => True
  | n :: rest => (∀ i ∈ parents n, i < pc) ∧ Earlier (pc+1) rest

def Closed (s : Finset Nat) (pc : Nat) : List α → Prop
  | [] => True
  | n :: rest => (pc ∈ s → ∀ i ∈ parents n, i ∈ s) ∧ Closed s (pc+1) rest

def live (wanted : Finset Nat) (pc : Nat) : List α → Finset Nat
  | [] => wanted
  | n :: rest =>
    let s := live wanted (pc+1) rest
    if pc ∈ s then s ∪ (parents n).toFinset else s

private theorem extend_closed (extra s : Finset Nat) (pc : Nat) (ns : List α)
    (early : ∀ i ∈ extra, i < pc) (h : Closed parents s pc ns) : Closed parents (s ∪ extra) pc ns := by
  induction ns generalizing pc with
  | nil => trivial
  | cons n rest ih =>
    refine ⟨?_,ih _ (fun i m => Nat.lt_succ_of_lt (early i m)) h.2⟩
    intro m i mem
    rcases Finset.mem_union.mp m with orig | impossible
    · exact Finset.mem_union_left _ (h.1 orig i mem)
    · exact (Nat.lt_irrefl _ (early pc impossible)).elim

theorem least_closed (wanted : Finset Nat) (pc : Nat) (ns : List α) (valid : Earlier parents pc ns) :
    wanted ⊆ live parents wanted pc ns ∧ Closed parents (live parents wanted pc ns) pc ns ∧
      ∀ s, wanted ⊆ s → Closed parents s pc ns → live parents wanted pc ns ⊆ s := by
  induction ns generalizing pc with
  | nil => exact ⟨Finset.Subset.rfl,trivial,fun _ h _ => h⟩
  | cons n rest ih =>
    obtain ⟨has,closed,least⟩ := ih _ valid.2
    by_cases keep : pc ∈ live parents wanted (pc+1) rest
    · simp only [live,keep,↓reduceIte]
      refine ⟨Finset.Subset.trans has Finset.subset_union_left,⟨?_,?_⟩,?_⟩
      · intro _ i m; exact Finset.mem_union_right _ (List.mem_toFinset.mpr m)
      · exact extend_closed parents _ _ _ _ (fun i m => Nat.lt_succ_of_lt (valid.1 i (List.mem_toFinset.mp m))) closed
      · intro s w h; apply Finset.union_subset
        · exact least s w h.2
        · intro i hi; exact h.1 (least s w h.2 keep) i (List.mem_toFinset.mp hi)
    · simp only [live,keep,↓reduceIte]
      exact ⟨has,⟨fun h => (keep h).elim,closed⟩,fun s w h => least s w h.2⟩

end Mettapedia.Logic.TierZero.ChronologicalClosure
