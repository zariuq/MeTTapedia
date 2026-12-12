module

public import Mettapedia.GSLT.Control.StructuralContractionFrontiers

/-! # Finite derivations before and after hiding administrative steps -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues
variable {V : TermView} {E : Type} {s : Strategy V E} {scan : Scanner V E}

theorem Silent.as_run {q z n} (block : Silent s scan q n z) (accurate : Accurate s scan) :
    Runs s q [] z := by
  induction block with
  | nil => exact .nil
  | cons only _ ih => exact Runs.cons (w := []) ((next_iff accurate ..).mp (only ▸ List.mem_cons_self)) ih

theorem Silent.strip {q z n} (block : Silent s scan q n z) (accurate : Accurate s scan) {w v}
    (path : Runs s q w (.ret v [])) : Runs s z w (.ret v []) := by
  induction block generalizing w with
  | nil => exact path
  | cons only _ ih =>
    cases path with
    | nil => simp [next] at only
    | cons first tail =>
      have mem := (next_iff accurate ..).mpr first
      rw [only,List.mem_singleton] at mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj mem
      exact ih tail

inductive GuestRun (s : Strategy V E) (scan : Scanner V E) (accurate : Accurate s scan)
    (orders : ∀ c, (s.demand c).Nodup) : {q : State V // Safe q} → List E → V.Term → Prop where
  | value {q v} (final_ : settleGuest s scan accurate orders q = .value v) : GuestRun s scan accurate orders q [] v
  | fire {q rows x r y v} (branch : settleGuest s scan accurate orders q = .branches rows)
      (member : (x,r) ∈ rows) (tail : GuestRun s scan accurate orders r y v) :
      GuestRun s scan accurate orders q (x ++ y) v

variable {accurate : Accurate s scan} {orders : ∀ c, (s.demand c).Nodup}

theorem GuestRun.raw {q w v} (run : GuestRun s scan accurate orders q w v) : Runs s q.1 w (.ret v []) := by
  induction run with
  | @value q v final_ =>
    obtain ⟨z,n,block,boundary⟩ := settleGuest_spec s scan accurate orders q
    rw [final_] at boundary
    obtain rfl : z = .ret v [] := boundary
    exact block.as_run accurate
  | @fire q rows x r y v front member _ ih =>
    obtain ⟨z,n,block,boundary⟩ := settleGuest_spec s scan accurate orders q
    rw [front] at boundary
    have mem : (x,r.1) ∈ next s scan z := boundary.2.2 ▸ List.mem_map_of_mem (f := fun i => (i.1,i.2.val)) member
    exact (block.as_run accurate).append (.cons ((next_iff accurate ..).mp mem) ih)

theorem GuestRun.of_raw {q : {q : State V // Safe q}} {w v} (run : Runs s q.1 w (.ret v [])) :
    GuestRun s scan accurate orders q w v := by
  obtain ⟨z,n,block,boundary⟩ := settleGuest_spec s scan accurate orders q
  have rest := block.strip accurate run
  cases front : settleGuest s scan accurate orders q with
  | value u =>
    rw [front] at boundary
    obtain rfl : z = .ret u [] := boundary
    cases rest with
    | nil => exact .value front
    | cons edge _ => cases edge
  | branches rows =>
    rw [front] at boundary
    cases rest with
    | nil => cases boundary.1
    | @cons _ r _ x y edge more =>
      have here := (next_iff accurate ..).mpr edge
      obtain ⟨⟨prefix_,next_⟩,atRow,same⟩ := List.mem_map.mp (boundary.2.2.symm ▸ here)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      have positive : 0 < prefix_.length := by
        cases prefix_ with
        | nil => exact (boundary.2.1 _ here).elim
        | cons => simp
      exact .fire front atRow (GuestRun.of_raw (q := next_) more)
termination_by w.length
decreasing_by simp_all

end Mettapedia.GSLT.Control.StructuralValues
