module

public import Mettapedia.Machines.BinderDemand

/-!
# Effect of changing the size of one supplied argument

Adding one unary node to a supplied term adds one node to the
unshared result for every occurrence of its slot, at any binder
depth. The external read count will instead charge each slot once.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Images (count countFields)

variable {H : Type}

def wrap (h : H) (x : Term H) : Term H := .node h (.cons 0 x .nil)

def enlarge (h : H) (σ : Nat → Term H) (i : Nat) :=
  Function.update σ i (wrap h (σ i))

theorem lifted_wrap (h : H) (x : Term H) (d : Nat) :
    count (Term.lift 0 d (wrap h x)) = count (Term.lift 0 d x) + 1 := by
  simp [wrap,Term.lift,Term.Fields.lift,count,countFields]

mutual
  theorem enlarged (h : H) (σ : Nat → Term H) (i : Nat) : ∀ p : Plan H,
      count (run (enlarge h σ i) p) = count (run σ p) + (requests p).count i
    | .keep _ => by simp [run,requests]
    | .argument j d => by
      by_cases same : j = i
      · subst j
        simp [run,enlarge,lifted_wrap,requests]
      · simp [run,enlarge,same,requests]
    | .rebuild _ ps => by
      rw [run,run,requests,count,count,enlarged_fields h σ i ps]
      omega

  theorem enlarged_fields (h : H) (σ : Nat → Term H) (i : Nat) : ∀ ps : Parts H,
      countFields (runFields (enlarge h σ i) ps) =
        countFields (runFields σ ps) + (fieldRequests ps).count i
    | .nil => by simp [runFields,fieldRequests]
    | .cons n p ps => by
      rw [runFields,runFields,countFields,countFields,enlarged,enlarged_fields h σ i ps,
        fieldRequests,List.count_append]
      omega
end

theorem increased (h : H) (σ : Nat → Term H) {i n : Nat} {p : Plan H}
    (used : i ∈ keys n p) :
    count (image n p σ) < count (image n p (enlarge h σ i)) := by
  obtain ⟨hit,inside⟩ := List.mem_filter.mp used
  have within := of_decide_eq_true inside
  have places : atWidth n (enlarge h σ i) = enlarge h (atWidth n σ) i := by
    funext j
    by_cases same : j = i
    · subst j; simp [atWidth,enlarge,within]
    · simp [atWidth,enlarge,same]
  rw [image,image,places,enlarged]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr hit)

end Mettapedia.Machines.Delayed.BindingTrees.Plans
