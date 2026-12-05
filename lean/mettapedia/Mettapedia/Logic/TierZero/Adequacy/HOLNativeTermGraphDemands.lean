module
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Finite requirements on the free binder slots of a shared syntax node -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph

abbrev Demands := Finset (Nat × Nat)

structure Summary where
  ty : Nat
  demands : Demands
  deriving DecidableEq

def need (ds : Demands) : Nat := ds.sup (fun p => p.1+1)

def Meets (ctx : List Nat) (ds : Demands) : Prop := ∀ p ∈ ds, ctx[p.1]? = some p.2

def Consistent (ds : Demands) : Prop := ∀ p ∈ ds, ∀ q ∈ ds, p.1 = q.1 → p.2 = q.2
instance (ds : Demands) : Decidable (Consistent ds) := inferInstanceAs (Decidable (∀ p ∈ ds, ∀ q ∈ ds, _ → _))

def outerDemands (ds : Demands) : Demands :=
  (ds.filter (fun p => p.1 ≠ 0)).image (fun p => (p.1-1,p.2))

theorem need_zero_iff (ds : Demands) : need ds = 0 ↔ ds = ∅ := by
  constructor
  · intro zero
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have le : p.1+1 ≤ need ds := Finset.le_sup (f := fun q : Nat × Nat => q.1+1) hp
    omega
  · rintro rfl; simp [need]

theorem meets_outer {ds : Demands} (inner : ∀ p ∈ ds, p.1 = 0 → p.2 = domain)
    (ok : Meets ctx (outerDemands ds)) : Meets (domain::ctx) ds := by
  rintro ⟨index,ty⟩ inSet
  cases index with
  | zero => exact congrArg some (inner _ inSet rfl).symm
  | succ index =>
    apply ok (index,ty)
    apply Finset.mem_image.mpr
    exact ⟨(index+1,ty),Finset.mem_filter.mpr ⟨inSet,by simp⟩,by simp⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
