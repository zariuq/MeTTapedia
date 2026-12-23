module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ScoreBounds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Order.FixedPoints

/-!
# Simultaneous feedback at a fixed state

A chosen least solution composes by elimination of a subsystem. A different
hypothesis, metric contraction, provides an a posteriori test for decisions.
Neither property follows from having a threshold.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Feedback

section Order
variable {A B C : Type*} [CompleteLattice A] [CompleteLattice B] [Preorder C]
  (F : A × B →o A) (G : A × B →o B)

def joint : A × B →o A × B :=
  ⟨fun p => (F p, G p),fun _ _ h => ⟨F.monotone h,G.monotone h⟩⟩

def inner (x : A) : B →o B :=
  ⟨fun y => G (x,y), fun _ _ h => G.monotone ⟨le_rfl,h⟩⟩

def solve : A →o B :=
  ⟨fun x => (inner G x).lfp, fun _ _ h =>
    OrderHom.lfp.monotone fun _ => G.monotone ⟨h,le_rfl⟩⟩

def outer : A →o A :=
  ⟨fun x => F (x,solve G x),fun _ _ h => F.monotone ⟨h,(solve G).monotone h⟩⟩

/-- Bekić elimination in complete lattices. The two components need
not be of the same kind or have unique solutions. -/
theorem eliminate :
    (joint F G).lfp = ((outer F G).lfp,solve G (outer F G).lfp) := by
  apply le_antisymm
  · exact (joint F G).lfp_le
      ⟨(outer F G).map_lfp.le,(inner G (outer F G).lfp).map_lfp.le⟩
  · let p := (joint F G).lfp
    have fst : F p = p.1 := congrArg Prod.fst (joint F G).map_lfp
    have snd : G p = p.2 := congrArg Prod.snd (joint F G).map_lfp
    have b : solve G p.1 ≤ p.2 := (inner G p.1).lfp_le snd.le
    have a : (outer F G).lfp ≤ p.1 :=
      (outer F G).lfp_le ((F.monotone (show (p.1,solve G p.1) ≤ p from ⟨le_rfl,b⟩)).trans fst.le)
    exact ⟨a,((solve G).monotone a).trans b⟩

/-- External inputs can be reindexed before solving or afterwards. -/
def response (H : C →o A →o A) : C →o A := OrderHom.lfp.comp H

theorem compare {D : Type*} [Preorder D] (u : D →o C)
    (H : C →o A →o A) (K : D →o A →o A)
    (bound : ∀ d, K d (response H (u d)) ≤ response H (u d)) :
    response K ≤ (response H).comp u :=
  fun d => (K d).lfp_le (bound d)

theorem reindex {D : Type*} [Preorder D] (u : D →o C) (H : C →o A →o A) :
    response (H.comp u) = (response H).comp u := by
  exact le_antisymm (compare u H (H.comp u) fun d => (H (u d)).map_lfp.le)
    (fun d => (H (u d)).lfp_le ((H.comp u) d).map_lfp.le)

end Order

/-- Two mutually exciting units. An outside alarm excites the first,
and the second echoes the first. -/
def alarm (stimulus : Prop) : Prop × Prop →o Prop × Prop :=
  joint ⟨fun p => stimulus ∨ p.2, fun _ _ h => Or.imp id h.2⟩
    ⟨Prod.fst, fun _ _ h => h.1⟩

theorem grounded (stimulus : Prop) : (alarm stimulus).lfp = (stimulus,stimulus) := by
  apply le_antisymm
  · exact (alarm stimulus).lfp_le ⟨fun h => h.elim id id, id⟩
  · have h := (alarm stimulus).map_lfp.le
    have first : stimulus → (alarm stimulus).lfp.1 := fun x => h.1 (Or.inl x)
    exact ⟨first,fun x => h.2 (first x)⟩

theorem self_support : (alarm False).lfp ≠ (alarm False).gfp := by
  have high : (True, True) ≤ (alarm False).gfp :=
    (alarm False).le_gfp ⟨Or.inr,id⟩
  intro eq
  rw [← eq,grounded] at high
  exact high.1 trivial

theorem no_solution : ¬ ∃ p : Prop × Prop, (¬ p.2,p.1) = p := by
  rintro ⟨⟨a,b⟩,h⟩
  change (¬b,a) = (a,b) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨n,rfl⟩ := h
  exact iff_not_self (iff_of_eq n.symm)

section Metric
open scoped NNReal
variable {S : Type*} [MetricSpace S] [CompleteSpace S] [Nonempty S] {k : ℝ≥0}
  {F : S → S} (contract : ContractingWith k F)

/-- A readout may depend on the whole coupled system. Only the readout,
not its threshold comparison, has to be nonexpansive. -/
theorem enclose (g : S → ℝ) (lip : LipschitzWith 1 g) (x : S) :
    let r := dist x (F x) / (1 - k)
    g x - r ≤ g (contract.fixedPoint F) ∧ g (contract.fixedPoint F) ≤ g x + r := by
  have h := lip.dist_le_mul x (contract.fixedPoint F)
  rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
  have bounds := abs_le.mp (h.trans (contract.dist_fixedPoint_le x))
  dsimp
  constructor <;> linarith

end Metric
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Feedback
