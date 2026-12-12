module

public import Mettapedia.Logic.Metaphysics.UltrainfiniteShadowsDepth
public import Mettapedia.GSLT.Core.InfiniteResolverSafety

/-! # The finite shadows of a trace property

At depth n retain every cell meeting the proposed set of complete runs.
The intersection of these overapproximations is exactly its closure.
Thus the safety properties are exactly those recovered from all their
upper shadows. Eventually seeing a true bit fills every upper shadow.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Logic.Metaphysics.Ultrainfinite
open Set TopologicalSpace
open Mettapedia.GSLT.PrefixTopology
open Mettapedia.GSLT.HistoryResolver.InfiniteRuns

abbrev BitStream := ℕ → Bool

def upperShadow (P : Set BitStream) (n : ℕ) : Clopens BitStream :=
  pullDepth n (depth n '' P)

theorem upperShadow_mem (P : Set BitStream) (n : ℕ) : upperShadow P n ∈ depthShadow n :=
  mem_depthShadow.mpr ⟨_,rfl⟩

theorem mem_upperShadow (P : Set BitStream) (n : ℕ) (x : BitStream) :
    x ∈ upperShadow P n ↔ ∃ y ∈ P, depth n y = depth n x := Iff.rfl

theorem upperShadow_succ_le (P : Set BitStream) (n : ℕ) :
    upperShadow P (n+1) ≤ upperShadow P n := by
  rintro x ⟨y,member,same⟩
  refine ⟨y,member,funext fun i => ?_⟩
  exact congrFun same i.castSucc

/-- All finite shadows recover precisely the topological closure. -/
theorem inter_upperShadow (P : Set BitStream) :
    (⋂ n, (upperShadow P n : Set BitStream)) = closure P := by
  apply Subset.antisymm
  · intro x all
    by_contra outside
    obtain ⟨n,bad⟩ := (closed_iff_negative (closure P)).mp isClosed_closure x outside
    obtain ⟨y,member,same⟩ := (mem_upperShadow P n x).mp (mem_iInter.mp all n)
    exact (no_iff ..).mp bad (fun i lt => congrFun same ⟨i,lt⟩) (subset_closure member)
  · apply subset_iInter
    intro n
    exact closure_minimal (fun x hx => ⟨x,hx,rfl⟩) (upperShadow P n).isClosed

theorem veto_iff_exact_shadows (P : Set BitStream) :
    (∃ keep : List Bool → Prop, ∀ x, survives keep x ↔ x ∈ P) ↔
      (⋂ n, (upperShadow P n : Set BitStream)) = P := by
  rw [finite_veto_iff_closed, inter_upperShadow, closure_eq_iff_isClosed]

theorem eventual_upperShadow (n : ℕ) : upperShadow Controls.EventuallyTrue n = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨splice (depth n x) (fun _ => true), ⟨n,?_⟩, ?_⟩
  · simp [splice]
  · funext i
    simp [depth,splice,i.isLt]

end Mettapedia.Logic.Metaphysics.Ultrainfinite
