module

public import Mettapedia.Machines.BranchLocalNeed.DemandOffers
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# When every choice policy eventually answers

A finite observation fixes only finitely many replies, even with dynamic
allocation, retries, and effects. The product of the finite reply spaces is
compact. Uniform finite witnessing over a family of policies is equivalent
to eventual witnessing for every policy in its closure. No finiteness of
the machine state, number of sites or possible answers is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.DemandCompactness

open NeedReference DemandOffers Filter

variable {O L K U V F N E : Type} (ext : NeedLocalSteps.Extension O L K U V F N E)
local notation "M" => Machine O L K U V F N E

theorem finite_read (m : M) (n : ℕ) :
    IsLocallyConstant (fun w : Policy => walk ext w m n) := by
  induction n with
  | zero => exact IsLocallyConstant.const _
  | succ n ih =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    have previous := ih.eventually_eq w
    have follow (turn : Turn M) : IsLocallyConstant (fun u : Policy => turn.follow u) := by
      cases turn with
      | next x => exact IsLocallyConstant.const x
      | request q f =>
        exact (IsLocallyConstant.of_discrete f).comp_continuous (continuous_apply q)
    filter_upwards [previous, (follow (offer ext (walk ext w m n))).eventually_eq w] with u eq same
    simp only [walk, eq]
    exact same

def byTime (m : M) (P : M → Prop) (n : ℕ) : Set Policy :=
  {w | ∃ k ≤ n, P (walk ext w m k)}

theorem clopen_byTime (m : M) (P : M → Prop) (n : ℕ) :
    IsClopen (byTime ext m P n) := by
  have atStep (k : ℕ) : IsClopen {w : Policy | P (walk ext w m k)} := by
    simpa [Function.comp_def] using ((finite_read ext m k).comp P).isClopen_fiber True
  have eq : byTime ext m P n = ⋃ k ∈ Finset.range (n+1), {w : Policy | P (walk ext w m k)} := by
    ext w
    simp [byTime]
  rw [eq]
  exact ⟨isClosed_biUnion_finset (fun k _ => (atStep k).1),
    isOpen_biUnion (fun k _ => (atStep k).2)⟩

theorem uniform_iff (m : M) (P : M → Prop) (law : Set Policy) :
    (∃ n, ∀ w ∈ law, ∃ k ≤ n, P (walk ext w m k)) ↔
      ∀ w ∈ closure law, ∃ k, P (walk ext w m k) := by
  constructor
  · rintro ⟨n, bound⟩ w mem
    have sub : law ⊆ byTime ext m P n := fun u hu => bound u hu
    obtain ⟨k, _, hit⟩ := closure_minimal sub (clopen_byTime ext m P n).1 mem
    exact ⟨k, hit⟩
  · intro eventually
    have covers : closure law ⊆ ⋃ n, byTime ext m P n := by
      intro w hw
      obtain ⟨k, hit⟩ := eventually w hw
      exact Set.mem_iUnion.mpr ⟨k,k,le_rfl,hit⟩
    have mono : Monotone (byTime ext m P) := by
      rintro n j le w ⟨k,hk,hit⟩
      exact ⟨k,hk.trans le,hit⟩
    obtain ⟨n, all⟩ := isClosed_closure.isCompact.elim_directed_cover _
      (fun i => (clopen_byTime ext m P i).2) covers mono.directed_le
    exact ⟨n, fun _ mem => all (subset_closure mem)⟩

theorem halted_stays {m : M} {w : Policy} {a b : ℕ} (le : a ≤ b)
    (done : isHalted (walk ext w m a) = true) :
    walk ext w m b = walk ext w m a := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [walk, ih]
    cases shape : (walk ext w m a).control <;> simp [isHalted,shape] at done
    simp [offer, silent, NeedLocalSteps.advance, NeedLocalSteps.step, step,
      Turn.follow, shape]

theorem uniform_halt_iff (m : M) (law : Set Policy) :
    (∃ n, ∀ w ∈ law, isHalted (walk ext w m n) = true) ↔
      ∀ w ∈ closure law, ∃ k, isHalted (walk ext w m k) = true := by
  rw [← uniform_iff ext m (fun s => isHalted s = true)]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, fun w hw => ⟨n,le_rfl,h w hw⟩⟩
  · rintro ⟨n,h⟩
    refine ⟨n, fun w hw => ?_⟩
    obtain ⟨k, le, done⟩ := h w hw
    rwa [halted_stays ext le done]

end Mettapedia.Machines.BranchLocalNeed.DemandCompactness
