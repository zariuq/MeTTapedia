module

public import Mettapedia.OSLF.Syntax.ScopedObserverLiteral
public import Mettapedia.OSLF.Syntax.ParallelScopeDecision

/-!
# An opening of the parallel constructor is separating conjunction

The two tests see the same decomposition. This computes a separating
conjunction on process classes, including empty components and all
reassociations. Two independent marginal tests would incorrectly let one
occurrence satisfy both demands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedObservers

open ArgumentSlots ScopedEncoding
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

variable {S : Signature} {K : List (MetaArity S)} {E : List (EqAxiom S K)}
  {Γ Δ : Ctx S} {s : S.Srt} {o : S.Op s} {i j : Scope S}

namespace Cut

open ParallelFragment

abbrev process : Scope psig := ([], PSrt.proc)
abbrev D := substitutions ac1
abbrev Question := Test D process

def field (q r : Question) :
    (f : Fields (S := psig) POp.par) → Test D (f.1.1 ++ [], f.1.2)
  | ⟨_, .zero⟩ => q
  | ⟨_, .succ .zero⟩ => r
  | ⟨_, .succ (.succ w)⟩ => nomatch w

def sep (q r : Question) : Question :=
  inspect (fresh (S := psig) [] POp.par) (field q r)

abbrev permitted : Policy psig := fun i r => Literal.bounded i r = true
abbrev observation := system D permitted

def holds (q : Question) (x : ParallelClass) := Holds observation q x

theorem sep_iff (q r : Question) (p : ParallelClass) :
    holds (sep q r) p ↔
      ∃ x y : ParallelClass, parallelQ x y = p ∧ holds q x ∧ holds r y := by
  refine (inspect_iff (allow := permitted) (D := D) (fresh (S := psig) [] POp.par)
    (field q r) p).trans ?_
  constructor
  · rintro ⟨_, a, eq, tests⟩
    change Args psig [([],PSrt.proc), ([],PSrt.proc)] [] at a
    cases a with
    | cons x rest =>
      cases rest with
      | cons y last =>
        cases last
        refine ⟨classOf x, classOf y, eq, ?_, ?_⟩
        · have first := tests ⟨_, .zero⟩
          erw [deliver_fresh] at first
          exact first
        · have second := tests ⟨_, .succ .zero⟩
          erw [deliver_fresh] at second
          exact second
  · rintro ⟨x, y, eq, qx, ry⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        refine ⟨Literal.bounded_exposes psig _ _, .cons x (.cons y .nil), eq, ?_⟩
        intro f
        erw [deliver_fresh]
        change Fields (S := psig) POp.par at f
        obtain ⟨_, i⟩ := f
        cases i with
        | zero => exact qx
        | succ i =>
          cases i with
          | zero => exact ry
          | succ w => cases w

/-- Connect the modal test directly to the independent inventory semantics. -/
theorem sep_inventory (q r : Question) (p : ParallelClass) :
    holds (sep q r) p ↔
      ∃ x y, x + y = inventoryQ p ∧
        holds q (inventoryEquiv.symm x) ∧ holds r (inventoryEquiv.symm y) := by
  rw [sep_iff]
  constructor
  · rintro ⟨x,y,rfl,hx,hy⟩
    refine ⟨inventoryEquiv x, inventoryEquiv y, (inventoryQ_parallel x y).symm, ?_⟩
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨hx,hy⟩
  · rintro ⟨x,y,h,hx,hy⟩
    refine ⟨_, _, inventoryQ_injective ?_, hx, hy⟩
    rw [inventoryQ_parallel]
    change inventoryEquiv (inventoryEquiv.symm x) + inventoryEquiv (inventoryEquiv.symm y) = _
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def exactly (t : Term psig [] PSrt.proc) : Question :=
  (Probe.localNames psig).describe D t

theorem exactly_iff (t : Term psig [] PSrt.proc) (x : ParallelClass) :
    holds (exactly t) x ↔ classOf t = x :=
  (Probe.localNames psig).characteristic (allow := permitted)
    (D := D) (Literal.bounded_exposes psig) (Probe.localNames_reflects ac1) t x

theorem pair_iff (x y : Term psig [] PSrt.proc) (p : ParallelClass) :
    holds (sep (exactly x) (exactly y)) p ↔ classOf (parT x y) = p := by
  rw [sep_iff]
  constructor
  · rintro ⟨a,b,h,ha,hb⟩
    rw [← (exactly_iff x a).mp ha, ← (exactly_iff y b).mp hb] at h
    exact h
  · intro h
    exact ⟨classOf x, classOf y, h, (exactly_iff x _).mpr rfl, (exactly_iff y _).mpr rfl⟩

theorem correlation :
    holds (sep (exactly (u 0)) .top) (classOf (u 0)) ∧
    holds (sep .top (exactly (u 0))) (classOf (u 0)) ∧
    ¬ holds (sep (exactly (u 0)) (exactly (u 0))) (classOf (u 0)) ∧
    holds (sep (exactly (u 0)) (exactly (u 0))) (classOf (parT (u 0) (u 0))) := by
  refine ⟨(sep_iff _ _ _).mpr ⟨classOf (u 0), classOf nulT, Quotient.sound (parUnitR _),
    (exactly_iff _ _).mpr rfl, trivial⟩, (sep_iff _ _ _).mpr
    ⟨classOf nulT, classOf (u 0), Quotient.sound (parUnitL _), trivial,
      (exactly_iff _ _).mpr rfl⟩, ?_, (pair_iff _ _ _).mpr rfl⟩
  intro h
  have eq := Quotient.exact ((pair_iff _ _ _).mp h)
  have impossible : 2 = 1 := countOut_invariant 0 eq
  contradiction

end Cut

end Mettapedia.OSLF.Binding.ScopedObservers

