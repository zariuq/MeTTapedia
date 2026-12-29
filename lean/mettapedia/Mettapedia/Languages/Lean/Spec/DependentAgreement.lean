module

public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction
public import Mettapedia.Languages.Lean.Spec.SubstitutionObservations

/-!
# Comparing contributions that use different representatives

The right endpoint of an application is checked at the result type
of the left endpoint. Reducing the right redex in isolation produces
a different type. A comparison of these types is therefore needed
before composing the two reductions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.DependentAgreement

open Revision (Theory Derives)
open _root_.Lean (DefinitionSafety)
open Lean4Lean (VLevel)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A B b d a c : Expr} {u v : VLevel}

theorem transport (dom : Derives t U s Γ A A (.sort u))
    (body : Derives t U s (.cdecl A :: Γ) b d B)
    (args : Derives t U s Γ a c A)
    (types : Derives t U s Γ (B.inst a) (B.inst c) (.sort v)) :
    Derives t U s Γ (b.inst a) (d.inst c) (B.inst a) := by
  have left := Derives.beta (body.trans body.symm) (args.trans args.symm)
  have both := Derives.appDF (.lamDF dom body) args
  have right := Derives.beta (body.symm.trans body) (args.symm.trans args)
  exact left.symm.trans (both.trans (.defeqDF types.symm right))

/-- The comparison of result types is itself obtained by reducing
an application. A sort has no term variable to substitute. -/
theorem types (dom : Derives t U s Γ A A (.sort u))
    (family : Derives t U s (.cdecl A :: Γ) B B (.sort v))
    (args : Derives t U s Γ a c A) :
    Derives t U s Γ (B.inst a) (B.inst c) (.sort v) := by
  have left := Derives.beta family (args.trans args.symm)
  have both := Derives.appDF (.lamDF dom family) args
  have right := Derives.beta family (args.symm.trans args)
  exact left.symm.trans (both.trans right)

/-- No global closure or uniqueness of typing is needed. The theory,
including all its permissions, is fixed throughout. -/
theorem related (dom : Derives t U s Γ A A (.sort u))
    (family : Derives t U s (.cdecl A :: Γ) B B (.sort v))
    (body : Derives t U s (.cdecl A :: Γ) b d B)
    (args : Derives t U s Γ a c A) :
    Derives t U s Γ (b.inst a) (d.inst c) (B.inst a) :=
  transport dom body args (types dom family args)

/-- For a single witness the result types line up without any
additional premise on the family. -/
theorem same (dom : Derives t U s Γ A A (.sort u))
    (body : Derives t U s (.cdecl A :: Γ) b d B)
    (arg : Derives t U s Γ a a A) :
    Derives t U s Γ (b.inst a) (d.inst a) (B.inst a) := by
  have left := Derives.beta (body.trans body.symm) arg
  have both := Derives.appDF (.lamDF dom body) arg
  have right := Derives.beta (body.symm.trans body) arg
  exact left.symm.trans (both.trans right)

/-- Definitional equality of two witnesses does not justify using
the same unmodified syntax as a cache key for dependent answers. -/
theorem distinct (dom : Derives t U s Γ A A (.sort u))
    (family : Derives t U s (.cdecl A :: Γ) B B (.sort v))
    (args : Derives t U s Γ a c A) (diff : a ≠ c) :
    Derives t U s Γ (B.inst a) (B.inst c) (.sort v) ∧
      (B.inst a ≠ B.inst c ↔ B.hasLooseBVar 0 = true) := by
  refine ⟨types dom family args,?_⟩
  rw [ne_eq,Expr.inst_eq_iff_unused diff,Bool.not_eq_false]

/-- Two provably equivalent but differently written universe levels
give distinct instantiations of the identity family. -/
theorem different_sorts (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    let a := Expr.sort .zero
    let c := Expr.sort (.max .zero .zero)
    let B := Expr.bvar 0
    Derives t U s Γ (B.inst a) (B.inst c) (.sort (.succ .zero)) ∧ B.inst a ≠ B.inst c := by
  intro a c B
  have dom : Derives t U s Γ (.sort (.succ .zero)) (.sort (.succ .zero))
      (.sort (.succ (.succ .zero))) := .sortDF trivial trivial rfl
  have family : Derives t U s (.cdecl (.sort (.succ .zero)) :: Γ) B B (.sort (.succ .zero)) :=
    .bvar .zeroC
  have args : Derives t U s Γ a c (.sort (.succ .zero)) :=
    .sortDF trivial ⟨trivial,trivial⟩ (VLevel.equiv_def.mpr (fun _ => rfl))
  have p := distinct dom family args (by unfold a c; intro eq; cases eq)
  exact ⟨p.1,p.2.mpr rfl⟩

end Mettapedia.Languages.Lean.Spec.DependentAgreement
