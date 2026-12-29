module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingVisibility
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingApplications

/-!
# Propositions under change of type and function application

A product is a proposition precisely when its codomain is one.
When changing the type of a proof along a path, the sorts of
adjacent edges need not be written identically. Compare them at
their shared endpoint before carrying the proposition judgment
to the next type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x A B : Expr}
    {P : Name → Prop} {l : VLevel}

theorem successor_positive (l : VLevel) : ¬ l.succ ≈ VLevel.zero := by
  intro eq
  exact Nat.succ_ne_zero _ (VLevel.equiv_def.mp eq [])

variable (ok : Generation t s) (inv : Inversion t U s P) (ctx : Entered .introduced U P t s Γ)
include ok inv ctx

theorem Generation.sort_not_proposition (l : VLevel) : ¬ Proposition t U s Γ (.sort l) := by
  intro typed
  obtain ⟨_,shape,path⟩ := (ok.recover ctx typed).1
  cases shape with
  | sort => exact successor_positive l (inv.sorts ctx path)

theorem Generation.nat_not_proposition (hit : t.visible.lookup natName = some natInductInfo) :
    ¬ Proposition t U s Γ NatLitArith.natE := by
  intro typed
  have path : Path t U s Γ (.sort (.succ .zero)) (.sort .zero) :=
    (ok.constant ctx hit typed).2.2.2.2
  exact successor_positive .zero (inv.sorts ctx path)

omit inv in
theorem Generation.lower (typed : Revision.Derives t U s Γ A A (.sort l)) (zero : l ≈ VLevel.zero) :
    Proposition t U s Γ A := by
  have scope := ReadbackContexts.levels (fun _ => ok.closed) ctx
  have wf := ((typed.forget (fun _ => ok.closed)).levelScope scope).2.2
  exact .defeqDF (.sortDF wf trivial zero) typed

theorem Proposition.codomain (prop : Proposition t U s Γ (.forallE A B)) :
    Proposition t U s (.cdecl A :: Γ) B := by
  obtain ⟨_,shape,path⟩ := (ok.recover ctx prop).1
  cases shape with
  | product domain body =>
    exact ok.lower (.formed ctx domain) body (VLevel.imax_eq_zero.mp (inv.sorts ctx path))

omit inv in
theorem Proposition.bind (domain : Revision.Derives t U s Γ A A (.sort l))
    (prop : Proposition t U s (.cdecl A :: Γ) B) : Proposition t U s Γ (.forallE A B) :=
  ok.lower ctx (.forallEDF domain prop) (VLevel.imax_eq_zero.mpr rfl)

theorem Proposition.apply (prop : Proposition t U s Γ (.forallE A B))
    (arg : Revision.Derives t U s Γ x x A) : Proposition t U s Γ (B.inst x) :=
  (Proposition.codomain ok inv ctx prop).inst_cdecl ok.closed arg

omit inv in
theorem SortsUnique.proposition (unique : SortsUnique t U s P) (prop : Proposition t U s Γ A)
    (path : Path t U s Γ A B) : Proposition t U s Γ B := by
  induction path with
  | same => exact prop
  | next _ step ih =>
    exact ok.lower ctx (step.symm.trans step) (unique ctx (step.trans step.symm) ih)

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
