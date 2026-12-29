module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSlots

/-!
# Elimination policies beneath arbitrary local declarations

An assumption about a term or a binding cannot grant permission to
compute a forbidden equation. For a fixed policy the target request
itself must use zero, even though a subsequent comparison of heads
can vary that target up to semantic equality.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open Files (Names)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open CodedDerivations (Places)

namespace PublicLicence

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {d : InductDecl} {src : Scope (Names N) Γ}
    {j : Nat} {M : Places N}

open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (Library)
open Files (Issued)
open Ordinary (From from_iff)
open ContextualAssumptions (Locals)
open ReadbackScope (Universe)
open JudgmentsWithProofs (exists_interpretation)
open CodedDerivations

variable {hs : Facts Judged (Names N) Γ} {U : Nat} {old : Library N} {ty : InductiveType}
    {f : Features} {v : Revision} {u : VLevel}

theorem target_under (scale : Universe M U src) (locals : Locals hs)
    (ok : RowPermissions.Granted v d ty f) (valid : u.WF U)
    (seen : From (Issued old)
      ⟨Γ,hs,RecursorTarget.ask (EquationPermission.policy v f) (src.universeAt u)⟩) :
    (select d v f).large = true ∨ u = .zero := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have clear : ∀ j, Issued old j → Isolation.apart RecursorTarget.chosen j := by
    rintro _ ⟨_,_,rfl⟩
    rfl
  have quiet : ∀ j ∈ hs, Isolation.apart RecursorTarget.chosen j := by
    intro j h
    cases locals _ h <;> rfl
  rw [tag ok] at seen
  have read := RecursorTarget.Written.meaning.necessary noParameters M
    RecursorTarget.cover.contains clear quiet ((from_iff C _).mp seen)
  have answer := RecursorTarget.respect (B := Names N) (Γ := Γ) noParameters M v f.impredicative (select d v f) _
    (read _ _ (RecursorTarget.code_ask (B := Names N) (Γ := Γ) noParameters M _ (src.universeAt u)))
  cases scale with
  | atDepth Δ _ levels =>
    rw [levels] at answer
    exact answer.imp_right (RecursorTarget.only_zero (B := Names N) (U := U) (m := u) noParameters M Δ valid)

theorem equation_under (M : Places N) (locals : Locals hs) (ok : RowPermissions.Granted v d ty f) :
    From (Issued old) ⟨Γ,hs,EquationPermission.ask (EquationPermission.policy v f)⟩ ↔
      (select d v f).computes = true := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  erw [from_iff C,computes]
  refine EquationPermission.derives_iff noParameters M C ?_ ?_ v f (compatible ok)
  · rintro _ ⟨_,_,rfl⟩
    nofun
  · intro j h
    cases locals _ h <;> nofun

end
end PublicLicence
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
