module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.VariableSaturation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLabelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureScope

/-!
# Discharging mutual binders and checking indices

A single family needs no seed. For a mutual group the grammar
below exhibits a type in the common universe, independently of
the earlier theory. A variable naming a type parameter can supply
a level which is neither zero nor a successor. Products combine
available levels even when their codomain might be impredicative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)
open TypeGeneration (Generation ShapeLaws SortsApart)
open Lean4Lean (VLevel)
open FamilyDomains (InhabitedSort)
open PublicationOrder (Vacant)
open _root_.Lean (Name)

namespace FamilyReading

inductive Seed (U : Nat) (Γ : List Expr) : VLevel → Prop where
  | prop : Seed U Γ .zero
  | successor {u} : VLevel.WF U u → Seed U Γ (.succ u)
  | parameter {i : Nat} {v : VLevel} : Γ[i]? = some (.sort v) → Seed U Γ v
  | product {u v} : Seed U Γ u → Seed U Γ v → Seed U Γ (.imax u v)
  | convert {u v} : VLevel.WF U u → VLevel.WF U v → u ≈ v → Seed U Γ u → Seed U Γ v

variable {U : Nat} {t : Theory} {Γ : List Expr} {v : VLevel} {P : Name → Prop}

theorem Seed.supplies (seed : Seed U Γ v) (valid : t.Valid) : InhabitedSort t .safe U Γ v := by
  induction seed with
  | prop => exact FamilyDomains.proposition _ _ _ _
  | successor wf => exact FamilyDomains.successor wf
  | parameter atVar => exact FamilyDomains.parameter atVar
  | convert left right eq _ ih => exact ih.convert left right eq
  | product _ _ left right =>
    obtain ⟨A,dom⟩ := left
    obtain ⟨B,body⟩ := right
    exact ⟨.forallE A B.lift,Revision.Derives.forallEDF dom
      (Revision.Derives.weak valid.hidden (.cdecl A) body)⟩

theorem ProductDomains.of_laws (laws : ShapeLaws t U .safe P) : ProductDomains t U :=
  fun _ ctx => laws.split (NameCoverage.retarget ctx)

variable {N : Type} {r : Request} {R : CoreReadback.Book N r.d.uvars}
    {D : ReadbackScope.Reader N r.d.uvars R.names} {S : Files.Says N}
    {a : Features} {flags : List Features}

theorem assigned_indices (safe : R.safety = .safe) (fmt : Format r a flags)
    (written : Printed r R a S) (book : MixedReadback.Correspondence R D)
    (prior : Prefix R.theory) (vacant : Vacant R.theory (.family r))
    (seed : 1 < r.d.norig → InhabitedSort R.theory .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
    (ok : Generation R.theory .safe) (split : ProductDomains R.theory r.d.uvars)
    (apart : SortsApart R.theory r.d.uvars)
    (held : ∃ pick, Assigned R.theory r.d a pick) : Indexing R.theory r.d := by
  obtain ⟨_,_,_,display,_⟩ := written
  have q := (assigned_iff safe fmt).mpr held
  have free := (prepare display fmt book safe prior.valid prior.names prior.products seed vacant q).2
  exact q.indexing safe rfl ok split apart free

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
