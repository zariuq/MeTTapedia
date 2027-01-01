module

public import Mettapedia.Languages.Lean.Spec.FamilyDomains

/-!
# Public type formation from the reconstructed header

Each type former ends in the same universe up to level equality.
A single family needs no choice of inhabitants. For a mutual group
one type in the common universe lets us discharge the preceding
variables without a rule of unrestricted strengthening.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.PublicFormation

open Expr FamilyDomains
open Revision (Theory familyJ)
open ProductFormation (signature)
open Lean4Lean (VLevel)

variable {d : InductDecl} {t : Theory} {v u : VLevel}

abbrev publicTypes (d : InductDecl) := d.types.take d.norig

def Stated (d : InductDecl) :=
  ∀ ty ∈ publicTypes d, ty.type = forallTel (d.params ++ ty.indices) (.sort ty.level)

def Formed (t : Theory) (d : InductDecl) :=
  (familyJ t .safe).TelWF d.uvars [] d.params ∧
  ∀ old : InductDecl → Prop, ∀ ty ∈ publicTypes d, Block.TypeWF (familyJ t .safe) old d ty

theorem same_level (nonempty : 0 < d.norig) (uniform : Uniform d.uvars v (publicTypes d)) :
    d.resultLevel.WF d.uvars ∧ d.resultLevel ≈ v := by
  have someType : d.types ≠ [] := by
    intro no
    have length := d.norig_le_ntypes
    rw [InductDecl.ntypes,no,List.length_nil] at length
    omega
  obtain ⟨ty,rest,first⟩ := List.exists_cons_of_ne_nil someType
  have present : ty ∈ publicTypes d := by
    rw [publicTypes,first]
    cases n : d.norig with
    | zero => omega
    | succ k => exact List.mem_cons_self
  simpa only [InductDecl.resultLevel,first] using uniform ty present

/-- The order-sensitive telescope judgment gives all parameter
and index obligations in the reference contexts. -/
theorem telescopes
    (ready : OrdinaryProducts.Ready t)
    (good : v.WF d.uvars) (uniform : Uniform d.uvars v (publicTypes d))
    (seed : 1 < d.norig → InhabitedSort t .safe d.uvars d.params.reverse v)
    (typed : (familyJ t .safe).TelWF d.uvars [] (d.params ++ staged 0 (publicTypes d))) :
    (familyJ t .safe).TelWF d.uvars [] d.params ∧
    ∀ ty ∈ publicTypes d, (familyJ t .safe).IsType d.uvars [] (forallTel d.params (signature ty)) ∧
      (familyJ t .safe).TelWF d.uvars d.params.reverse ty.indices := by
  rw [FamilyDomains.split,List.append_nil] at typed
  have publicLength : (publicTypes d).length = d.norig :=
    List.length_take.trans (Nat.min_eq_left d.norig_le_ntypes)
  have complete := discharge ready good uniform (fun h => seed (publicLength ▸ h)) typed.2
  refine ⟨typed.1,fun ty mem => ?_⟩
  obtain ⟨formed,indices⟩ := complete ty mem
  exact ⟨close typed.1 (by rwa [List.append_nil]),indices⟩

theorem public_block
    (ready : OrdinaryProducts.Ready t) (nonempty : 0 < d.norig) (stated : Stated d)
    (good : v.WF d.uvars) (uniform : Uniform d.uvars v (publicTypes d))
    (seed : 1 < d.norig → InhabitedSort t .safe d.uvars d.params.reverse v)
    (typed : (familyJ t .safe).TelWF d.uvars [] (d.params ++ staged 0 (publicTypes d))) :
    Formed t d := by
  obtain ⟨params,types⟩ := telescopes ready good uniform seed typed
  have first := (same_level nonempty uniform).2
  refine ⟨params,?_⟩
  intro old ty present
  obtain ⟨⟨u,body⟩,indices⟩ := types ty present
  obtain ⟨wf,same⟩ := uniform ty present
  have atResult : ty.level ≈ d.resultLevel :=
    VLevel.equiv_def.mpr fun ρ => (VLevel.equiv_def.mp same ρ).trans (VLevel.equiv_def.mp first ρ).symm
  refine ⟨wf,atResult,indices,?_⟩
  rw [d.container_of_take present,stated ty present,forallTel_append]
  exact ⟨u,body⟩

theorem ordinary
    (all : d.norig = d.ntypes) (nonempty : 0 < d.norig)
    (shape : Stated d) (formed : Formed t d) (old : InductDecl → Prop)
    (uniform : Block.RawUniform d) {later : Theory}
    (constructors : ∀ dc ∈ d.ctors, Block.CtorWF (familyJ later .safe) d dc.1 dc.2) :
    Block.WF (familyJ t .safe) old (familyJ later .safe) d ∧ Block.LaidOut old d := by
  have plain : publicTypes d = d.types := by rw [publicTypes,all,InductDecl.ntypes,List.take_length]
  have atHead : Block.parametersB d = true := by
    rw [Block.parametersB_iff]
    obtain ⟨ty,rest,h⟩ := List.exists_cons_of_ne_nil
      (show d.types ≠ [] from fun no => by
        rw [all,InductDecl.ntypes,no,List.length_nil] at nonempty
        exact (Nat.lt_irrefl _ nonempty).elim)
    have mem : ty ∈ publicTypes d := by rw [plain,h]; exact List.mem_cons_self
    refine ⟨ty, by rw [h]; rfl, d.params, _, ?_, (shape ty mem).trans (forallTel_append ..)⟩
    induction d.params with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.inl rfl) ih
  refine ⟨⟨nonempty,?_,formed.1,fun ty mem => formed.2 old ty (plain.symm ▸ mem),constructors⟩,
    Block.LaidOut.ordinary all atHead uniform⟩
  rw [all,InductDecl.ntypes,List.drop_length]
  exact fun _ h => nomatch h

end Mettapedia.Languages.Lean.Spec.PublicFormation
