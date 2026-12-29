module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeIssues
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSpecialization

/-!
# Level substitution at declaration time

The old signature already accounts for all allowed uses of its
records. It is enough to check universe substitution when new records
and laws enter. A monomorphic declaration can enter after a record
with projections without requiring any new stability property.
A polymorphic declaration can enter after independent fields or
a dependent record whose structure universe stays fixed in kind.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)
open RevisionProducts (Formed)
open LeanDeclarations.Revised
open Lean4Lean (VLevel)

namespace TypeFormation

variable {t u : Theory} {e : Event} {p : AxiomPolicy} {ci : ConstInfo} {df : Equation}
    {U V : Nat} {ls : List VLevel} {A : Expr}

def Uniform (t : Theory) (U : Nat) := U = 0 ∨ ProjectionUniverses.Stable t

theorem Uniform.permitted (ok : Uniform t U) (size : ls.length = U) :
    LevelRenaming.Permitted t U ls ∨ ProjectionUniverses.Stable t := by
  rcases ok with rfl | stable
  · left
    obtain rfl := List.length_eq_zero_iff.mp size
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact LevelRenaming.split _ (back := []) rfl
  · exact .inr stable

theorem Uniform.apply {s : _root_.Lean.DefinitionSafety} {Γ : List LocalDecl} {x y : Expr}
    (ok : Uniform t U) (valid : t.Valid) (wf : ∀ l ∈ ls, l.WF V) (size : ls.length = U)
    (proof : Revision.Derives t U s Γ x y A) :
    Revision.Derives t V s (Γ.map (LocalDecl.instL ls)) (x.instL ls) (y.instL ls) (A.instL ls) :=
  (ok.permitted size).elim (fun k => LevelRenaming.specialize k wf proof)
    (fun stable => stable.specialize valid.revision wf proof)

theorem Uniform.specialize (ok : Uniform t U) (valid : t.Valid) (proof : Formed t .safe U [] A)
    (wf : ∀ l ∈ ls, l.WF V) (size : ls.length = U) : Formed t .safe V [] (A.instL ls) := by
  obtain ⟨l,h⟩ := proof
  exact ⟨l.inst ls,ok.apply valid wf size h⟩

theorem Uniform.restrict (ok : Uniform u U) (more : Grows t u) : Uniform t U :=
  ok.imp_right fun h => h.restrict more

structure Stable (t : Theory) (e : Event) : Prop where
  constant : ∀ c ∈ records t e, constAllowed .safe c.hideProof → Uniform (stage t e) c.hideProof.uvars
  rule : ∀ df ∈ e.rules t, eqAllowed .safe df → Uniform (stage t e) df.uvars

theorem Stable.projections (quiet : ProjectionUniverses.Stable (e.commit t)) : Stable t e := by
  have good (k : Nat) : Uniform (stage t e) k :=
    Uniform.restrict (.inr quiet) (finish t e)
  exact ⟨fun _ _ _ => good _,fun _ _ _ => good _⟩

theorem Stable.inactive (quiet : ProjectionFree.Inactive (e.commit t)) : Stable t e :=
  .projections (.inactive quiet)

theorem Stable.monomorphic (zero : ci.uvars = 0) : Stable t (.constant ci) := by
  constructor
  · intro c mem _
    obtain rfl := List.mem_singleton.mp mem
    exact .inl (by cases c <;> exact zero)
  · intro _ m; cases m

theorem Stable.body (ok : Stable t e) (valid : t.Valid) (step : Admits p t e)
    {n : _root_.Lean.Name} {A v : Expr} (source : e = .constant (.defnInfo n U A v .safe)) :
    Uniform t U := by
  subst e
  have use := ok.constant _ List.mem_cons_self ⟨by nofun,by nofun⟩
  exact use.restrict (extends_prior valid step)

theorem Stable.new_domain (ok : Stable t e) (valid : t.Valid)
    (known : Signature (stage t e) .safe) (step : Admits p t e)
    (member : df ∈ e.rules t) (safe : eqAllowed .safe df)
    (wf : ∀ l ∈ ls, l.WF U) (size : ls.length = df.uvars) :
    Formed (e.commit t) .safe U [] (df.type.instL ls) := by
  have body := (new_rule step member).left
  have risk : df.isUnsafe = false := Bool.eq_false_iff.mpr (fun bad => nomatch safe bad)
  rw [risk,ite_eq_right Bool.false_ne_true] at body
  have typed := validity (lawful valid step).hidden known body .empty
  exact grow ((ok.rule df member safe).specialize (lawful valid step) typed wf size) (finish t e)

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
