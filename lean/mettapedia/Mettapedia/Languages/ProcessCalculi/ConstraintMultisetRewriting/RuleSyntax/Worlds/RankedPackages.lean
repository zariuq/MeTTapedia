module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.PackageControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedChoice
public import Mathlib.Data.ENat.Lattice

/-!
# Resolving competition inside a mobile world

A world has two held rules. Its safety policy excludes installation of
another rule. Checking permission after resolving priority would permit
no private step. Filtering the actual choices before resolving admits
the lower bid. A modal guard on the received world can see this difference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages.Example

open RuleOccurrences RuleOccurrences.Exec
open Examples (X Tm E)
open Mettapedia.GSLT.Compilation.Correctness.ModalReceipts

def allowed (s : World) (f : RFiring ℕ ℕ E codes s) : Prop :=
  f.madeRules = [] ∧ f.installed = []

def price (s : World) (f : RFiring ℕ ℕ E codes s) : ℕ∞ :=
  if f.madeRules.isEmpty then 2 else 9

noncomputable abbrev early := (internal.restrict allowed).rank price
noncomputable abbrev late := (internal.rank price).restrict allowed

theorem cheaper : early.allows (s := staged) laterFiring := by
  apply (Interface.Execution.rank_iff _ _ _).mpr
  refine ⟨⟨later_admitted,rfl,rfl⟩,?_,?_⟩
  · change (2 : ℕ∞) ≠ 0
    decide
  · intro g valid
    have eq : g.madeRules = [] := valid.2.1
    change ¬ (2 : ℕ∞) < price staged g
    simp [price,eq]

theorem late_stuck (f : RFiring ℕ ℕ E codes staged) : ¬ late.allows (s := staged) f := by
  rintro ⟨winner,ok⟩
  have max := ((Interface.Execution.rank_iff internal price f).mp winner).2.2 stageFiring stage_admitted
  apply max
  have eq : f.madeRules = [] := ok.1
  unfold price
  rw [eq]
  change (2 : ℕ∞) < 9
  decide

noncomputable def earlyYes : Receipt (readings early observe) test staged true :=
  .witness ⟨laterFiring,cheaper⟩ .top

noncomputable def lateNo : Receipt (readings late observe) test staged false :=
  .coverage [] (by
    rintro y ⟨f,h,_⟩
    exact (late_stuck f h).elim) (fun _ h => (List.not_mem_nil h).elim)

def receivedWorld : State (Term Tm World) ℕ :=
  ⟨PUnit.unit,[],{7}, fun _ => .inr staged⟩

noncomputable def inspectedWorld : Trial early (asks early observe test true) :=
  ⟨.inspect,staged,staged,.nil _,earlyYes⟩

theorem guard_separates :
    (offer receivedWorld.frame inspectedWorld 7 8).Admits (extend X World) receivedWorld ∧
      ¬ Nonempty (Receipt (readings late observe) test staged true) := by
  refine ⟨(admits_iff ..).mpr ⟨?_,rfl,by decide,by simp [inspectedWorld]⟩,
    fun ⟨yes⟩ => yes.consistent lateNo⟩
  exact ⟨PUnit.unit, X.id PUnit.unit, Interface.Frames.models_nil _⟩

#print axioms guard_separates
#print axioms late_stuck

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.Packages.Example
