module

public import Mettapedia.Languages.Lean.Spec.InstanceApplication

/-!
# Extending the equality theory with inert declarations

The hypotheses of the instance comparison theorems follow from
an actual history starting with the installed equality family.
A new ordinary entry may introduce hypotheses and checked opaque
values. Its public view must have no unfolding. Additional laws
would require their own interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.InstanceObservation

open Revision (Theory Derives History Step Grows Single)
open Revision.Controls (eqNew)
open EqualityModel (Fragment base)
open Lean4Lean (VLevel recName)
open _root_.Lean (Name)

structure File (p : AxiomPolicy) (t : Theory) : Prop where
  history : History p t
  fragment : Fragment t
  registered : t.registered = base.registered

variable {p : AxiomPolicy} {t u : Theory} {ci : ConstInfo} {c : Name} {A : Expr}

theorem File.law (h : File p t) ⦃df : Equation⦄ (onFile : t.equations df) : df = eqIotaEqn := by
  obtain ⟨origin,hit,_⟩ := onFile
  rw [h.registered] at hit
  have actual : eqNew.active (eqNew.extend Theory.empty.index) = [(eqName,eqIotaEqn)] := rfl
  rcases hit with empty | ⟨n,_,used⟩
  · contradiction
  rw [actual] at used
  exact (Prod.mk.inj (List.mem_singleton.mp used)).2

set_option maxHeartbeats 1500000 in
/-- Admitting the equality family under the policy for open libraries. -/
theorem initial : File {} base := by
  have test : Revision.Core.checkBlock {} Theory.empty [] 60 eqNew = true := by decide +kernel
  have run : History {} base :=
    .step .empty (Revision.Core.block_sound Theory.init (eqL := []) (fun _ m => nomatch m) test)
  exact ⟨run,⟨Grows.refl _,run.valid.hidden,fun _ _ h => EqualityModel.base_opaque h,
    fun n => (EqualityModel.base_flags n).1,fun n => (EqualityModel.base_flags n).2⟩,rfl⟩

theorem File.add (h : File p t) (fresh : t.env.lookup ci.name = none)
    (reserved : isQuotFamily ci.name = false) (known : Single p t ci)
    (inert : ci.hideProof.deltaValue? = none) :
    File p (t.append [ci]) ∧ Grows t (t.append [ci]) := by
  have step : Step p t (t.append [ci]) := .single fresh reserved known
  obtain ⟨more,next⟩ := step.preserves h.history.valid
  refine ⟨⟨.step h.history step, ⟨h.fragment.extendsEq.trans more,next.hidden,?_,
    h.fragment.noProject,h.fragment.noExpand⟩,h.registered⟩,more⟩
  intro n d hit
  rw [Theory.visible,next.revision] at hit
  change ((t.env.extend ci).lookup n).map ConstInfo.hideProof = some d at hit
  obtain ⟨entry,present,rfl⟩ := Option.map_eq_some_iff.mp hit
  rcases Env.lookup_extend_cases present with rfl | earlier
  · exact inert
  · apply h.fragment.noDelta (c := n)
    rw [Theory.visible,h.history.valid.revision]
    exact Env.lookup_hideProofs earlier

def Entry.grow (entry : Entry t c A) (more : Grows t u) : Entry u c A :=
  {entry with present := more.visible.lookup entry.present}

def Entry.last (valid : t.Valid) (ci : ConstInfo) (safe : constAllowed .safe ci.hideProof)
    (refl : ci.name ≠ eqReflName) (recursor : ci.name ≠ recName eqName) :
    Entry (t.append [ci]) ci.name ci.hideProof.type where
  info := ci.hideProof
  present := by
    rw [Theory.visible, show (t.append [ci]).revision = .v438 from valid.revision]
    exact Env.lookup_hideProofs (t.env.lookup_extend_self ci)
  allowed := safe
  typeOf := rfl
  refl := refl
  recursor := recursor

end Mettapedia.Languages.Lean.Spec.InstanceObservation
