module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSlots
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedQuotient

/-!
# Resolving the two coordinates of quotient lifting

The source asks for the lift at an independently supplied level. Its
visible signature carries the domain first and the motive second.
Reading the motive coordinate of a raw head and using separation of
the directory identifies both the name and that ordered pair.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event result)
open Revision
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open Files (Names)
open FieldIndices (Scope)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open ReadbackSpecialization (Layers)

variable {N : Type} {xs : List Command} {large : Bool} {M : Places N} {D : Index N} {a : N}
    {U : Nat} {us : List VLevel} {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω}
    {h : T (Names N) Ω head}

open UnseenValues (atLevel)
open NumeralHeader (named)
open CodedDerivations
open Mettapedia.GSLT.LanguageDef

variable {t : Theory}

open Elimination (under)

variable {l : T (Names N) Ω UnseenValues.level}

open IndependentFamilies (Sequence)
open QuotientMembers (quotHead classHead liftHead indHead)
open QuotientReduction (EqAllowedAt)

variable {u v : VLevel} {es : List Event} {p : AxiomPolicy}

theorem posted_law (valid : t.Valid) (run : Sequence p t es) (used : Event.quotient ∈ es) :
    (result t es).registered .quotient quotEqn := by
  obtain ⟨before,rest,rfl⟩ := List.append_of_mem used
  obtain ⟨prior,later⟩ := Sequence.split.mp run
  have next := (prior.grows valid).2
  cases later with
  | next step tail =>
    have more := (tail.grows (step.step.preserves next).2).1
    rw [IndependentArticles.concat,result,List.foldl_cons,Event.next_eq]
    exact more.equations (.inr ⟨rfl,List.mem_cons_self⟩)

theorem authorized_quotient (large : Bool) (good : ordered [] xs = true)
    (used : Entry.standard .quotient ∈ published xs) :
    let t := finalTheory large xs
    t.revision.Installed t.env ∧ EqAllowedAt t .safe ∧ t.equations quotEqn := by
  have history := (library large good).2.1
  have source := posted_law Theory.init ((reference large).mpr good).1 (posted large used)
  have active := history.valid.active source
  exact ⟨active.2.1,TypeFormation.Protected.of_history rfl history active.2.1,
    .quotient,source,active⟩

theorem Found.under_quotient (found : Found D a large (.standard .quotient))
    (path : Layers (D.book.scope M U) env) (u : VLevel) :
    let h := atLevel (named a) (env.universeAt u)
    env.constantAt quotName [u] = quotHead h ∧ env.constantAt quotMkName [u] = classHead h ∧
      (∀ v, env.constantAt quotLiftName [u,v] = liftHead h (env.universeAt v)) ∧
      env.constantAt quotIndName [u] = indHead h := by
  induction path with
  | start => exact ⟨found.quot M U u,found.classOf M U u,found.lift M U u,found.induct M U u⟩
  | push _ ih =>
    obtain ⟨name,ctor,lift,ind⟩ := ih
    exact ⟨congrArg under name,congrArg under ctor,fun v => congrArg under (lift v),congrArg under ind⟩

theorem lift_coordinates {c : Name}
    (layout : FixedTarget.Layout D.book env) (separate : ScopeReflection.Separates U
      (Active t) (Active t) env env)
    (enabled : Active t quotLiftName) (found : Found D a large (.standard .quotient))
    (path : Layers (D.book.scope M U) env) (left : u.WF U) (active : Active t c)
    (wf : HeadDirectory.Good U us)
    (same : env.constantAt c us = liftHead (atLevel (named a) (env.universeAt u)) l) :
    ∃ v : VLevel, v.WF U ∧ c = quotLiftName ∧ us = [u,v] ∧ env.universeAt v = l := by
  rw [layout] at same
  obtain ⟨_,bs,v,splitAt,rfl⟩ := FixedTarget.exposed (a := a) (us := [u]) (j := 0)
    (L := env.universeAt) (m := l) same
  have right := (HeadDirectory.Target.good wf splitAt).2
  have pair : HeadDirectory.Good U [u,v] := by simp [HeadDirectory.Good,left,right]
  have chosen := (found.under_quotient path u).2.2.1 v
  obtain ⟨eq,levels⟩ := separate.name _ _ _ _ active enabled wf pair
    ((layout c us).trans (same.trans chosen.symm))
  exact ⟨v,right,eq,levels,rfl⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
