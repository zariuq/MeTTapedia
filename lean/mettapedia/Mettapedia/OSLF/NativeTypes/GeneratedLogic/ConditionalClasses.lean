module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalCompilation

/-!
# Typed conditional labels on scoped equation classes

The class of the initial state can first be placed by a context label.
Only then do we expose a concrete typed redex. The fibre below keeps
the chosen redex, result representative, witness and ordered formation
choices. Compilation is an equivalence at precisely these observations.
It neither chooses the unrecorded local fillers nor certifies the typing
of arbitrary unannotated steps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open TypedFirings (compile)
open Quantified.Equations

variable {L : LanguageDef.Source} (env : RelationEnv) (S : Sites L) (free : FreeTypeContext)
    (mode : LanguageReading) (a b : TypeExpr)
    (s : Class env L mode) (l : StepLabel) (t : Class env L mode) (q : Observation)

/-- The class-level question with a typed root and arbitrary endpoint
representatives. The root is tested at the base of a context label. -/
def placed (run : Action) : Prop :=
  q.requested = l.base ∧ ∃ p u : State, positioned env L mode l s p ∧
    run [] a b p.val u.val q ∧ project env L mode u = t

abbrev Events := Explanation env L mode s l t × List S.Site

def SourceFibre := {e : Events env S mode s l t //
    q.requested = l.base ∧ Authored env S (HasType L free) [] a b
      e.1.redex.val e.1.contractum.val e.1.witness e.2 q}

def TargetFibre := {e : Events env S mode s l t //
    q.requested = l.base ∧ Emitted (compile env S) (HasType L free) [] a b
      e.1.redex.val e.1.contractum.val e.1.witness e.2 q}

def eventEquiv :
    SourceFibre env S free mode a b s l t q ≃ TargetFibre env S free mode a b s l t q where
  toFun e := ⟨e.val,e.property.1,emitted_iff.mpr e.property.2⟩
  invFun e := ⟨e.val,e.property.1,emitted_iff.mp e.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem eventEquiv_fields (e : SourceFibre env S free mode a b s l t q) :
    let issued := eventEquiv env S free mode a b s l t q e
    issued.val.1.witness = e.val.1.witness ∧ issued.val.2 = e.val.2 ∧
      fields (TypedConversion.machine (compile env S)) [] issued.val.2 issued.val.1.witness = q.payloads ∧
      Sorted (HasType L free) q.payloads := by
  let issued := eventEquiv env S free mode a b s l t q e
  exact ⟨rfl,rfl,issued.property.2.2.2,issued.property.2.formation.2.2.1⟩

theorem placed_iff (direct : S.direct) (reference : mode.rules = .reference) :
    placed env mode a b s l t q (inProgram (compile env S) (HasType L free)) ↔
      Nonempty (TargetFibre env S free mode a b s l t q) := by
  constructor
  · rintro ⟨request,p,u,before,⟨w,ids,fired⟩,after⟩
    obtain ⟨valid,selected⟩ := actual (free := free) direct fired
    have step : RuleValid env L mode.rules p.val w u.val := by rw [reference]; exact valid
    exact ⟨⟨(⟨p,u,w,before,step,after,request ▸ selected⟩,ids),request,fired⟩⟩
  · rintro ⟨⟨⟨e,ids⟩,request,run⟩⟩
    exact ⟨request,e.redex,e.contractum,e.before,⟨_,ids,run⟩,e.after⟩

theorem typed_reflection (direct : S.direct) (reference : mode.rules = .reference) :
    placed env mode a b s l t q (inProgram (compile env S) (HasType L free)) ↔
      Nonempty (SourceFibre env S free mode a b s l t q) :=
  (placed_iff env S free mode a b s l t q direct reference).trans
    (eventEquiv env S free mode a b s l t q).symm.nonempty_congr

theorem no_extra_edge (direct : S.direct) (reference : mode.rules = .reference)
    (seen : placed env mode a b s l t q (inProgram (compile env S) (HasType L free))) :
    (quotient env L mode).step s l t := by
  obtain ⟨e⟩ := (typed_reflection env S free mode a b s l t q direct reference).mp seen
  exact (step_iff env L mode s l t).mpr ⟨e.val.1⟩

/-- For resolved families, the selected row can differ from its source
row. Replay uses that table and recovers the source label and its
formation order along the declared map of ordinals. -/
theorem resolve {rows : List RewriteRule} {origin : ℕ → ℕ} {A : Type}
    {read : ℕ → Option A} {record : S.Site → A}
    (table : S.represented rows origin read record)
    {Γ p u w ids}
    (event : Emitted (compile env S) (HasType L free) Γ a b p u w ids q) :
    ∃ actual, StepValid env {L with «rewrites» := rows} p actual u ∧
      q.requested.admits (actual.mapRules origin) = true ∧
      positions (actual.mapRules origin) = q.order ∧
      (positions actual).mapM read = some (ids.map record) := by
  obtain ⟨tr,rfl,admitted,_⟩ := emitted_iff.mp event
  obtain ⟨v,valid,same,words⟩ := tr.projects table
  exact ⟨v,valid,by rw [same]; exact admitted.1,by rw [same]; exact admitted.2,words⟩

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
