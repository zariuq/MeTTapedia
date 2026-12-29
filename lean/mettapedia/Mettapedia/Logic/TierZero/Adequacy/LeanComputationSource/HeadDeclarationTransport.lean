module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadDeclarations

/-!
# Transporting later public types through an interpretation

A forward interpretation need not have an inverse to lift through
type-only publications. A fresh name remains available at every
level vector. The translated public type is formed before adding
the new symbol.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace HeadAction

open LeanDeclarations.Revised (constant_iff Admits)
open ProjectionUniverses (Stable)

def Reserves (t u : Theory) (φ : Expr → Expr) :=
  ∀ ⦃n⦄, t.env.lookup n = none →
    u.env.lookup n = none ∧ ∀ ls, φ (.const n ls) = .const n ls

variable {a t u v : Theory} {φ ψ : Expr → Expr} {n : Name} {k : Nat} {T : Expr}
    {p : AxiomPolicy} {ci : ConstInfo}

theorem Reserves.compose (outer : Reserves t u φ) (inner : Reserves a t ψ) :
    Reserves a u (φ ∘ ψ) := by
  intro n free
  obtain ⟨mid,fixed⟩ := inner free
  obtain ⟨target,unchanged⟩ := outer mid
  refine ⟨target,?_⟩
  intro ls
  rw [Function.comp_apply,fixed,unchanged]

theorem Reserves.extend (h : Reserves t u φ) (ci : ConstInfo) :
    Reserves (t.append [ci]) (declare u ci.name ci.hideProof.uvars (φ ci.hideProof.type)) φ := by
  intro n missing
  obtain ⟨prior,ne⟩ := absent missing
  obtain ⟨empty,keep⟩ := h prior
  exact ⟨(Env.lookup_extend_ne u.env
    (.axiomInfo ci.name ci.hideProof.uvars (φ ci.hideProof.type) false) ne).trans empty,keep⟩

theorem Declaration.ordinary (valid : t.Valid) (stable : Stable t) (step : Admits p t (.constant ci))
    (legal : constAllowed .safe ci.hideProof) : Declaration t ci.name ci.hideProof.uvars ci.hideProof.type := by
  obtain ⟨free,_,single⟩ := constant_iff.mp step
  obtain ⟨l,type⟩ := TypeFormation.ordinary single legal
  exact ⟨free,(valid.stored type).1,known_type single,⟨l,type⟩,fun ⦃_ ls⦄ wf _ =>
    ⟨l.inst ls,stable.specialize valid.revision wf type⟩⟩

theorem Interprets.formation (h : Interprets t u φ)
    (formed : RevisionProducts.Formed t .safe k [] T) : RevisionProducts.Formed u .safe k [] (φ T) := by
  obtain ⟨l,typed⟩ := formed
  have mapped := h.empty typed
  rw [h.action.sort] at mapped
  exact ⟨l,mapped⟩

theorem Declaration.map (d : Declaration t n k T)
    (h : Interprets t u φ) (names : Reserves t u φ) : Declaration u n k (φ T) := by
  refine ⟨(names d.free).1,h.action.closed d.closed,h.action.valid d.levels,h.formation d.domain,?_⟩
  intro U ls wf size
  rw [← h.action.levels]
  exact h.formation (d.instances wf size)

theorem Interprets.extend (h : Interprets t u φ) (names : Reserves t u φ)
    (valid : t.Valid) (other : u.Valid) (free : t.env.lookup ci.name = none)
    (closed : ci.hideProof.type.ClosedN 0) (plain : ¬ RecordSymbol ci.hideProof)
    (fixed : ci.hideProof.deltaValue? = none) :
    Interprets (t.append [ci]) (declare u ci.name ci.hideProof.uvars (φ ci.hideProof.type)) φ := by
  obtain ⟨vacant,name⟩ := names free
  have next := declaration_valid other vacant ci.hideProof.uvars (h.action.closed closed)
  have extend := declares vacant ci.hideProof.uvars (φ ci.hideProof.type)
  have new := declared other ci.hideProof.uvars (φ ci.hideProof.type) ci.name
  have record {n item} (hit : (t.append [ci]).visible.lookup n = some item)
      (kind : RecordSymbol item) : t.visible.lookup n = some item := by
    rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
    · exact (plain kind).elim
    exact prior
  refine ⟨⟨valid.revision,next.revision,?_,fun _ p => h.projections p,fun _ p => h.eta p,
    fun hit => h.literals (record hit .family)⟩,h.action,next.hidden,?_,?_,?_⟩
  · intro n item hit kind
    obtain ⟨prior,keep,head⟩ := h.record (record hit kind) kind
    exact ⟨extend.visible.lookup prior,keep,head⟩
  · intro U n item ls ms hit safe dom wf wf' size eq
    rcases PrintedNames.original valid hit with ⟨rfl,rfl⟩ | prior
    · rw [name,name,h.action.levels]
      exact .constDF new ⟨by nofun,by nofun⟩ (h.action.valid dom) wf wf' size eq
    exact (h.constant prior safe dom wf wf' size eq).weakenTheory extend
  · intro U n item x ls hit safe body dom val wf size
    rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
    · rw [fixed] at body; cases body
    exact (h.delta prior safe body dom val wf size).weakenTheory extend
  · intro U df ls law safe left right ty wf size
    exact (h.equation (previous valid law) safe left right ty wf size).weakenTheory extend

theorem Declarations.transfer (steps : Declarations t v) (valid : t.Valid) (other : u.Valid)
    (h : Interprets t u φ) (names : Reserves t u φ) :
    ∃ w, Declarations u w ∧ Interprets v w φ ∧ Reserves v w φ := by
  induction steps with
  | start => exact ⟨_,.start,h,names⟩
  | @add a n k T before d ih =>
    obtain ⟨_,prior,move,keep⟩ := ih
    let ci := ConstInfo.axiomInfo n k T false
    exact ⟨_,.add prior (d.map move keep),
      move.extend (ci := ci) keep (before.valid valid) (prior.valid other)
        d.free d.closed (by intro bad; cases bad) rfl,keep.extend ci⟩

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
