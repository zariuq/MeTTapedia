module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSource
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Substitution
public import Mettapedia.OSLF.MeTTaIL.GeneralOccurrenceModalReadouts
public import Mettapedia.OSLF.NativeTypes.Generation.Occurrences
public import Mettapedia.GSLT.Core.CoveredObservations

/-!
# Replaying the position of a typed firing

A checked step may first convert its input to a different representative.
Its address belongs to that representative. At this address both reading
and writing commute with substitution in the ambient scope. Each binder
lifts the assignment and each collection retains its displayed positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OccurrencePlugging

open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts GeneralTypedSites GeneralOccurrenceFrontier
open OccurrenceZipperAddress (termZipperAt? binderCount)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug childAt children withChildAt)
open Mettapedia.OSLF.NativeTypes.Generation.Occurrences (selected_subtermAt)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment substitute lift lift_zero lift_lift)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ContextSubstitution
  (transport atHole substitute_fill)

/-- Replace a selected occurrence by an arbitrary new term, preserving
every sibling. The position is computed from the original zipper. -/
theorem plug_fill (c : OneHoleContext) (old new : Pattern) :
    plug (c.fill old) (contextAddress c) new = some (c.fill new) := by
  induction c with
  | hole => rfl
  | apply _ _ _ _ ih | collection _ _ _ _ _ ih
  | lambda _ _ ih | multiLambda _ _ _ ih | substBody _ _ ih | substReplacement _ _ ih =>
    simp [OneHoleContext.fill,contextAddress,plug,childAt,children,withChildAt,ih]

/-- An assignment can change the shapes of the siblings. Their lengths
as lists of children and the binder arities on the route are unchanged. -/
theorem transport_shape (σ : Assignment) (c : OneHoleContext) :
    contextAddress (transport σ c) = contextAddress c ∧
    binderCount (transport σ c) = binderCount c ∧
    atHole σ c = lift (binderCount c) σ := by
  induction c generalizing σ with
  | hole => simp [transport,contextAddress,binderCount,atHole]
  | apply _ _ _ _ ih | collection _ _ _ _ _ ih | substReplacement _ _ ih =>
    simp [transport,contextAddress,binderCount,atHole,ih]
  | lambda _ _ ih | multiLambda _ _ _ ih | substBody _ _ ih =>
    simp [transport,contextAddress,binderCount,atHole,ih,lift_lift]

/-- Reading or changing a subterm at the same physical address commutes
with an arbitrary simultaneous substitution. The local scope is computed
by crossing exactly the binders above the hole. -/
theorem through (σ : Assignment) (c : OneHoleContext) (old new : Pattern) :
    let localAction := substitute (lift (binderCount c) σ)
    let subject := substitute σ (c.fill old)
    subtermAt subject (contextAddress c) = some (localAction old) ∧
    plug subject (contextAddress c) (localAction new) = some (substitute σ (c.fill new)) := by
  obtain ⟨addr,_,localLift⟩ := transport_shape σ c
  dsimp only
  rw [substitute_fill,substitute_fill,localLift,← addr]
  exact ⟨selected_subtermAt (Selects.of_fill _ _),plug_fill ..⟩

variable {q : Request}

/-- Recompute a destination using only the independently interpreted
address, the representative, the two scope sizes, and the local result. -/
def replay (σ : Assignment) (r : Answer q) : Option Pattern :=
  let step := r.val.firing
  let site := step.job.site
  plug (substitute σ r.val.representative) site.address
    (substitute (lift (site.focusBound.length - q.bound.length) σ) step.localTarget)

/-- The marker test recovers the *entire* transported context, including
the other bag occurrences. The actual contractum test uses no marker. -/
theorem at_firing (σ : Assignment) (r : Answer q) (mark : String) :
    let site := r.val.firing.job.site
    let d := site.focusBound.length - q.bound.length
    let c := transport σ site.context
    d = binderCount c ∧ contextAddress c = site.address ∧
    termZipperAt? (c.fill (.fvar mark)) site.address = some (mark,c) ∧
    subtermAt (substitute σ r.val.representative) site.address =
      some (substitute (lift d σ) site.focus) ∧
    replay σ r = some (substitute σ r.val.target) := by
  intro site d c
  have licensed := r.property.2.1.2
  obtain ⟨addr,count,_⟩ := transport_shape σ site.context
  have depth : d = binderCount site.context := by
    unfold d
    rw [licensed.binder_depth,Nat.add_sub_cancel_left]
  have atSite : contextAddress c = site.address := addr.trans licensed.address_eq.symm
  refine ⟨depth.trans count.symm,atSite,?_,?_⟩
  · rw [← atSite]
    exact EvaluationScopedSource.zipper_fill c mark
  · have square := through σ site.context site.focus r.val.firing.localTarget
    rw [licensed.source_eq,← licensed.address_eq,← depth,← r.property.2.2.2.2.1] at square
    exact square

theorem replay_eq (σ : Assignment) (r : Answer q) :
    replay σ r = some (substitute σ r.val.target) :=
  (at_firing σ r "").2.2.2.2

open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt)
open Mettapedia.GSLT.LanguageDef.DeclaredOccurrences (substitute_bvar substitute_lift_bvar)

theorem renamed (ρ : Nat → Nat) (r : Answer q) :
    let site := r.val.firing.job.site
    let d := site.focusBound.length - q.bound.length
    plug (renameAmbientBVarsAt ρ 0 r.val.representative) site.address
      (renameAmbientBVarsAt ρ d r.val.firing.localTarget) =
      some (renameAmbientBVarsAt ρ 0 r.val.target) := by
  simpa only [replay,substitute_bvar,substitute_lift_bvar] using
    replay_eq (fun i => .bvar (ρ i)) r

open GeneralOccurrenceNativeReceipts (asInteraction)
open GeneralOccurrenceSemantics (gslt)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndexedOperational (allNext)

/-- No equality of results, even literal equality, can merge two
different addresses in the native interaction. -/
theorem distinct_events (r t : Answer q)
    (diff : r.val.firing.job.site.address ≠ t.val.firing.job.site.address) :
    asInteraction q.plan q.bound q.expected r ≠ asInteraction q.plan q.bound q.expected t :=
  fun eq => diff (congrArg (fun event => event.site.2.1) eq)

/-- No visit is dropped by address replay. This equality of lists
preserves the position and multiplicity of every emitted answer. -/
theorem order (σ : Assignment) (s : State q) :
    s.answers.filterMap (replay σ) = (targets q s).map (substitute σ) := by
  have eq : replay (q := q) σ = fun r => some (substitute σ r.val.target) :=
    funext (replay_eq σ)
  rw [eq,List.filterMap_eq_map',targets,List.map_map]
  rfl

/-- Forget duplicate destinations only after replaying every address. -/
def destinations (s : State q) : List Pattern :=
  (s.answers.filterMap (replay .bvar)).eraseDups

theorem certified {s : State q} (ready : Admitted q) (done : checkCertificate q s)
    (y : Pattern) :
    (∃ z ∈ destinations s, (gslt q.plan q.bound q.expected).Equiv z y) ↔
      (gslt q.plan q.bound q.expected).Step q.root y := by
  rw [← certified_successor_classes ready done]
  simp only [destinations,order,targets,List.mem_eraseDups,List.map_map,
    Function.comp_def,ContextSubstitution.substitute_id,List.mem_map]
  constructor
  · rintro ⟨_,⟨r,h,rfl⟩,eq⟩
    exact ⟨r,h,eq⟩
  · rintro ⟨r,h,eq⟩
    exact ⟨_,⟨r,h,rfl⟩,eq⟩

/-- One successful replay settles possibility on a partial frontier. -/
theorem early {s : State q} (P : EquationPredicate (gslt q.plan q.bound q.expected))
    (hit : ∃ y ∈ destinations s, P y) :
    semanticDiamond (gslt q.plan q.bound q.expected) P q.root := by
  simp only [destinations,order,targets,List.mem_eraseDups,List.map_map,
    Function.comp_def,ContextSubstitution.substitute_id,List.mem_map] at hit
  obtain ⟨_,⟨r,_,rfl⟩,yes⟩ := hit
  exact (gsltDiamond_spec ..).mpr ⟨_,emitted_step q r,yes⟩

/-- Certified exhaustive search suffices also for the other polarities,
including for tests containing further modalities. -/
theorem outgoing {s : State q} (ready : Admitted q) (done : checkCertificate q s)
    (P : EquationPredicate (gslt q.plan q.bound q.expected)) :
    (semanticDiamond (gslt q.plan q.bound q.expected) P q.root ↔
      ∃ y ∈ destinations s, P y) ∧
    (allNext P q.root ↔ ∀ y ∈ destinations s, P y) := by
  refine ⟨⟨?_,early P⟩,⟨?_,?_⟩⟩
  · intro possible
    obtain ⟨y,step,yes⟩ := (gsltDiamond_spec ..).mp possible
    obtain ⟨z,inside,eq⟩ := (certified ready done y).mpr step
    exact ⟨z,inside,(P.property eq).mpr yes⟩
  · intro all y inside
    exact all y ((certified ready done y).mp
      ⟨y,inside,(gslt q.plan q.bound q.expected).equations.iseqv.refl _⟩)
  · intro all y step
    obtain ⟨z,inside,eq⟩ := (certified ready done y).mpr step
    exact (P.property eq).mp (all z inside)

#print axioms renamed
#print axioms distinct_events
#print axioms order
#print axioms early
#print axioms outgoing
#print axioms plug_fill
#print axioms at_firing

end Mettapedia.GSLT.Compilation.Correctness.OccurrencePlugging
