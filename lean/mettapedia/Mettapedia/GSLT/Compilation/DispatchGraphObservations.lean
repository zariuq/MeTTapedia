module

public import Mettapedia.GSLT.Compilation.DispatchReplyGraph
public import Mettapedia.GSLT.Compilation.TerminalPublications

/-! # Deciding publication equivalence on closed dispatch graphs

The original services and the emitted control machine are explored
independently. Once both reachable regions close, comparison decides
agreement for every possible publication and every universal publication
predicate, including divergence before publication. A discrepancy remains
available to the caller in the two returned summaries.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ServiceReplyGraph

def Summary.map {A B : Type} [DecidableEq B] (f : A → B) (s : Summary A) : Summary B :=
  ⟨s.replies.image f,s.total⟩

theorem Summary.accepts_map {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B) (s : Summary A) (p : B → Prop) :
    (s.map f).accepts p ↔ s.accepts (fun a => p (f a)) := by simp [Summary.map,Summary.accepts]

/-- Single-publication queries recover the support. The universal predicate
that accepts any publication recovers whether publication is inevitable. -/
theorem Summary.eq_iff {A : Type} [DecidableEq A] (s t : Summary A) : s = t ↔
    (∀ a, a ∈ s.replies ↔ a ∈ t.replies) ∧ (∀ p : A → Prop, s.accepts p ↔ t.accepts p) := by
  constructor
  · rintro rfl; exact ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  · rintro ⟨support,all⟩
    have same := Finset.ext support
    have total : s.total = true ↔ t.total = true := by simpa [Summary.accepts] using all (fun _ => True)
    have sameTotal : s.total = t.total := by simpa using total
    cases s; cases t
    congr

end Mettapedia.GSLT.Compilation.ServiceReplyGraph

namespace Mettapedia.GSLT.Compilation.DispatchGraphObservations
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.LinearCongruence (enabled steps_eq)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open ServiceReplyGraph
open AuthoredDispatchMachine (Derived)
open DerivedEvaluator (Output)
open DispatchRunRefinement (Budget guest visible publish checkpoint visible_publish publish_injective)
open DispatchSourceResolution (Result Resolves MustResolve)
open DeterministicSegments (successors successors_exact stopped stopped_sound firstReply)
open TerminalPublications (observe)
open InevitableObservation (Inevitable)

structure Comparison where
  source : Summary Result
  emitted : Summary Pattern

def compareGraphs (out : Output) (env : RelationEnv) (b : Budget) (w : Pattern) : Option Comparison :=
  match out.boundary with
  | .term => none
  | .dispatch d => do
    let src ← DispatchReplyGraph.resolve (guest d env) b d.declaration.arms w
    let next := successors env out.entry.language.eraseBinderMetadata b.premiseDepth
    let obs := observe (visible out d)
    let actual ← summarize next obs b.machineSteps (checkpoint out d (.scan 0 w))
    guard (∀ t ∈ actual.replies, stopped next t = true)
    return ⟨src,actual⟩

structure Correct (out : Output) (env : RelationEnv) (d : Derived) (w : Pattern) (c : Comparison) : Prop where
  source : Describes c.source (Resolves (guest d env) d.declaration.arms w) (MustResolve (guest d env) d.declaration.arms w)
  emitted : Describes c.emitted (fun y => Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata)
      (checkpoint out d (.scan 0 w)) y ∧ visible out d y = true)
    (fun p => Inevitable (Step env out.entry.language.eraseBinderMetadata) (fun y => visible out d y = true ∧ p y)
      (checkpoint out d (.scan 0 w)))

theorem compare_correct (out : Output) (env : RelationEnv) (b : Budget) (d : Derived) (w : Pattern) (c : Comparison)
    (port : out.boundary = .dispatch d) (ok : compareGraphs out env b w = some c) : Correct out env d w c := by
  simp only [compareGraphs,port] at ok
  obtain ⟨s,hs,after⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,ht,finish⟩ := Option.bind_eq_some_iff.mp after
  obtain ⟨_,guarded,returned⟩ := Option.bind_eq_some_iff.mp finish
  obtain rfl := Option.some.inj returned
  have terminals : ∀ z ∈ t.replies, stopped (successors env out.entry.language.eraseBinderMetadata b.premiseDepth) z = true := by
    simpa [guard] using guarded
  obtain ⟨may,must⟩ := exact_summary (fun _ _ h => successors_exact h) _ _ _ ht
  have st := fun z (first : firstReply (Step env out.entry.language.eraseBinderMetadata) (observe (visible out d))
      (checkpoint out d (.scan 0 w)) z) => stopped_sound (fun _ _ h => successors_exact h) (terminals z ((may z).mpr first))
  exact ⟨DispatchReplyGraph.resolve_exact _ _ _ _ hs,⟨fun z => (may z).trans (TerminalPublications.first_iff st z),
    fun p => (must p).trans (TerminalPublications.every_iff st p)⟩⟩

def agrees (out : Output) (d : Derived) (c : Comparison) : Bool := c.source.map (publish out d) == c.emitted

/-- A completed comparison decides agreement for the entire indicated
observation fragment on this input, including visible target states outside
the image of a source publication. -/
theorem agreement_iff (out : Output) (env : RelationEnv) (d : Derived) (w : Pattern) (c : Comparison) (valid : Correct out env d w c) :
    agrees out d c = true ↔
      (∀ y, (∃ r, Resolves (guest d env) d.declaration.arms w r ∧ publish out d r = y) ↔
        Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) (checkpoint out d (.scan 0 w)) y ∧ visible out d y = true) ∧
      (∀ p : Pattern → Prop, MustResolve (guest d env) d.declaration.arms w (fun r => p (publish out d r)) ↔
        Inevitable (Step env out.entry.language.eraseBinderMetadata) (fun y => visible out d y = true ∧ p y)
          (checkpoint out d (.scan 0 w))) := by
  have support (y : Pattern) : y ∈ (c.source.map (publish out d)).replies ↔
      ∃ r, Resolves (guest d env) d.declaration.arms w r ∧ publish out d r = y := by
    simp only [Summary.map,Finset.mem_image,valid.source.possible]
  simp only [agrees,beq_iff_eq,Summary.eq_iff,support,valid.emitted.possible,Summary.accepts_map,
    valid.source.universal,valid.emitted.universal]

theorem public_exact (out : Output) (env : RelationEnv) (b : Budget) (w : Pattern) (d : Derived) (c : Comparison)
    (port : out.boundary = .dispatch d) (ok : compareGraphs out env b w = some c) (same : agrees out d c = true)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (provider : out.Provider env)
    (reading : enabled out.entry.language.eraseBinderMetadata)
    (r : Result) (typedStart : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty [] (.base out.code.sort) (checkpoint out d (.scan 0 w)))
    (typedGoal : LanguageDef.WellSorted.OpenPatternWellSorted out.entry.language.eraseBinderMetadata
      LanguageDef.WellSorted.FreeTypeContext.empty [] (.base out.code.sort) (publish out d r)) :
    ((∃ depth fuel, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d r) fuel depth = .yes) ↔
      Resolves (guest d env) d.declaration.arms w r) ∧
    (∀ fuel depth, out.target.reach env [] (checkpoint out d (.scan 0 w)) (publish out d r) fuel depth = .no →
      ¬ Resolves (guest d env) d.declaration.arms w r) := by
  have law := ((agreement_iff _ _ _ _ _ (compare_correct _ _ _ _ _ _ port ok)).mp same).1 (publish out d r)
  simp only [(publish_injective out d).eq_iff,exists_eq_right,visible_publish,and_true] at law
  rw [law,← steps_eq env reading]
  exact DerivedEvaluator.equationFree_reach_exact out env provider free []
    (fun _ => LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty) ⟨_,typedStart⟩ ⟨_,typedGoal⟩
end Mettapedia.GSLT.Compilation.DispatchGraphObservations
