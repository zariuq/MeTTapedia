module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
public import Mettapedia.GSLT.Control.FrameEnumeration

/-!
# Effective contextual search on an authored program

The root interpreter enumerates the solutions of recursive conditions.
Its replies feed the selected frames. The program can observe equality,
declared conversion, a single contraction, a path, or a path up to
conversion. All five searches use increasing finite approximations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages

open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (StepWith StepValid)
open Mettapedia.GSLT.Control (FrameSet FramedAt)
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open ConditionalSearch (representatives representatives_exact contractions contractions_exact)
open ContextualReduction (sourceRoot observed)

private theorem widen {F : FrameSet} {first last : Pattern → Pattern → Prop}
    (incl : ∀ s t, first s t → last s t) {s t : Pattern} {p : Address}
    (step : FramedAt F first s p t) : FramedAt F last s p t := by
  induction step with
  | root one => exact .root (incl _ _ one)
  | argument f h _ ih => exact .argument f h ih
  | port avoid f h b _ ih => exact .port avoid f h b ih
  | consume f h _ ih => exact .consume f h ih
  | keep f h _ ih => exact .keep f h ih
  | group f ne cut one => exact .group f ne cut (incl _ _ one)
  | segment f segment one => exact .segment f segment (incl _ _ one)

namespace Stage

variable (A : Stage)

abbrev root := StepWith (ScopedContexts.policy A.provider A.definition A.reading)
  A.provider A.definition

/-- All fresh openings share an address, but each can admit its own
witness of the chosen contraction. -/
theorem source_step (x y : Pattern) :
    A.source.Step x y ↔ ∃ a b, A.source.Equiv x a ∧
      (∃ p, FramedAt A.places A.root a p b) ∧ A.source.Equiv b y := by
  constructor
  · rintro ⟨event,a,b,pre,fire,post⟩
    exact ⟨a,b,pre,⟨event.address,widen (first := sourceRoot A.provider A.definition A.reading event.event)
      (last := A.root)
      (fun _ _ ⟨w,_,step⟩ => ⟨w,step⟩) fire⟩,post⟩
  · rintro ⟨a,b,pre,⟨p,fire⟩,post⟩
    let visible : ContextualReduction.Event := fun s w t =>
      StepValid A.provider A.definition s w t
        (ScopedContexts.policy A.provider A.definition A.reading)
    refine ⟨⟨p,visible⟩,a,b,pre,?_,post⟩
    exact widen (first := A.root) (last := sourceRoot A.provider A.definition A.reading visible)
      (fun _ _ ⟨w,step⟩ => ⟨w,step,step⟩) fire

/-- A search uses exactly the syntactic positions in its reading.
Hints retain the same meaning as their later enumerated copies. -/
structure Guide (A : Stage) where
  literals : List String
  supported : Control.FrameEnumeration.Supported A.places A.root literals
  terms : List Pattern := []
  places : List Address := []

namespace Guide

variable {A} (g : Guide A)

def rewrites (n : Nat) (s : Pattern) : List Pattern :=
  Control.FrameEnumeration.outputs A.places g.literals
    (contractions g.terms A.provider A.definition A.reading) g.places n s

theorem rewrites_exact (s : Pattern) :
    Enumerates (fun n => g.rewrites n s) (fun t => ∃ a, FramedAt A.places A.root s a t) :=
  Control.FrameEnumeration.outputs_exact
    (contractions_exact g.terms A.provider A.definition A.reading) g.supported g.places s

def convert := representatives g.terms A.provider A.definition

theorem convert_exact (x : Pattern) :
    Enumerates (fun n => g.convert n x) (A.source.Equiv x) :=
  representatives_exact g.terms A.provider A.definition x

def steps (n : Nat) (s : Pattern) :=
  (g.convert n s).flatMap fun a => (g.rewrites n a).flatMap (g.convert n)

theorem steps_exact (s : Pattern) :
    Enumerates (fun n => g.steps n s) (A.source.Step s) := by
  constructor
  · intro n t member
    obtain ⟨a,before,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨b,one,after⟩ := List.mem_flatMap.mp rest
    exact (A.source_step s t).mpr ⟨a,b,(g.convert_exact s).sound n a before,
      (g.rewrites_exact a).sound n b one,(g.convert_exact b).sound n t after⟩
  · intro t h
    obtain ⟨a,b,before,one,after⟩ := (A.source_step s t).mp h
    obtain ⟨i,u⟩ := (g.convert_exact s).complete a before
    obtain ⟨j,v⟩ := (g.rewrites_exact a).complete b one
    obtain ⟨k,w⟩ := (g.convert_exact b).complete t after
    exact ⟨max (max i j) k,fun n le => List.mem_flatMap.mpr ⟨a,u n (by omega),
      List.mem_flatMap.mpr ⟨b,v n (by omega),w n (by omega)⟩⟩⟩

def paths (n : Nat) (s : Pattern) := boundedEndpoints g.steps n s

theorem paths_exact (s : Pattern) :
    Enumerates (fun n => g.paths n s) (A.source.MultiStep s) := by
  have e := endpoints_enumerate (step := A.source.Step) (next := g.steps) g.steps_exact s
  constructor
  · intro n t h
    have path := e.sound n t h
    clear h
    induction path with
    | refl => exact .refl _
    | tail _ one ih => exact PathsModulo.snoc ih one
  · intro t h
    apply e.complete t
    exact GSLT.MultiStep.rec (S := A.source)
      (motive := fun a b _ => Relation.ReflTransGen A.source.Step a b)
      (fun _ => .refl) (fun edge _ ih => .head edge ih) h

def answers (n : Nat) (s : Pattern) : Test → List Pattern
  | .same => [s]
  | .equivalent => g.convert n s
  | .contraction => g.steps n s
  | .reach => g.paths n s
  | .modulo => (g.paths n s).flatMap (g.convert n)

theorem answers_exact (s : Pattern) (query : Test) :
    Enumerates (fun n => g.answers n s query) (fun t => query.holds A.source s t) := by
  cases query with
  | same =>
    exact ⟨fun _ _ h => (List.mem_singleton.mp h).symm,
      fun _ h => ⟨0,fun _ _ => List.mem_singleton.mpr (Eq.symm h)⟩⟩
  | equivalent => exact g.convert_exact s
  | contraction => exact g.steps_exact s
  | reach => exact g.paths_exact s
  | modulo =>
    exact (g.paths_exact s).bind (k := fun t n => g.convert n t)
      (post := fun s t => A.source.Equiv s t) (fun t _ => g.convert_exact t)

/-- The local search at a selected parse can recover the observation
with the same two endpoints in the program issued for that parse. -/
theorem evidence (s t : Pattern) (query : Test) :
    (∃ n, t ∈ g.answers n s query) ↔ Nonempty (A.Evidence A.result s t query) := by
  rw [← A.evidence_iff]
  exact ⟨fun ⟨n,h⟩ => (g.answers_exact s query).sound n t h,fun h => by
    obtain ⟨n,after⟩ := (g.answers_exact s query).complete t h
    exact ⟨n,after n le_rfl⟩⟩

end Guide
end Stage

#print axioms Stage.source_step
#print axioms Stage.Guide.answers_exact
#print axioms Stage.Guide.evidence

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
