module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringObservations

/-!
# Finite histories of authored firings after transport

Each event retains the source judgment and visible ordered data from
its firing. On a given pair of typed endpoints the ordinary proof
enumerator returns precisely those data. We can move an ambient
history along any morphism of ind-objects, choose one stage for the
result, and realize all its firings there at one finite bound.

A per-declaration observation gives a chronological record if it is
stable on the chosen application of each rule. Its values may be
noncommutative. Equal rule numbers at different stages have no such
stability in general.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (inject)
open DependentJudgments.Objects (Advice)
open ResolvedCollections (Visit)

variable {n : Nat} {A B : SharedStage n}

namespace Firing

abbrev Fields (A : SharedStage n) :=
  Witness × List A.program.Offer × List RelationReads.Use

def fields (d : Firing A) : Fields A :=
  (d.proof,d.visits.map Visit.offer,d.support)

/-- The selected applications are already recorded by the typed machine. -/
def discover (x y : A.State) (hint : Advice) (k : Nat) : List (Fields A) :=
  (A.program.explore (A.boundary x y) A.env A.domain hint x.term k).filterMap fun event =>
    if event.2.target = y.term then
      some (event.2.proof,event.2.data,event.1.answers.map (·.use))
    else none

theorem issued_at (hint : Advice) (d : Firing A) :
    ∃ k, d.fields ∈ discover d.source d.target hint k := by
  obtain ⟨v,z,entries,proof,term,ids⟩ := d.event
  obtain ⟨k,seen⟩ := SharedJudgments.Reading.ObjectProgram.Event.discovered A.program
    (A.boundary d.source d.target) A.env A.domain hint d.source.term z
  refine ⟨k,List.mem_filterMap.mpr ⟨_,seen,?_⟩⟩
  simp only [fields,term,proof,ids,entries,ite_true]

theorem discover_iff (x y : A.State) (hint : Advice) (v : Fields A) :
    (∃ k, v ∈ discover x y hint k) ↔
      ∃ d : Firing A, d.source = x ∧ d.target = y ∧ d.fields = v := by
  constructor
  · rintro ⟨k,seen⟩
    obtain ⟨⟨table,z⟩,_,result⟩ := List.mem_filterMap.mp seen
    dsimp only at result
    split at result
    · rename_i term
      obtain ⟨vs,ran,recorded⟩ := z.checked
      rw [term] at ran
      exact ⟨⟨x,y,z.proof,vs,_,table,rfl,ran⟩,rfl,rfl,by
        simp only [fields,recorded]; exact Option.some.inj result⟩
    · contradiction
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact issued_at hint d

/-- At fixed endpoints this observation is faithful to the firing.
It observes the supplied entries. Derivations justifying those entries
are kept by the judgment checker independently. -/
theorem determined {d e : Firing A} (source : d.source = e.source) (target : d.target = e.target)
    (same : d.fields = e.fields) : d = e := by
  obtain ⟨w,vs⟩ := Prod.mk.inj same
  obtain ⟨choices,entries⟩ := Prod.mk.inj vs
  exact Firing.ext source target w (List.map_injective_iff.mpr Visit.offer_injective choices) entries

end Firing

noncomputable section

namespace Movement

variable {X Y : IndDiagram (SharedStage n)}

/-- The bound may depend on the receiving stage, but serves all
occurrences of the local path, in particular both uses of a rule. -/
theorem uniform (hint : Advice) (ds : List (Movement A)) :
    ∃ b, ∀ d ∈ ds, ∃ k ≤ b,
      d.firing.fields ∈ Firing.discover d.firing.source d.firing.target hint k := by
  induction ds with
  | nil => exact ⟨0,fun _ e => nomatch e⟩
  | cons d ds ih =>
    obtain ⟨i,found⟩ := d.firing.issued_at hint
    obtain ⟨j,more⟩ := ih
    refine ⟨max i j,fun e m => ?_⟩
    rcases List.mem_cons.mp m with rfl|inside
    · exact ⟨i,Nat.le_max_left _ _,found⟩
    · obtain ⟨k,le,yes⟩ := more _ inside
      exact ⟨k,le.trans (Nat.le_max_right ..),yes⟩

/-- A single receiving stage realizes every occurrence after moving
the history. Endpoints, occurrence order and repetitions are retained. -/
theorem replay (f : X.value ⟶ Y.value) (hint : Advice)
    {x y : (indAmbient X).Term} (p : (span n).History X x y) :
    ∃ (j : Y.I) (a b : (Y.F.obj j).State) (q : (span n).Local (Y.F.obj j) a b),
      point Y j a = (indCarry f).mapTerm x ∧ point Y j b = (indCarry f).mapTerm y ∧
      (q.sites _).map ((span n).atStage Y j) = (p.sites _).map ((span n).carry f) ∧
      ∃ bound, ∀ d : Movement (Y.F.obj j), d ∈ q.sites _ → ∃ k ≤ bound,
        d.firing.fields ∈ Firing.discover d.firing.source d.firing.target hint k := by
  obtain ⟨j,a,b,q,left,right,ordered⟩ :=
    (span n).localize Y ((span n).carryPath f p)
  exact ⟨j,a,b,q,left,right,ordered.trans ((span n).sites_carryPath f p),uniform hint _⟩

/-- Operation weights descend from the occasions on which they are
used. No commutativity, finiteness of branching or uniqueness of
derivations is required. -/
def labels {V : Type} (value : ∀ A : SharedStage n, A.program.Visit → V)
    (law : ∀ {A B : SharedStage n} (f : A ⟶ B) v, value B (f.select v) = value A v) :
    (span n).Observation (List V) where
  measure A d := d.firing.visits.map (value A)
  carries := by
    intro A B f d
    change (d.firing.visits.map f.select).map (value B) = d.firing.visits.map (value A)
    rw [List.map_map]
    exact List.map_congr_left (fun v _ => law f v)

def counts (n : Nat) : (span n).Observation (Nat × Nat) where
  measure _ d := (d.firing.visits.length,d.firing.support.length)
  carries := by
    intro A B f d
    exact Prod.ext (List.length_map ..) (List.length_map ..)

variable {V : Type} [Monoid V]

def total (v : (span n).Observation (List V)) {x y : (indAmbient X).Term}
    (p : (span n).History X x y) : V :=
  (v.sequence X p).flatten.prod

theorem total_map (v : (span n).Observation (List V)) (f : X.value ⟶ Y.value)
    {x y : (indAmbient X).Term} (p : (span n).History X x y) :
    total v ((span n).carryPath f p) = total v p := by
  exact congrArg (fun xs : List (List V) => xs.flatten.prod) (v.chronological f p)

#print axioms Firing.discover_iff
#print axioms Firing.determined
#print axioms replay
#print axioms labels
#print axioms counts
#print axioms total_map

end Movement

end

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage
