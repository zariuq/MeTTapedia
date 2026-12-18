module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedMachine
public import Mettapedia.Machines.BranchLocalNeed.LocalStepFrontier
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Reading external dependencies of a bounded polarized computation

At each transition a machine either has no external request or a single
primitive call with its already substituted argument. Reads in each wave
are sequenced in occurrence order. The service may change between waves.
The resulting decision tree is a query against that timeline, not a
claim that an arbitrary stateful handler is referentially transparent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Queries

open Mettapedia.Machines Mettapedia.Machines.BranchLocalNeed

variable {H O E F R : Type} {m : ℕ}

abbrev Input (H O : Type) (m : ℕ) := O × Tm H m
abbrev Output (H F R : Type) (m : ℕ) := NeedReference.Produced (Tm H m) F R
abbrev Handler (H O F R : Type) (m : ℕ) := O → Tm H m → Output H F R m

def request (s : NeedMachine H O E F R m) : Option (Input H O m) :=
  match s.control with
  | .run (.evaluate ⟨_,_,_, .call op arg, sub, _, _⟩ _) _ => some (op, subst sub arg)
  | _ => none

theorem advance_congr (s : NeedMachine H O E F R m) (p q : Handler H O F R m)
    (same : ∀ key ∈ request s, p key.1 key.2 = q key.1 key.2) :
    NeedLocalSteps.advance (extension p) s = NeedLocalSteps.advance (extension q) s := by
  suffices eq : NeedLocalSteps.step (extension p) s = NeedLocalSteps.step (extension q) s by
    simp only [NeedLocalSteps.advance, eq]
  obtain ⟨world, control, work⟩ := s
  cases control with
  | run loc stack =>
    cases loc with
    | evaluate closure kont =>
      obtain ⟨n, v, k, code, sub, values, needs⟩ := closure
      cases code <;> try rfl
      rename_i op arg
      have h : p op (subst sub arg) = q op (subst sub arg) := same (op, subst sub arg) rfl
      simp only [NeedLocalSteps.step, extension, localStep, NeedReference.step,
        reference, action, h]
    | _ => rfl
  | _ => rfl

variable {K : Type*}

abbrev Scene (H O E F R : Type) (m : ℕ) := List (NeedMachine H O E F R m)

/-- Reuse the actual transition. On a silent step the supplied handler
is unreachable; on a call only the requested answer can be consulted. -/
def visit (key : Input H O m → K) (s : NeedMachine H O E F R m) :
    ReadOnlyQuery.Program K (Output H F R m) (Scene H O E F R m) :=
  match request s with
  | none => .pure (NeedLocalSteps.advance (extension (fun _ x => .value x)) s)
  | some q => .read (key q) fun reply =>
      .pure (NeedLocalSteps.advance (extension (fun _ _ => reply)) s)

def resolve (store : K → Output H F R m) (key : Input H O m → K) : Handler H O F R m :=
  fun op x => store (key (op,x))

theorem visit_answer (store : K → Output H F R m) (key : Input H O m → K)
    (s : NeedMachine H O E F R m) :
    (ReadOnlyQuery.run store (visit key s)).answer =
      NeedLocalSteps.advance (extension (resolve store key)) s := by
  cases h : request s with
  | none =>
    rw [visit, h]
    apply advance_congr
    simp [h]
  | some q =>
    rw [visit, h]
    apply advance_congr
    intro k hk
    have same : q = k := by simpa [h] using hk
    subst k
    rfl

theorem visit_reads (store : K → Output H F R m) (key : Input H O m → K)
    (s : NeedMachine H O E F R m) :
    (ReadOnlyQuery.run store (visit key s)).reads =
      (request s).toList.map fun q => (key q, store (key q)) := by
  cases h : request s <;> rw [visit, h] <;> rfl

/-- A wave at t can inspect the machine occurrences produced by all
earlier waves. A key can include t, an epoch, or a static/input tag. -/
def explore (key : ℕ → Input H O m → K) (states : Scene H O E F R m) :
    ℕ → ReadOnlyQuery.Program K (Output H F R m) (Scene H O E F R m)
  | 0 => .pure states
  | t + 1 => ReadOnlyQuery.bind (explore key states t) fun pending =>
      ReadOnlyQuery.flatTraverse pending (visit (key t))

def timeline (handler : ℕ → Handler H O F R m) (states : Scene H O E F R m) :
    ℕ → Scene H O E F R m
  | 0 => states
  | t + 1 => NeedLocalSteps.runFrontier (extension (handler t)) 1 (timeline handler states t)

variable (store : K → Output H F R m) (key : ℕ → Input H O m → K)
  (states : Scene H O E F R m)

theorem one_wave (p : Handler H O F R m) :
    NeedLocalSteps.runFrontier (extension p) 1 states =
      states.flatMap (NeedLocalSteps.advance (extension p)) := by
  rw [← NeedLocalSteps.ordered_run, Mettapedia.GSLT.Distinction.OrderedSystem.runFrontier_succ _
    (NeedLocalSteps.ordered_inert _), funext (NeedLocalSteps.ordered_advance _)]
  rfl

/-- Includes halted, unfinished, and failed occurrences in order. -/
theorem explore_answer (fuel : ℕ) :
    (ReadOnlyQuery.run store (explore key states fuel)).answer =
      timeline (fun i => resolve store (key i)) states fuel := by
  induction fuel with
  | zero => rfl
  | succ t ih =>
    simp only [explore, ReadOnlyQuery.run_bind, ReadOnlyQuery.run_flatTraverse, visit_answer,
      ih, timeline, one_wave]

/-- Independently inspect each wave of the original execution. -/
def visits (handler : ℕ → Handler H O F R m) (states : Scene H O E F R m)
    (fuel : ℕ) : List (ℕ × Input H O m) :=
  (List.range fuel).flatMap fun t =>
    ((timeline handler states t).filterMap request).map (fun q => (t,q))

theorem explore_reads (fuel : ℕ) :
    (ReadOnlyQuery.run store (explore key states fuel)).reads =
      (visits (fun t => resolve store (key t)) states fuel).map
        (fun p => (key p.1 p.2, store (key p.1 p.2))) := by
  induction fuel with
  | zero => rfl
  | succ t ih =>
    unfold visits at ih ⊢
    rw [explore, ReadOnlyQuery.run_bind]
    simp only [explore_answer, ReadOnlyQuery.run_flatTraverse_reads, visit_reads,
      List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, ih, List.map_map, Function.comp_def]
    congr 1
    generalize timeline _ states t = ms
    induction ms with
    | nil => rfl
    | cons hd tl tail =>
      cases h : request hd <;> simp [h, tail]

/-- No rescan of the new path is required. Necessity is for the
complete read certificate; observing only the final answer is weaker. -/
theorem replay_iff (other : K → Output H F R m) (fuel : ℕ) :
    ReadOnlyQuery.run other (explore key states fuel) =
      ReadOnlyQuery.run store (explore key states fuel) ↔
    ∀ q ∈ visits (fun t => resolve store (key t)) states fuel,
      other (key q.1 q.2) = store (key q.1 q.2) := by
  constructor
  · intro eq q mem
    have valid := ReadOnlyQuery.run_agrees other (explore key states fuel)
    rw [eq, explore_reads] at valid
    exact valid _ (List.mem_map.mpr ⟨q,mem,rfl⟩)
  · intro valid
    apply ReadOnlyQuery.run_eq_of_agrees
    rw [explore_reads]
    intro r mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    exact valid q hq

theorem frozen (p : Handler H O F R m) (fuel : ℕ) :
    timeline (fun _ => p) states fuel = NeedLocalSteps.runFrontier (extension p) fuel states := by
  induction fuel with
  | zero => rfl
  | succ t ih => rw [timeline, ih, ← NeedLocalSteps.runFrontier_add]

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Queries
