module

public import Mettapedia.GSLT.Core.StoppingMonitorCategory
public import Mettapedia.GSLT.Core.InevitableObservation
public import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Distinguishing stopping observations

A nonmonotone store can exhibit two facts in sequence without ever holding
them together. A prefix with no failure yet need not settle an unbounded
safety question. The available completions determine which claim is justified.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingMonitor.Controls

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

inductive Store where
  | a | b | both
  deriving DecidableEq

def update : Store → Store
  | .a => .b
  | .b => .a
  | .both => .both

def system : GSLT where
  Term := Store
  equations := ⟨Eq, ⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  rewrites x y := update x = y
  rewrites_resp_left := fun h step => h ▸ ⟨_,step,rfl⟩
  rewrites_resp_right := fun step h => step.trans h

def read : Reading system Store := ⟨id,fun h => h⟩

def seen : DFA Store (Bool × Bool) where
  start := (false,false)
  step flags store := (flags.1 || store != .b, flags.2 || store != .a)
  accept := {(true,true)}

def together : EquationPredicate system :=
  ⟨fun x => x = Store.both, fun {x y} h => by change x = y at h; subst y; rfl⟩

private theorem stays_separate {x y : Store} (step : system.Step x y) (separate : x ≠ .both) : y ≠ .both := by
  change update x = y at step
  subst y
  cases x <;> simp_all [update]

theorem seen_both_without_simultaneity :
    (∃ last, (StopAtObservation.stopped (goal read seen)).MultiStep
      (Store.a, seen.step seen.start .a) last ∧ last.2 ∈ seen.accept) ∧
      ¬semanticReach system together Store.a := by
  constructor
  · apply (stopped_iff read seen _).mpr
    exact ⟨Store.b, .cons ⟨rfl⟩ (.refl _), rfl⟩
  · rintro ⟨last,path,success⟩
    have invariant : ∀ {x y : Store}, system.MultiStep x y → x ≠ .both → y ≠ .both := by
      intro x y run
      exact @GSLT.MultiStep.rec system (fun first last _ => first ≠ Store.both → last ≠ Store.both)
        (fun _ => id) (fun {_ _ _} edge _ ih h => ih (stays_separate edge h)) x y run
    exact invariant path (by decide) success

/-- Finite observations match their entries at every sampled position. -/
def agrees (word : List Bool) (stream : Nat → Bool) := ∀ i (h : i < word.length), stream i = word[i]

def alwaysClear (stream : Nat → Bool) := ∀ n, stream n = false

theorem clear_prefix_pending (n : Nat) :
    PrefixVerdicts.verdict agrees alwaysClear (List.replicate n false) = some .pending := by
  apply (PrefixVerdicts.verdict_pending_iff _ _ _).mpr
  refine ⟨⟨fun _ => false, ?_, fun _ => rfl⟩, ⟨fun i => decide (i = n), ?_, ?_⟩⟩
  · intro i h
    simp
  · intro i hi
    have h : i < n := by simpa using hi
    simp [Nat.ne_of_lt h]
  · intro clear
    simpa using clear n

/-- An invariant restricting the same observed prefix to one legal stream
can settle the query immediately. -/
theorem known_clear_system :
    PrefixVerdicts.verdict (fun (w : List Bool) s => agrees w s ∧ s = fun _ => false)
      alwaysClear [] = some .yes := by
  apply (PrefixVerdicts.verdict_yes_iff ?_).mpr
  · rintro s ⟨_,rfl⟩ n; rfl
  · exact ⟨fun _ => false, by simp [agrees], rfl⟩

end Mettapedia.GSLT.StoppingMonitor.Controls
