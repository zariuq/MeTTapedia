module

public import Mettapedia.GSLT.Core.ObservationFibers

/-!
# An equation supported by one occurrence

A pass lets Cold act as Ready. Finishing leaves Done. A second rule
can take the pass, leaving the original state without that equation.
An additional observer may instead inspect the written state directly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.LiveEquations

open Mettapedia.GSLT
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

inductive Phase where
  | cold | ready | done | caught
  deriving DecidableEq

open Phase

abbrev State := Phase × Bool

inductive Law where
  | stable | remove | literal
  deriving DecidableEq

def name (s : State) : State :=
  if s.2 && s.1 == cold then (ready,true) else s

def moves (law : Law) (s t : State) : Bool :=
  ((s.1 == ready || (s.2 && s.1 == cold)) && t == (done,s.2)) ||
  (law == .remove && s.2 && t == (s.1,false)) ||
  (law == .literal && s.1 == ready && t == (caught,s.2))

abbrev system (law : Law) := equalityGSLT State (fun s t => moves law s t)

inductive Signal where
  | enabled | delivered | stop
  deriving DecidableEq

def test (stop : Bool) (a : Signal) (s : State) : Bool :=
  match a with
  | .enabled => s.2
  | .delivered => s.1 == done
  | .stop => stop && s.1 == ready

def observe (law : Law) (stop : Bool) : ObservedGSLT (system law) where
  Atom := Signal
  observes a s := test stop a s

def states := [cold,ready,done,caught].flatMap fun p => [(p,false),(p,true)]
def signals : List Signal := [.enabled,.delivered,.stop]

local instance (law : Law) : DecidableRel (system law).Step :=
  fun s t => inferInstanceAs (Decidable (moves law s t = true))

local instance (law : Law) (stop : Bool) (a : (observe law stop).Atom) :
    DecidablePred ((observe law stop).observes a) :=
  fun s => inferInstanceAs (Decidable (test stop a s = true))

def check (law : Law) (stop : Bool) := (observe law stop).check name states signals

theorem correct (law : Law) (stop : Bool) :
    check law stop ↔ (observe law stop).Exact name := by
  apply ObservedGSLT.check_iff
  · rintro ⟨p,b⟩
    change (p,b) ∈ (states : List State)
    cases p <;> cases b <;> simp [states]
  · intro a
    change Signal at a
    change a ∈ signals
    cases a <;> simp [signals]

theorem classification (law : Law) (stop : Bool) :
    (observe law stop).Exact name ↔ law = .stable ∧ stop = false := by
  rw [← correct]
  cases law <;> cases stop <;> decide +kernel

/-- Two states start in the same class. One can lose the pass and
remain cold. No step from the other has that destination class. -/
theorem separates :
    name (cold,true) = name (ready,true) ∧
    (system .remove).Step (cold,true) (cold,false) ∧
    ¬ ∃ y, (system .remove).Step (ready,true) y ∧ name y = name (cold,false) := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨⟨p,b⟩,h,k⟩
  change moves .remove (ready,true) (p,b) = true at h
  cases p <;> cases b <;> contradiction

#print axioms classification
#print axioms separates

end Mettapedia.Validation.GSLT.LiveEquations
