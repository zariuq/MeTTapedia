module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedQuotient

/-!
# Predecessors of an equation class

A backward question reverses the endpoints of the step. The equation
reading and all the premises justifying the forward firing stay fixed.
A partial list gives sound witnesses. For a negative answer it suffices
to cover the representatives that occur as contracta and the labelled
redexes at each, even if a rule has infinitely many proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified.Equations

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open ReferenceStep (Witness)

variable {env : RelationEnv} {L : LanguageDef.Source} {reading : LanguageReading}
    {s t : Class env L reading} {l : StepLabel}

def incoming (targets : List State) (find : State → List (State × Witness))
    (l : StepLabel) : List State :=
  targets.flatMap fun q =>
    ((find q).filter fun pair => l.base.admits pair.2).map Prod.fst

variable {targets : List State} {find : State → List (State × Witness)}

theorem incoming_sound (own : l.isContext = false)
    (sameTarget : ∀ q ∈ targets, project env L reading q = t)
    (fired : ∀ q ∈ targets, ∀ e ∈ find q, RuleValid env L reading.rules e.1.val e.2 q.val)
    {p : State} (listed : p ∈ incoming targets find l) :
    (quotient env L reading).step (project env L reading p) l t := by
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.mp listed
  obtain ⟨⟨r,w⟩, hw, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hit, allowed⟩ := List.mem_filter.mp hw
  exact (step_iff ..).mpr ⟨⟨r, q, w, (placed_iff own).mpr (.refl _),
    fired q hq (r,w) hit, sameTarget q hq, allowed⟩⟩

private theorem positioned_own {p : State} (own : l.isContext = false)
    (placed : positioned env L reading l s p) : project env L reading p = s := by
  induction s using Quotient.inductionOn with
  | _ x => exact (Quotient.sound ((placed_iff own).mp placed)).symm

/-- Only covered endpoints are needed, and the witness returned by
the search may differ from the one establishing the semantic step. -/
theorem incoming_complete (own : l.isContext = false)
    (covers : ∀ redex q : State, ∀ w : Witness,
      RuleValid env L reading.rules redex.val w q.val → l.base.admits w = true →
      project env L reading q = t →
      q ∈ targets ∧ ∃ w', (redex,w') ∈ find q ∧ l.base.admits w' = true)
    (step : (quotient env L reading).step s l t) :
    ∃ p ∈ incoming targets find l, project env L reading p = s := by
  obtain ⟨e⟩ := (step_iff ..).mp step
  obtain ⟨hq, w, mem, allowed⟩ := covers _ _ _ e.valid e.labelled e.after
  refine ⟨e.redex, List.mem_flatMap.mpr ⟨e.contractum, hq, List.mem_map.mpr
    ⟨(e.redex,w), List.mem_filter.mpr ⟨mem, allowed⟩, rfl⟩⟩, ?_⟩
  exact positioned_own own e.before

/-! An elementary guarded conversion. The guard is a directed step of
the payload. Closing the equation after transposing this step changes
the predecessor set. -/
namespace Direction

inductive Point where
  | start | left | right
  deriving DecidableEq

def forward (x y : Bool) : Prop := x = false ∧ y = true

def convert (step : Bool → Bool → Prop) (x y : Point) : Prop :=
  x = y ∨ step false true ∧ x ≠ .start ∧ y ≠ .start

theorem equivalence (step : Bool → Bool → Prop) : Equivalence (convert step) where
  refl x := .inl rfl
  symm := by
    rintro x y (rfl | ⟨g,a,b⟩)
    · exact .inl rfl
    · exact .inr ⟨g,b,a⟩
  trans := by
    rintro x y z (rfl | ⟨g,a,b⟩) yz
    · exact yz
    rcases yz with rfl | ⟨_,_,c⟩
    · exact .inr ⟨g,a,b⟩
    · exact .inr ⟨g,a,c⟩

def before (step : Bool → Bool → Prop) (y x : Point) : Prop :=
  ∃ q, (x = .start ∧ q = Point.right) ∧ convert step q y

theorem guard_direction :
    before forward .left .start ∧ ¬ before (flip forward) .left .start := by
  simp [before,convert,forward,flip]

end Direction

#print axioms incoming_sound
#print axioms incoming_complete
#print axioms Direction.guard_direction

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified.Equations
