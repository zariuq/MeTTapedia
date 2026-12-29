module

public import Mettapedia.OSLF.Syntax.OccurrenceScheduleControls

/-!
# Which generated modality witnessed a labelled step?

The occurrence determines the rule instance and therefore the subject
at its selected position. Keeping only the rule label and the two
equation classes can lose that subject, even up to equations. The
example uses one rule of parallel composition in two different places.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding

namespace Presentation.LocatedStep

variable {S : Signature} {P : Presentation S} {a : S.Srt}
  {i : Fin P.rules.length} {x y : P.State a}

def assignment (e : P.LocatedStep i x y) : RuleInstance P.metas (P.rules.get i) :=
  ⟨e.root.toClosed.body, e.root.close⟩

def selected (e : P.LocatedStep i x y) : Term S [] (P.rules.get i).position.carrier :=
  bind e.assignment.close (instantiate e.assignment.body (P.rules.get i).position.redex)

/-- Use the very instance carried by the edge. The postcondition names
the exact whole residual after placing the local result in its frame. -/
theorem witnesses (e : P.LocatedStep i x y) :
    StepsFromPosition (P.rules.get i)
      (fun z => LinearClass.plug P.eqs e.location (P.state z) = y) e.selected := by
  refine ⟨e.assignment, rfl, ?_⟩
  have produced :
      bind e.assignment.close (instantiate e.assignment.body (P.rules.get i).rhs) = e.root.target :=
    e.root.toClosed.target_eq
  exact (congrArg (fun z => LinearClass.plug P.eqs e.location (P.state z)) produced).trans e.after

/-- An enclosing frame can change both endpoints while the selected
subject stays fixed. -/
theorem selected_place (e : P.LocatedStep i x y) {b : S.Srt}
    (K : LinearClass P.eqs [] a b) :
    (e.place K).selected = e.selected := rfl

/-- Exactly the information needed for a class of selected subjects to
be recoverable from the label and the two state classes. -/
theorem recoverable_iff (P : Presentation S) (a : S.Srt) (i : Fin P.rules.length) :
    (∃ read : P.State a → P.State a → Option (P.State (P.rules.get i).position.carrier),
      (∀ x y (e : P.LocatedStep i x y), read x y = some (P.state e.selected)) ∧
      ∀ x y, read x y = none ↔ ¬ StepQ P.eqs (P.rules.get i) x y) ↔
    ∀ x y : P.State a, ∀ e f : P.LocatedStep i x y, EqClosure P.eqs e.selected f.selected := by
  constructor
  · rintro ⟨_, read, _⟩ x y e f
    exact Quotient.exact (Option.some.inj ((read x y e).symm.trans (read x y f)))
  · intro coherent
    classical
    let read (x y : P.State a) :=
      if h : Nonempty (P.LocatedStep i x y)
      then some (P.state (Classical.choice h).selected) else none
    refine ⟨read, ?_, ?_⟩
    · intro x y e
      dsimp only [read]
      split
      · exact congrArg some (Quotient.sound (coherent _ _ _ e))
      · rename_i h
        exact False.elim (h ⟨e⟩)
    · intro x y
      rw [← locatedStep_iff]
      dsimp only [read]
      split <;> simp_all

end Presentation.LocatedStep

namespace IndependentOccurrences.Controls

open ParallelFragment

/-- The state is (a | b) | c. Drop b under the outer parallel operator. -/
def nested (a b c : Proc) :
    dropping.LocatedStep label (dropping.state (parT (parT a b) c)) (dropping.state (parT a c)) where
  root := (drop a b).root
  location := ⟨Quotient.mk _ (rightCtxt c), by
    obtain ⟨K, eq⟩ := LinCtx.exists_linCtx_of_holeCount (rightCtxt c) (holeCount_rightCtxt c)
    exact ⟨K, congrArg (Quotient.mk _) eq⟩⟩
  before := by
    apply congrArg (dropping.state (a := PSrt.proc))
    change parT (parT a b) (inst (weaken c) (parT a b)) = _
    rw [inst_weaken]
  after := by
    apply congrArg (dropping.state (a := PSrt.proc))
    change parT a (inst (weaken c) a) = _
    rw [inst_weaken]

/-- At the same source class we can instead start with (a | c) | b.
The root rule drops b and has exactly the same endpoint class. -/
def regrouped (a b c : Proc) :
    dropping.LocatedStep label (dropping.state (parT (parT a b) c)) (dropping.state (parT a c)) where
  root := (drop (parT a c) b).root
  location := LinearClass.ofContext ac1 .hole
  before := Quotient.sound ((parAssoc a c b).trans
    ((parCong (.refl a) (parComm c b)).trans (parAssoc a b c).symm))
  after := rfl

theorem selected_inequivalent :
    ¬ EqClosure ac1 (nested (u 0) (u 1) (u 2)).selected
      (regrouped (u 0) (u 1) (u 2)).selected := by
  intro eq
  have counts := countOut_invariant 2 eq
  change countOut 2 (u 0) = countOut 2 (parT (u 0) (u 2)) at counts
  exact (by decide +kernel : countOut 2 (u 0) ≠ countOut 2 (parT (u 0) (u 2))) counts

theorem endpoints_lose_position :
    ¬ ∃ read : dropping.State PSrt.proc → dropping.State PSrt.proc → dropping.State PSrt.proc,
      ∀ x y (e : dropping.LocatedStep label x y), read x y = dropping.state e.selected := by
  rintro ⟨_, read⟩
  have same := (read _ _ (nested (u 0) (u 1) (u 2))).symm.trans
    (read _ _ (regrouped (u 0) (u 1) (u 2)))
  exact selected_inequivalent (Quotient.exact same)

end IndependentOccurrences.Controls

end Mettapedia.OSLF.Binding
