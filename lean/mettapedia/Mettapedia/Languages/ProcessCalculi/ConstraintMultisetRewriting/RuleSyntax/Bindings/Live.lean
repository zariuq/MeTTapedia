module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.WorldStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Composition
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRunControls

/-!
# Comparing received worlds through the visible part of their stores

An address is visible when it is present. The matching test uses this
observation, while the actual path and its input stay in the receipt.
Consequently a world is never replaced by another representative when
its private operations could inspect representation details.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Live

open Interface (Frames Execution)
open Worlds.Packages RuleOccurrences
section View
variable {Obj O R C Z W I : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} {F : W → Type} [DecidableEq I]

def rows (x : State Tm O) :=
  x.present.val.map fun i => (i,x.label i)

def view (x : State Tm O) : (a : Obj) × EquationStore (Tm a) × Multiset (O × Tm a) :=
  ⟨x.frame,x.knowledge,rows x⟩

theorem member (x : State Tm O) (i : O) (v : Tm x.frame) :
    (i,v) ∈ rows x ↔ i ∈ x.present ∧ v = x.label i := by
  simp [rows,eq_comm]

theorem rows_equal {a : Obj} (K : EquationStore (Tm a)) (s t : Finset O) (l r : O → Tm a) :
    rows (State.mk a K s l) = rows (State.mk a K t r) ↔
      s = t ∧ ∀ i ∈ s, l i = r i := by
  constructor
  · intro h
    have same := congrArg (Multiset.map Prod.fst) h
    have eq : s = t := by
      apply Finset.val_injective
      simpa [rows,Multiset.map_map,Function.comp_def] using same
    refine ⟨eq,fun i hi => ?_⟩
    have yes := (member (State.mk a K s l) i (l i)).mpr ⟨hi,rfl⟩
    rw [h] at yes
    exact ((member (State.mk a K t r) i _).mp yes).2
  · rintro ⟨rfl,same⟩
    exact Multiset.map_congr rfl fun i hi => congrArg (Prod.mk i) (same i hi)

/-- Live rules and live data are both part of the view. -/
theorem hidden {x : RState Tm O R C Z} (lab : O → Tm x.frame) (held : R → Held Tm C Z x.frame)
    (data : ∀ i ∈ x.present, lab i = x.label i) (rules : ∀ i ∈ x.rules, held i = x.held i) :
    ({x with label := lab, held := held} : RState Tm O R C Z).shown = x.shown := by
  have a : (x.present.val.map fun i => (i,lab i)) = (x.present.val.map fun i => (i,x.label i)) :=
    Multiset.map_congr rfl fun i hi => congrArg (Prod.mk i) (data i hi)
  have b : (x.rules.val.map fun i => (i,held i)) = (x.rules.val.map fun i => (i,x.held i)) :=
    Multiset.map_congr rfl fun i hi => congrArg (Prod.mk i) (rules i hi)
  simp only [RState.shown,a,b]
  rfl

/-- Supply a reading of the received value. No congruence assumption
is needed for testing. Replacement inside a computation is separate. -/
def observes {D : Type} (A : Execution X I W F) (read : W → D) (target : D) : Policy X A :=
  fun _ x _ _ => PLift (read x = target)

theorem inspect_iff {D : Type} (A : Execution X I W F) (read : W → D) (target : D)
    [DecidableEq O] (s : Receive.Outer Tm W O) (i j : O) (x : W)
    (ok : (extend X W).Solvable s.knowledge) (here : i ∈ s.present) (label : s.label i = .inr x) :
    (∃ h : PLift (read x = target), Receive.Ready s .inspect i j
      (⟨.inspect,x,x,.nil _,h⟩ : Trial A (observes A read target)) x) ↔ read x = target := by
  constructor
  · rintro ⟨h,_⟩
    exact h.down
  · intro yes
    refine ⟨⟨yes⟩,ok,(Receive.binds ..).mpr ⟨here,label,rfl,rfl⟩,?_⟩
    intro h; contradiction

end View

namespace Example

open Examples (X Tm demo consumeFiring tokenState)

abbrev ran : State Tm ℕ := consumeFiring.result X tokenState
def written : State Tm ℕ := ⟨PUnit.unit, ran.knowledge, {1}, fun _ => Examples.c 2⟩
def inbox : Receive.Outer Tm (State Tm ℕ) ℕ :=
  ⟨PUnit.unit, [], {7}, fun _ => .inr ran⟩
abbrev inner := (step X ℕ Examples.E demo).toStep.execution

theorem erased_label :
    ran ≠ written ∧
    ∃ h : PLift (view ran = view written), Receive.Ready inbox .inspect 7 8
      (⟨.inspect,ran,ran,.nil _,h⟩ : Trial inner (observes inner view (view written))) ran := by
  constructor
  · intro eq
    have diff : Examples.c 1 = Examples.c 2 := congrArg (fun w : State Tm ℕ => w.label 0) eq
    exact absurd (Mettapedia.Logic.LP.Term.const.inj diff) (by decide)
  · apply (inspect_iff inner view _ inbox 7 8 ran
      ⟨PUnit.unit,X.id PUnit.unit,fun _ h => nomatch h⟩ (by decide) rfl).mpr
    have h : rows ran = rows written := by
      apply (rows_equal ran.knowledge ran.present written.present ran.label written.label).mpr
      refine ⟨Examples.consume_result_present,fun i hi => ?_⟩
      rw [Examples.consume_result_present] at hi
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    exact congrArg (fun r => (⟨ran.frame,ran.knowledge,r⟩ :
      (a : PUnit) × EquationStore (Tm a) × Multiset (ℕ × Tm a))) h

end Example
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Live
