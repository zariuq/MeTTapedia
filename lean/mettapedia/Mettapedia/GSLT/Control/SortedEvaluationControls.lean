module

public import Mettapedia.GSLT.Control.SortedEvaluation
public import Mettapedia.GSLT.Control.EvaluationDeclarationsControls

/-!
# Controls for sorted evaluation

Booleans `True`, `False`, `And`, `Loop` and numerals `Zero`, `Succ`, under the short-circuit declaration.

* The short-circuit rules preserve sorts, so `False ∧ Loop` and everything it steps to conform at the Boolean sort.
* A rule `True ∧ y ~> Zero` does not preserve sorts: `True ∧ True` conforms at the Boolean sort and steps to `Zero`,
  which does not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.SortedControls

open Mettapedia.GSLT.Control.Controls

/-- The sorts. -/
inductive Sorts where
  | bool | nat
  deriving DecidableEq

/-- The sorted signature. -/
abbrev signature : SortedSignature tree where
  Sorts := Sorts
  constructors
    | .bool => [.True, .False, .And, .Loop]
    | .nat => [.Zero, .Succ]
  arguments
    | .And => [.bool, .bool]
    | .Succ => [.nat]
    | _ => []
  nodup s := by cases s <;> decide

theorem conforms_constant {c : Op} {s : Sorts} (member : c ∈ signature.constructors s)
    (nullary : signature.arguments c = []) : Conforms signature s (con c) :=
  .mk rfl member (nullary ▸ .nil)

theorem false_and_loop : Conforms signature .bool falseAndLoop :=
  .mk (c := .And) rfl (by decide)
    (.cons (conforms_constant (by decide) rfl) (.cons (conforms_constant (by decide) rfl) .nil))

/-- The arguments of a conforming constructor term conform at its argument sorts. -/
theorem node_arguments {s : signature.Sorts} {c : Op} {args : List Tree} :
    Conforms signature s (.node c args) →
      c ∈ signature.constructors s ∧ ConformsArgs signature (signature.arguments c) args
  | .unshaped _ leaf => nomatch leaf
  | .mk viewed member arguments => by
      cases viewed
      exact ⟨member, arguments⟩

/-- The Boolean arguments of a conforming conjunction. -/
theorem and_arguments {x y : Tree} (conforms : Conforms signature .bool (.node .And [x, y])) :
    Conforms signature .bool x ∧ Conforms signature .bool y := by
  obtain ⟨_, arguments⟩ := node_arguments conforms
  match arguments with
  | .cons first (.cons second _) => exact ⟨first, second⟩

theorem conforms_sort {t : Tree} {s : signature.Sorts} (conforms : Conforms signature s t) {c : Op}
    {args : List Tree} (shape : t = .node c args) : c ∈ signature.constructors s := by
  subst shape
  exact (node_arguments conforms).1

/-- **The short-circuit rules preserve sorts.** -/
theorem short_preserves : Preserves signature fun r r' => r' ∈ shortRules r := by
  intro s r r' conforms member
  unfold shortRules at member
  split at member
  · rename_i y
    obtain rfl := List.mem_singleton.mp member
    have := conforms_sort conforms rfl
    cases s
    · exact (and_arguments conforms).2
    · simp at this
  · obtain rfl := List.mem_singleton.mp member
    have := conforms_sort conforms rfl
    cases s
    · exact conforms_constant (by decide) rfl
    · simp at this
  · obtain rfl := List.mem_singleton.mp member
    exact conforms
  · cases member

/-- Everything `False ∧ Loop` steps to under short circuit conforms at the Boolean sort. -/
theorem short_subject_reduction {t' : Tree}
    (member : t' ∈ ((shortCircuit.strategy shortCircuit_wf one (rules shortRules)).source
      (shortCircuit.decompose here)).step falseAndLoop) : Conforms signature .bool t' :=
  source_preserves shortCircuit_wf (contracta_preserves fun _ => short_preserves) here member false_and_loop

/-- A rule from the Boolean sort to the numeral sort. -/
def badRules : Tree → List Tree
  | .node .And [.node .True [], _] => [con .Zero]
  | _ => []

def trueAndTrue : Tree := .node .And [con .True, con .True]

/-- **A rule that does not preserve sorts breaks subject reduction**: `True ∧ True` conforms and steps to `Zero`,
which does not conform at the Boolean sort. -/
theorem bad_rule_breaks :
    Conforms signature .bool trueAndTrue ∧
    ((shortCircuit.strategy shortCircuit_wf one (rules badRules)).source (shortCircuit.decompose here)).step
      trueAndTrue = [con .Zero] ∧
    ¬ Conforms signature .bool (con .Zero) ∧
    ¬ Preserves signature fun r r' => r' ∈ badRules r := by
  have conforms : Conforms signature .bool trueAndTrue :=
    .mk (c := .And) rfl (by decide)
      (.cons (conforms_constant (by decide) rfl) (.cons (conforms_constant (by decide) rfl) .nil))
  have zero : ¬ Conforms signature .bool (con .Zero) := fun conforms' => by
    have := conforms_sort conforms' rfl
    simp at this
  refine ⟨conforms, ?_, zero, fun preserves => zero (preserves _ _ _ conforms (by simp [badRules, trueAndTrue]))⟩
  let r : (shortCircuit.signature).Redex here := ⟨trueAndTrue, by decide, rfl⟩
  have law : shortCircuit.decompose here trueAndTrue = .redex .nil r := (shortCircuit.unique shortCircuit_wf here).redex .nil r
  simp only [Mettapedia.Machines.Refocusing.BranchingStrategy.source, law]
  rfl

end Mettapedia.GSLT.Control.SortedControls
