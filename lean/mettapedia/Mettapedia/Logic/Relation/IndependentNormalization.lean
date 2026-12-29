module

public import Mettapedia.Logic.Relation.StrategyNeed

/-!
# Normalizing independent steps before exploring the remaining choices

A system has selected steps and labelled residual steps. At a peak, two
selected steps either have the same target or complete a one-step diamond.
A selected and a residual step commute, keeping the residual label. Residual
steps cannot wake the selected relation once it is normal.

One finite normalization of the selected steps suffices. Every interleaving
has a residual execution from that normal form with the same residual
labels. The number of selected steps already taken plus the number still
needed is constant. In particular terminal states, reachable cycles and
termination are preserved even when the residual system branches or loops.

A label is any observation that survives the mixed diamond. The result
does not identify intermediate states or the individual proofs of steps.
The state type can itself be a subtype closed by a store invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.IndependentNormalization

open _root_.Relation
open StrategyNeed (results Terminates)

universe u v
variable {X : Type u} {Event : Type v} (A : X → X → Prop) (B : X → Event → X → Prop)

/-- The selected portion of a run, ending in a state with no selected step. -/
inductive Normalizes : X → ℕ → X → Prop where
  | stop {x} (normal : IsNormal A x) : Normalizes x 0 x
  | move {x y z n} (edge : A x y) (rest : Normalizes y n z) : Normalizes x (n + 1) z

/-- An execution consisting only of residual steps. -/
inductive Path : X → List Event → X → Prop where
  | nil {x} : Path x [] x
  | cons {x y z e es} (edge : B x e y) (rest : Path y es z) : Path x (e :: es) z

/-- An interleaving, recording the number of selected steps and the
ordered residual events. -/
inductive Run : X → ℕ → List Event → X → Prop where
  | nil {x} : Run x 0 [] x
  | selected {x y z n es} (edge : A x y) (rest : Run y n es z) : Run x (n + 1) es z
  | residual {x y z n e es} (edge : B x e y) (rest : Run y n es z) : Run x n (e :: es) z

def residual (x y : X) : Prop := ∃ e, B x e y

def joint (x y : X) : Prop := A x y ∨ residual B x y

/-- Distinct successors always meet after one further step on each side. -/
def OneStepDiamond : Prop :=
  ∀ ⦃x y z⦄, A x y → A x z → y = z ∨ ∃ u, A y u ∧ A z u

structure Independent : Prop where
  diamond : OneStepDiamond A
  commute : ∀ {x y z e}, A x y → B x e z → ∃ u, B y e u ∧ A z u
  stable : ∀ {x y e}, IsNormal A x → B x e y → IsNormal A y

variable {A B} {x y z s t : X} {n m : ℕ} {es : List Event}

theorem Normalizes.irreducible (done : Normalizes A x n s) : IsNormal A s := by
  induction done with
  | stop normal => exact normal
  | move _ _ ih => exact ih

theorem Normalizes.reduces (done : Normalizes A x n s) : ReflTransGen A x s := by
  induction done with
  | stop => exact .refl
  | move edge _ ih => exact .head edge ih

theorem Normalizes.of_result (done : IsNormalFormOf A x s) : ∃ n, Normalizes A x n s := by
  obtain ⟨steps, normal⟩ := done
  induction steps using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .stop normal⟩
  | head edge _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .move edge rest⟩

namespace OneStepDiamond

variable (h : OneStepDiamond A)
include h

/-- Random descent for the selected relation. Every choice removes
exactly one step from a normalizing path with the same endpoint. -/
theorem descend (done : Normalizes A x n s) (edge : A x y) :
    ∃ k, n = k + 1 ∧ Normalizes A y k s := by
  induction done generalizing y with
  | stop normal => exact (normal _ edge).elim
  | @move x u s k first rest ih =>
    rcases h first edge with rfl | ⟨v, fromU, fromY⟩
    · exact ⟨k, rfl, rest⟩
    · obtain ⟨j, rfl, tail⟩ := ih fromU
      exact ⟨j+1, rfl, .move fromY tail⟩

theorem unique (p : Normalizes A x n s) (q : Normalizes A x m t) : n = m ∧ s = t := by
  induction p generalizing m with
  | stop normal =>
    cases q with
    | stop => exact ⟨rfl, rfl⟩
    | move edge => exact (normal _ edge).elim
  | move edge _ ih =>
    obtain ⟨j, rfl, rest⟩ := h.descend q edge
    obtain ⟨rfl, rfl⟩ := ih rest
    exact ⟨rfl, rfl⟩

/-- Termination of the entire reduction tree follows from the length
of any one normalizing path. No branching bound is needed. -/
theorem terminates (done : Normalizes A x n s) : Terminates A x := by
  induction n generalizing x with
  | zero =>
    cases done with
    | stop normal => exact Acc.intro _ fun _ step => (normal _ step).elim
  | succ n ih =>
    refine Acc.intro _ fun _ edge => ?_
    obtain ⟨k, eq, tail⟩ := h.descend done edge
    cases Nat.succ.inj eq
    exact ih tail

theorem results_of_path (found : s ∈ results A x) :
    results A x = {s} ∧ Terminates A x := by
  obtain ⟨_, done⟩ := Normalizes.of_result found
  refine ⟨?_, h.terminates done⟩
  ext t
  constructor
  · intro terminal
    obtain ⟨_, path⟩ := Normalizes.of_result terminal
    exact (h.unique path done).2
  · rintro (rfl : t = s)
    exact found

end OneStepDiamond

namespace Independent

variable (h : Independent A B)
include h

/-- A residual step can cross the entire normalization. Its label and
the number of selected steps are both preserved. -/
theorem across {e : Event} (done : Normalizes A x n s) (edge : B x e y) :
    ∃ t, B s e t ∧ Normalizes A y n t := by
  induction done generalizing y with
  | stop normal => exact ⟨_, edge, .stop (h.stable normal edge)⟩
  | move first _ ih =>
    obtain ⟨v, next, after⟩ := h.commute first edge
    obtain ⟨t, last, rest⟩ := ih next
    exact ⟨t, last, .move after rest⟩

/-- The factorization keeps the whole visible word, even if the run
stops early and some selected steps are still pending. -/
theorem factor (done : Normalizes A x n s) (run : Run A B x m es y) :
    ∃ t k, Path B s es t ∧ Normalizes A y k t ∧ n = m + k := by
  induction run generalizing n s with
  | nil => exact ⟨s, n, .nil, done, (Nat.zero_add _).symm⟩
  | selected first _ ih =>
    obtain ⟨j, rfl, shorter⟩ := h.diamond.descend done first
    obtain ⟨t, k, path, tail, eq⟩ := ih shorter
    exact ⟨t, k, path, tail, by omega⟩
  | residual first _ ih =>
    obtain ⟨u, edge, after⟩ := h.across done first
    obtain ⟨t, k, path, tail, eq⟩ := ih after
    exact ⟨t, k, .cons edge path, tail, eq⟩

end Independent

theorem Path.steps (path : Path B s es t) : ReflTransGen (residual B) s t := by
  induction path with
  | nil => exact .refl
  | cons edge _ ih => exact .head ⟨_, edge⟩ ih

theorem Path.nonempty (path : Path B s es t) (event : es ≠ []) : TransGen (residual B) s t := by
  cases path with
  | nil => exact (event rfl).elim
  | cons edge rest => exact .head' ⟨_, edge⟩ rest.steps

theorem Path.of_steps (steps : ReflTransGen (residual B) s t) : ∃ es, Path B s es t := by
  induction steps using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil⟩
  | head first _ ih =>
    obtain ⟨_, rest⟩ := ih
    obtain ⟨_, edge⟩ := first
    exact ⟨_, .cons edge rest⟩

theorem Path.after (path : Path B s es t) (done : Normalizes A x n s) : Run A B x n es t := by
  induction done with
  | stop normal =>
    clear normal
    induction path with
    | nil => exact .nil
    | cons edge _ ih => exact .residual edge ih
  | move edge _ ih => exact .selected edge (ih path)

theorem Run.steps (run : Run A B x n es y) : ReflTransGen (joint A B) x y := by
  induction run with
  | nil => exact .refl
  | selected edge _ ih => exact .head (.inl edge) ih
  | residual edge _ ih => exact .head (.inr ⟨_, edge⟩) ih

theorem Run.of_steps (steps : ReflTransGen (joint A B) x y) : ∃ n es, Run A B x n es y := by
  induction steps using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, [], .nil⟩
  | head edge _ ih =>
    obtain ⟨_, _, tail⟩ := ih
    rcases edge with edge | ⟨_, edge⟩
    · exact ⟨_, _, .selected edge tail⟩
    · exact ⟨_, _, .residual edge tail⟩

theorem Run.of_nonempty (steps : TransGen (joint A B) x y) :
    ∃ n es, Run A B x n es y ∧ (n ≠ 0 ∨ es ≠ []) := by
  obtain ⟨_, first, rest⟩ := TransGen.head'_iff.mp steps
  obtain ⟨_, _, tail⟩ := Run.of_steps rest
  rcases first with first | ⟨_, first⟩
  · exact ⟨_, _, .selected first tail, .inl (Nat.succ_ne_zero _)⟩
  · exact ⟨_, _, .residual first tail, .inr (List.cons_ne_nil _ _)⟩

/-- Some state reached from the start lies on a cycle of positive length. -/
def Cyclic (R : X → X → Prop) (start : X) : Prop :=
  ∃ q, ReflTransGen R start q ∧ TransGen R q q

namespace Independent

variable (h : Independent A B)
include h

theorem stable_path (normal : IsNormal A s) (path : Path B s es t) : IsNormal A t := by
  induction path with
  | nil => exact normal
  | cons edge _ ih => exact ih (h.stable normal edge)

/-- Exactly the residual words leading to each terminal state survive,
and the invisible prefix always has its prescribed length. -/
theorem terminal_iff (done : Normalizes A x n s) :
    Run A B x m es y ∧ IsNormal (joint A B) y ↔
      m = n ∧ Path B s es y ∧ IsNormal (residual B) y := by
  constructor
  · rintro ⟨run, terminal⟩
    obtain ⟨t, k, path, tail, eq⟩ := h.factor done run
    have hard : IsNormal A y := fun z step => terminal z (.inl step)
    obtain ⟨rfl, rfl⟩ := h.diamond.unique (.stop hard) tail
    exact ⟨eq.symm, path, fun z edge => terminal z (.inr edge)⟩
  · rintro ⟨rfl, path, terminal⟩
    exact ⟨path.after done, fun z edge => edge.elim (h.stable_path done.irreducible path z) (terminal z)⟩

/-- Branching of the residual system is unrestricted. -/
theorem results_eq (done : Normalizes A x n s) :
    results (joint A B) x = results (residual B) s := by
  ext y
  change IsNormalFormOf _ _ _ ↔ IsNormalFormOf _ _ _
  constructor
  · rintro ⟨steps, terminal⟩
    obtain ⟨_, _, run⟩ := Run.of_steps steps
    obtain ⟨_, path, residualTerminal⟩ := (h.terminal_iff done).mp ⟨run, terminal⟩
    exact ⟨path.steps, residualTerminal⟩
  · rintro ⟨steps, terminal⟩
    obtain ⟨_, path⟩ := Path.of_steps steps
    obtain ⟨run, allTerminal⟩ := (h.terminal_iff done).mpr ⟨rfl, path, terminal⟩
    exact ⟨run.steps, allTerminal⟩

theorem cycle_iff (done : Normalizes A x n s) :
    Cyclic (joint A B) x ↔ Cyclic (residual B) s := by
  constructor
  · rintro ⟨y, steps, loop⟩
    obtain ⟨_, _, run⟩ := Run.of_steps steps
    obtain ⟨t, k, path, tail, _⟩ := h.factor done run
    obtain ⟨l, word, lap, someStep⟩ := Run.of_nonempty loop
    obtain ⟨u, d, residualLoop, again, eq⟩ := h.factor tail lap
    obtain ⟨rfl, rfl⟩ := h.diamond.unique tail again
    exact ⟨t, path.steps, residualLoop.nonempty (someStep.resolve_left (by omega))⟩
  · rintro ⟨t, steps, loop⟩
    obtain ⟨_, path⟩ := Path.of_steps steps
    exact ⟨t, (path.after done).steps, TransGen.mono (fun _ _ step => .inr step) _ _ loop⟩

end Independent

namespace Independent

variable (h : Independent A B)
include h

/-- Termination is also preserved on infinitely branching systems. For
the reverse direction use first the residual accessibility tree and
then the finite remaining selected length as decreasing measures. -/
theorem terminates_iff (done : Normalizes A x n s) :
    Terminates (joint A B) x ↔ Terminates (residual B) s := by
  constructor
  · intro finite
    have atEnd : Terminates (joint A B) s := by
      clear h
      induction done with
      | stop => exact finite
      | move edge _ ih => exact ih (finite.inv (.inl edge))
    exact StrategyNeed.IsStrategy.terminates
      (strategy := residual B) (step := joint A B) (fun edge => .inr edge) atEnd
  · intro finite
    unfold Terminates at *
    induction finite generalizing x n with
    | intro s _ outer =>
      induction n generalizing x with
      | zero =>
        cases done with
        | stop normal =>
          refine Acc.intro s ?_
          rintro t (selected | ⟨e, event⟩)
          · exact (normal _ selected).elim
          · exact outer t ⟨e, event⟩ (.stop (h.stable normal event))
      | succ n inner =>
        refine Acc.intro x ?_
        rintro y (selected | ⟨e, event⟩)
        · obtain ⟨k, eq, tail⟩ := h.diamond.descend done selected
          cases Nat.succ.inj eq
          exact inner tail
        · obtain ⟨t, across, rest⟩ := h.across done event
          exact outer t ⟨e, across⟩ rest

/-- Given any normalizing prefix, the two questions an outcome
explorer needs and the separate termination property agree. -/
theorem observations (done : IsNormalFormOf A x s) :
    results (joint A B) x = results (residual B) s ∧
      (Cyclic (joint A B) x ↔ Cyclic (residual B) s) ∧
      (Terminates (joint A B) x ↔ Terminates (residual B) s) := by
  obtain ⟨n, schedule⟩ := Normalizes.of_result done
  exact ⟨h.results_eq schedule, h.cycle_iff schedule, h.terminates_iff schedule⟩

end Independent

end Mettapedia.Logic.Relation.IndependentNormalization
