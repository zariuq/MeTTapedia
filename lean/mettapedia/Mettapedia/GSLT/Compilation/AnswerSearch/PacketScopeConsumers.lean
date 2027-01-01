module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PacketScopeMovement

/-!
# Consumers of independent answer occurrences

The folds and tests here act on a completed, ordered list and have no
effects. The logical binder of a map invokes a relation separately on each
operand, always with the same incoming substitution. These theorems do
not impose one order on a bag or assume that a side effect can be replayed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.ScopedString (Before)
open EagerDFS OpenAnswers
open Unifying (Answer Idempotent copies Supported SupportedBindings BindingRefines)

variable {a x y : Atom} {b : Subst} {n : Nat} {ps : List Answer} {xs : List Atom}

/-- Fold the producer occurrences in the supplied order. An empty
step leaves the accumulator unchanged. The first step result is committed.
The operand is passed before the accumulator. -/
def foldAnswers (step : Atom → Atom → List Atom) (initial : Atom) (xs : List Atom) : Atom :=
  xs.foldl (fun acc item => (step item acc).head?.getD acc) initial

theorem foldall_iff (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (valid : ∀ p ∈ ps, Idempotent p.bindings)
    (step : Atom → Atom → List Atom) :
    (∃ σ, Satisfies σ b ∧ foldAnswers step (Destination.read σ a)
      ((copies n ps).map (Destination.read σ)) = y) ↔
    ∃ init values, Reads ⟨a, b⟩ init ∧ List.Forall₂ Reads ps values ∧
      foldAnswers step init values = y := by
  constructor
  · rintro ⟨σ, solved, rfl⟩
    exact ⟨_, _, ⟨σ, solved, rfl⟩, reads_copies _ _ valid rfl, rfl⟩
  · rintro ⟨init, values, start, list, eq⟩
    obtain ⟨σ, sat, rfl, rfl⟩ := (collected_product scope known valid).mpr ⟨start, list⟩
    exact ⟨σ, sat, eq⟩

private theorem all_have_readings (ps : List Answer) (valid : ∀ p ∈ ps, Idempotent p.bindings) :
    ∃ values, List.Forall₂ Reads ps values := by
  exact ⟨_, reads_copies 0 (assign "member") valid rfl⟩

private theorem reading_at {p : Answer}
    (valid : ∀ p ∈ ps, Idempotent p.bindings) (member : p ∈ ps) (read : Reads p y) :
    ∃ values, List.Forall₂ Reads ps values ∧ y ∈ values := by
  induction ps with
  | nil => cases member
  | cons h t ih =>
    have tail : ∀ q ∈ t, Idempotent q.bindings := fun q hq => valid q (List.mem_cons_of_mem _ hq)
    rcases List.mem_cons.mp member with rfl | inside
    · obtain ⟨_, rest⟩ := all_have_readings _ tail
      exact ⟨_, .cons read rest, List.mem_cons_self⟩
    · obtain ⟨_, rest, found⟩ := ih tail inside
      have model := UnifyingConstraintPresentation.environment_models_presentation h.bindings
        (valid h List.mem_cons_self)
      exact ⟨_, .cons ⟨_, model, rfl⟩ rest, List.mem_cons_of_mem _ found⟩

private theorem packet_at (list : List.Forall₂ Reads ps xs) (member : y ∈ xs) :
    ∃ p ∈ ps, Reads p y := by
  induction list with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨p, inTail, value⟩ := ih rest
      exact ⟨p, List.mem_cons_of_mem _ inTail, value⟩

/-- A pure test holds throughout every independent reading of a
collection iff it holds on each packet in isolation. -/
theorem forall_iff (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (valid : ∀ p ∈ ps, Idempotent p.bindings)
    (test : Atom → Atom → Prop) :
    (∀ x values, Collected n b a ps x values → ∀ y ∈ values, test x y) ↔
    (∀ x, Reads ⟨a, b⟩ x → ∀ p ∈ ps, ∀ y, Reads p y → test x y) := by
  constructor
  · intro all x left p inside y right
    obtain ⟨values, list, hit⟩ := reading_at valid inside right
    exact all x values ((collected_product scope known valid).mpr ⟨left, list⟩) y hit
  · intro each x values observed y hit
    obtain ⟨left, list⟩ := (collected_product scope known valid).mp observed
    obtain ⟨p, inside, right⟩ := packet_at list hit
    exact each x left p inside y right

/-- The body relation of a binder-form map is applied independently per
member. Each branch inherits the incoming caller. No resulting
substitution is threaded into the next call. -/
theorem map_binder_iff (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a)
    (call : Subst → Atom → Answer → Prop)
    (refines : ∀ arg p, call b arg p → BindingRefines b p.bindings)
    (args : List Atom) :
    (∃ packets, List.Forall₂ (call b) args packets ∧ Collected n b a packets x xs) ↔
    Reads ⟨a, b⟩ x ∧ List.Forall₂ (fun arg y => ∃ p, call b arg p ∧ Reads p y) args xs := by
  have good (packets) (runs : List.Forall₂ (call b) args packets) :
      ∀ p ∈ packets, Idempotent p.bindings := by
    induction runs with
    | nil => simp
    | cons first _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | rest
      · exact (refines _ p first).1
      · exact ih p rest
  constructor
  · rintro ⟨packets, runs, observed⟩
    obtain ⟨left, list⟩ := (collected_product scope known (good _ runs)).mp observed
    refine ⟨left, ?_⟩
    clear good observed
    induction runs generalizing xs with
    | nil => cases list; exact .nil
    | cons head _ ih =>
      cases list with
      | cons value more => exact .cons ⟨_, head, value⟩ (ih more)
  · rintro ⟨left, calls⟩
    suffices ∃ packets, List.Forall₂ (call b) args packets ∧ List.Forall₂ Reads packets xs by
      obtain ⟨packets, runs, list⟩ := this
      exact ⟨packets, runs, (collected_product scope known (good _ runs)).mpr ⟨left, list⟩⟩
    clear good
    induction calls with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons head _ ih =>
      obtain ⟨p, step, value⟩ := head
      obtain ⟨tail, runs, rest⟩ := ih
      exact ⟨p :: tail, .cons step runs, .cons value rest⟩

/-- If the caller's value is already known, each producer occurrence
can use that same value inside its branch. -/
theorem move_inside (valid : Idempotent b) (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) (fixed : Determined b a)
    (good : ∀ p ∈ ps, BindingRefines b p.bindings)
    (outer : Reads ⟨a, b⟩ x) :
    List.Forall₂ Reads ps xs ↔ List.Forall₂ (fun p y => Together p a x y) ps xs := by
  constructor
  · intro rows
    induction rows with
    | nil => exact .nil
    | @cons p y rest more read _ ih =>
      have first := good p List.mem_cons_self
      have collected := (singleton_product scope known first.1).mpr ⟨outer, read⟩
      exact .cons (((motion_iff scope known valid).mpr fixed p first x y).mp collected)
        (ih fun q h => good q (List.mem_cons_of_mem _ h))
  · intro rows
    clear good
    induction rows with
    | nil => exact .nil
    | cons joint _ ih =>
      obtain ⟨σ, solved, _, value⟩ := joint
      exact .cons ⟨σ, solved, value⟩ ih

/-- Sharp criterion for all finite collections, including the empty
one. The outer observation is retained even when there are no rows. -/
theorem list_motion_iff (valid : Idempotent b) (scope : SupportedBindings (Before n) b)
    (known : Supported (Before n) a) :
    (∀ ps : List Answer, (∀ p ∈ ps, BindingRefines b p.bindings) →
      ∀ x xs, Collected n b a ps x xs ↔
        Reads ⟨a, b⟩ x ∧ List.Forall₂ (fun p y => Together p a x y) ps xs) ↔
      Determined b a := by
  constructor
  · intro every
    apply (motion_iff scope known valid).mp
    intro p good x y
    constructor
    · intro copied
      have together := ((every [p] (by simpa) x [y]).mp copied).2
      cases together with
      | cons joint _ => exact joint
    · exact together_collected scope known good
  · intro fixed ps good x xs
    rw [collected_product scope known (fun p h => (good p h).1)]
    exact and_congr_right (fun outer => move_inside valid scope known fixed good outer)

end Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope
