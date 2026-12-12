module

public import Mettapedia.Logic.FiniteGroundCongruence

/-!
# Checking class joins in a finite ground congruence

Partition labels are internal bookkeeping, not representative terms. A
reader can build the partition in any order: every strict join must be
explained by an input equation or by equal child classes at that step.
Checking that the result is closed then supplies the reverse inclusion.
This gives a separate correctness criterion for a batched or indexed
implementation without trusting its choice of labels or its schedule.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.FiniteGroundCongruenceReplay

open Mettapedia.Logic.FiniteGroundCongruence

variable {V : Type} [DecidableEq V]

inductive Join (α : Type) where
  | equation (a b : α)
  | application (a b : α)
  deriving DecidableEq

def Join.pair : Join V → V × V
  | .equation a b | .application a b => (a, b)

def applicationReady (shape : Shape V) (palette : V → V) (a b : V) : Bool :=
  match shape a, shape b with
  | some xs, some ys =>
      (xs.length == ys.length) && (xs.zip ys).all (fun (l, r) => palette l == palette r)
  | _, _ => false

def licensed (shape : Shape V) (equations : Finset (V × V)) (palette : V → V) : Join V → Bool
  | .equation a b => decide ((a, b) ∈ equations)
  | .application a b => applicationReady shape palette a b

def recolor (palette : V → V) (a b : V) (v : V) : V :=
  if palette v = palette b then palette a else palette v

def replay (shape : Shape V) (equations : Finset (V × V)) :
    List (Join V) → (V → V) → Option (V → V)
  | [], palette => some palette
  | j :: rest, palette =>
      if licensed shape equations palette j then
        replay shape equations rest (recolor palette j.pair.1 j.pair.2)
      else none

theorem licensed_entails (shape : Shape V) (equations : Finset (V × V)) (palette : V → V)
    (sound : ∀ l r, palette l = palette r → Entails shape equations l r)
    (j : Join V) (allowed : licensed shape equations palette j = true) :
    Entails shape equations j.pair.1 j.pair.2 := by
  cases j with
  | equation a b => exact .given (of_decide_eq_true allowed)
  | application a b =>
    cases left : shape a <;> cases right : shape b <;>
      simp [licensed, applicationReady, left, right, List.all_eq_true] at allowed
    case some.some xs ys =>
      exact .application left right allowed.1 (fun p h => sound _ _ (allowed.2 p.1 p.2 h))

theorem recolor_sound {shape : Shape V} {equations : Finset (V × V)} (palette : V → V)
    (sound : ∀ l r, palette l = palette r → Entails shape equations l r)
    (a b : V) (edge : Entails shape equations a b) {l r : V}
    (joined : recolor palette a b l = recolor palette a b r) : Entails shape equations l r := by
  by_cases left : palette l = palette b <;> by_cases right : palette r = palette b
  · exact sound _ _ (left.trans right.symm)
  · have eq : palette a = palette r := by simpa [recolor, left, right] using joined
    exact .trans (sound _ _ left) (.trans (.symm edge) (sound _ _ eq))
  · have eq : palette l = palette a := by simpa [recolor, left, right] using joined
    exact .trans (sound _ _ eq) (.trans edge (sound _ _ right.symm))
  · exact sound _ _ (by simpa [recolor, left, right] using joined)

theorem replay_sound {shape : Shape V} {equations : Finset (V × V)} (log : List (Join V))
    {initial final : V → V}
    (sound : ∀ a b, initial a = initial b → Entails shape equations a b)
    (finished : replay shape equations log initial = some final) :
    ∀ a b, final a = final b → Entails shape equations a b := by
  induction log generalizing initial with
  | nil =>
    have same := Option.some.inj finished
    subst final
    exact sound
  | cons j rest ih =>
    simp only [replay] at finished
    split at finished
    · rename_i ready
      apply ih (finished := finished)
      exact fun _ _ same => recolor_sound initial sound _ _ (licensed_entails shape equations initial sound j ready) same
    · contradiction

variable [Fintype V]

def classMembers (palette : V → V) (x : V) : Finset V :=
  Finset.univ.filter fun y => palette y = palette x

theorem recolor_class_union (palette : V → V) (a b x : V) (moves : palette x = palette b) :
    classMembers (recolor palette a b) x = classMembers palette a ∪ classMembers palette b := by
  ext y
  by_cases same : palette y = palette b <;> simp [classMembers, recolor, moves, same]

/-- Moving a member from the smaller class at least doubles the size
of its class. No claim is made about the relative costs of finding the join. -/
theorem smaller_recolor_doubles (palette : V → V) (a b x : V)
    (distinct : palette a ≠ palette b)
    (smaller : (classMembers palette b).card ≤ (classMembers palette a).card)
    (moves : palette x = palette b) :
    2 * (classMembers palette b).card ≤ (classMembers (recolor palette a b) x).card := by
  rw [recolor_class_union palette a b x moves, Finset.card_union_of_disjoint]
  · omega
  · apply Finset.disjoint_left.mpr
    intro y left right
    simp only [classMembers, Finset.mem_filter, Finset.mem_univ, true_and] at left right
    exact distinct (left.symm.trans right)

def closed (shape : Shape V) (equations : Finset (V × V)) (palette : V → V) : Bool :=
  decide (∀ p ∈ equations, palette p.1 = palette p.2) &&
    decide (∀ a b, applicationReady shape palette a b = true → palette a = palette b)

theorem checked_replay_exact {shape : Shape V} {equations : Finset (V × V)}
    (log : List (Join V)) (final : V → V) (issued : replay shape equations log id = some final)
    (complete : closed shape equations final = true) (a b : V) :
    final a = final b ↔ (a, b) ∈ decidePairs shape equations := by
  rw [decidePairs_iff]
  constructor
  · exact replay_sound log (fun l r h => by have eq : l = r := h; subst r; exact .refl _) issued a b
  · intro equality
    simp only [closed, Bool.and_eq_true, decide_eq_true_eq] at complete
    apply entails_respects final complete.1 _ equality
    intro l r xs ys left right length children
    apply complete.2 l r
    simp [applicationReady, left, right, length, List.all_eq_true]
    exact fun a b member => children (a, b) member

section Controls

/-- Two aliases of applications justify a join of the heads only after the
child alias has been observed. The same premature join is rejected. -/
theorem application_join_requires_reached_children :
    let shape : Shape (Fin 6) := fun v =>
      if v = 2 then some [4] else if v = 3 then some [5] else none
    let edges : Finset (Fin 6 × Fin 6) := {(0, 2), (1, 3), (4, 5)}
    let first : List (Join (Fin 6)) := [.equation 0 2, .equation 1 3]
    (replay shape edges (first ++ [.application 2 3]) id).isNone = true ∧
      ((replay shape edges (first ++ [.equation 4 5, .application 2 3]) id).map
        (fun p => (closed shape edges p, p 0 == p 1))) = some (true, true) := by
  decide_cbv

/-- An equation between applications need not equate their operators.
Congruence transports equality through builders, not backward through them. -/
theorem compound_equation_does_not_identify_operators :
    let shape : Shape (Fin 4) := fun v =>
      if v = 0 then some [2] else if v = 1 then some [3] else none
    let edges : Finset (Fin 4 × Fin 4) := {(0, 1)}
    (0, 1) ∈ decidePairs shape edges ∧ (2, 3) ∉ decidePairs shape edges := by
  intro shape edges
  let final : Fin 4 → Fin 4 := recolor id 0 1
  have issued : replay shape edges [.equation 0 1] id = some final := rfl
  have complete : closed shape edges final = true := by decide_cbv
  exact ⟨(checked_replay_exact _ _ issued complete 0 1).mp rfl,
    fun joined => by
      have wrong := (checked_replay_exact _ _ issued complete 2 3).mpr joined
      exact (by decide : final 2 ≠ final 3) wrong⟩

end Controls
end Mettapedia.Logic.FiniteGroundCongruenceReplay
