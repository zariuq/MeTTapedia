module

public import Mettapedia.GSLT.Distinction.OrderedSimulation

/-! # Transporting a schedule through an ordered simulation

An index selects an occurrence in the successor list. Two occurrences with
the same endpoint may have different indices. A missing occurrence stops
the scheduled run. The same indices lift an entire infinite path.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Distinction
universe u v
variable {S : Type u} {T : Type v}

def OrderedSystem.scheduled (s : OrderedSystem S) (start : S) (pick : Nat → Nat) : Nat → Option S
  | 0 => some start
  | n+1 => (s.scheduled start pick n).bind fun q => (s.step q)[pick n]?

namespace OrderedSimulation
variable {s : OrderedSystem S} {t : OrderedSystem T} {R : S → T → Prop}

private theorem same_index {as : List S} {bs : List T} (paired : List.Forall₂ R as bs) (i : Nat) :
    Option.Rel R as[i]? bs[i]? := by
  induction paired generalizing i with
  | nil => simp
  | cons h _ ih => cases i with
    | zero => exact .some h
    | succ i => exact ih i

theorem scheduled (simulation : OrderedSimulation s t R) {x y} (initial : R x y) (pick : Nat → Nat) (n : Nat) :
    Option.Rel R (s.scheduled x pick n) (t.scheduled y pick n) := by
  induction n with
  | zero => exact .some initial
  | succ n ih =>
    simp only [OrderedSystem.scheduled]
    generalize s.scheduled x pick n = left at ih ⊢
    generalize t.scheduled y pick n = right at ih ⊢
    cases ih with
    | none => exact .none
    | some h => exact same_index (simulation.step h) (pick n)

/-- An infinite execution and its image take the same numbered alternative
at every step. This applies in either direction of an ordered simulation. -/
theorem infinite (simulation : OrderedSimulation s t R) (source : Nat → S) {start : T}
    (initial : R (source 0) start) (path : ∀ n, source (n+1) ∈ s.step (source n)) :
    ∃ target : Nat → T, target 0 = start ∧ ∀ n, R (source n) (target n) ∧ ∃ i : Nat,
      (s.step (source n))[i]? = some (source (n+1)) ∧ (t.step (target n))[i]? = some (target (n+1)) := by
  have indexed (n : Nat) := List.getElem?_of_mem (path n)
  choose pick step using indexed
  have live (n : Nat) : s.scheduled (source 0) pick n = some (source n) := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [OrderedSystem.scheduled,ih] using step n
  let observed := t.scheduled start pick
  have paired (n : Nat) : ∃ y, observed n = some y ∧ R (source n) y := by
    have both := simulation.scheduled initial pick n
    rw [live n] at both
    change Option.Rel R (some (source n)) (observed n) at both
    cases next : observed n with
    | none => rw [next] at both; cases both
    | some y => exact ⟨y,rfl,Option.rel_some_some.mp (next ▸ both)⟩
  choose target seen related using paired
  refine ⟨target,Option.some.inj (seen 0).symm,fun n => ⟨related n,pick n,step n,?_⟩⟩
  have later := seen (n+1)
  change (observed n).bind _ = _ at later
  simpa only [seen n,Option.bind_some] using later

/-- Observation of an actual infinite path, including every intermediate
state. Choosing a predicate on these streams gives existential or universal
infinite-path queries over exactly this observation. -/
def ObservesInfinite {A : Type*} (system : OrderedSystem S) (start : S) (see : S → A) (stream : Nat → A) :=
  ∃ path : Nat → S, path 0 = start ∧ (∀ n, path (n+1) ∈ system.step (path n)) ∧ ∀ n, see (path n) = stream n

private theorem lift_stream {A : Type*} (simulation : OrderedSimulation s t R) {x y}
    (initial : R x y) (see : S → A) (see' : T → A) (agrees : ∀ a b, R a b → see a = see' b) {stream}
    (available : ObservesInfinite s x see stream) : ObservesInfinite t y see' stream := by
  obtain ⟨path,first,steps,views⟩ := available
  obtain ⟨target,loaded,follows⟩ := simulation.infinite path (first ▸ initial) steps
  refine ⟨target,loaded,fun n => ?_,fun n => (agrees _ _ (follows n).1).symm.trans (views n)⟩
  obtain ⟨i,_,at_⟩ := (follows n).2
  exact List.mem_of_getElem? at_

theorem infinite_observations {A : Type*} (simulation : OrderedSimulation s t R) {x y}
    (initial : R x y) (see : S → A) (see' : T → A) (agrees : ∀ a b, R a b → see a = see' b) (stream) :
    ObservesInfinite s x see stream ↔ ObservesInfinite t y see' stream :=
  ⟨lift_stream simulation initial see see' agrees,
    lift_stream simulation.symm initial see' see (fun a b h => (agrees b a h).symm)⟩

end OrderedSimulation
end Mettapedia.GSLT.Distinction
