module

public import Mettapedia.SetTheory.Profiles.ProfileGraphReadoutPresentations

/-!
# Replay material graph comparisons

Positive evidence proposes a cross-graph bisimulation and all the
parent ports related by this witness. Negative evidence claims a
separating round. Reconstruct the surviving pairs independently by
deletion, rather than assigning new colours to the rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.Material

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Finite

inductive Question where
  | equal | member

inductive Evidence where
  | bisimulation (colors hits : List Nat)
  | separated (depth : Nat) (colors : List Nat)

def claim (q : Question) (a b : Checked) : Prop :=
  match q with
  | .equal => material a = material b
  | .member => material a ∈ material b

variable (a b : Checked)

def relates (colors : List Nat) (x : Node a) (y : Node b) : Prop :=
  colors[x.val]? = colors[a.val.rows.length + y.val]?

instance (cs : List Nat) : DecidableRel (relates a b cs) :=
  fun x y => inferInstanceAs (Decidable (cs[x.val]? = cs[a.val.rows.length + y.val]?))

def ports (cs : List Nat) : List Nat :=
  (List.finRange (row b (root b)).length).filterMap fun k =>
    if relates a b cs (root a) (occurrenceTarget b (root b) k) then some k.val else none

def positive (q : Question) (cs hits : List Nat) : Prop :=
  cs.length = a.val.rows.length + b.val.rows.length ∧
  IsBisimulation (edge a) (edge b) (relates a b cs) ∧
    match q with
    | .equal => hits = [0] ∧ relates a b cs (root a) (root b)
    | .member => hits = ports a b cs ∧ hits ≠ []

def negative (q : Question) (depth : Nat) (cs : List Nat) : Prop :=
  cs.length = a.val.rows.length + b.val.rows.length ∧ depth ≤ cs.length ∧
  (∀ x y, relates a b cs x y ↔ (x,y) ∈ rounds (edge a) (edge b) depth) ∧
    match q with
    | .equal => ¬ relates a b cs (root a) (root b)
    | .member => ∀ y, edge b (root b) y → ¬ relates a b cs (root a) y

instance (q : Question) (cs hits : List Nat) : Decidable (positive a b q cs hits) := by
  cases q <;> unfold positive IsBisimulation <;> dsimp only <;> infer_instance

instance (q : Question) (n : Nat) (cs : List Nat) : Decidable (negative a b q n cs) := by
  cases q <;> unfold negative <;> dsimp only <;> infer_instance

def check (q : Question) : Evidence → Bool
  | .bisimulation cs hits => decide (positive a b q cs hits)
  | .separated n cs => decide (negative a b q n cs)

theorem positive_sound {q : Question} {cs hits : List Nat}
    (ok : check a b q (.bisimulation cs hits)) : claim q a b := by
  obtain ⟨_,bisim,query⟩ := of_decide_eq_true ok
  cases q with
  | equal =>
    exact HSet.bisimilar_iff_decorate_eq.mp (bisim.bisimilar query.2)
  | member =>
    obtain ⟨rfl,ne⟩ := query
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hk
    split at hi
    · rename_i h
      exact HSet.mem_decorate.mpr ⟨_, occurrence_edge b _ i,
        (HSet.bisimilar_iff_decorate_eq.mp (bisim.bisimilar h)).symm⟩
    · contradiction

theorem negative_sound {q : Question} {cs : List Nat} {n : Nat}
    (ok : check a b q (.separated n cs)) : ¬ claim q a b := by
  obtain ⟨_,_,colors,query⟩ := of_decide_eq_true ok
  have keep (x : Node a) (y : Node b)
      (e : HSet.decorate (edge a) x = HSet.decorate (edge b) y) :
      relates a b cs x y := by
    obtain ⟨R,hR,h⟩ := HSet.decorate_eq_decorate_iff.mp e
    exact (colors x y).mpr (bisimulation_in_rounds _ _ R hR _ h)
  intro h
  cases q with
  | equal => exact query (keep _ _ h)
  | member =>
    obtain ⟨y,hy,e⟩ := HSet.mem_decorate.mp h
    exact query y hy (keep _ _ e.symm)

end Mettapedia.Validation.MeTTa.Relay.Material

end
