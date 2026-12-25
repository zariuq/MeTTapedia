module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCases

/-!
# Proofs for all clauses of a list

A proof by cases uses clauses that are known. Here the clauses stand in a list, the first ones are known to be valid,
and every further one has a proof from clauses before it. The proofs are written down, each with the place of its
clause, and they are checked in portions.

* `Reasoning.shows`: an entry proves the clause at its place, from the clauses before a limit.
* `Reasoning.showsFrom`: the same for a portion of the entries.
* `Reasoning.shown_of_portions`: portions that follow each other are put together.
* `Reasoning.all_valid_of_entries`: **if every further clause has an entry, then all clauses are valid.**
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Reasoning

open CodedWorlds

/-- Whether an entry proves the clause at its place, from the clauses before a limit. -/
def shows (R : Reasoning) (cs : List InferenceCode) (limit : Nat → Nat) (e : Nat × Proof) : Bool :=
  match cs[e.1]? with
  | some c => e.2.proves R (before cs (limit e.1)) c
  | none => false

/-- Whether this holds for the entries from the place `first` on, as many as `size`. -/
def showsFrom (R : Reasoning) (cs : List InferenceCode) (limit : Nat → Nat) (entries : List (Nat × Proof))
    (first size : Nat) : Bool :=
  (List.range size).all fun i => match entries[first + i]? with
    | some e => R.shows cs limit e
    | none => true

variable {R : Reasoning} {cs : List InferenceCode} {limit : Nat → Nat}

/-- **Portions of entries** that follow each other are put together. -/
theorem shown_of_portions {entries : List (Nat × Proof)} (size portions : Nat)
    (enough : entries.length ≤ portions * size)
    (all : ∀ k < portions, R.showsFrom cs limit entries (k * size) size = true) :
    ∀ e ∈ entries, R.shows cs limit e = true := by
  intro e mem
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
  have positive : 0 < size := by
    rcases Nat.eq_zero_or_pos size with rfl | positive
    · omega
    · exact positive
  have here := List.all_eq_true.mp
    (all (i / size) ((Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_lt_of_le inside enough)))
    (i % size) (List.mem_range.mpr (Nat.mod_lt i positive))
  rwa [Nat.div_add_mod', List.getElem?_eq_getElem inside] at here

/-- **All clauses of a list are valid** if the first ones are, and if every further one has an entry that proves it from
clauses before it. -/
theorem all_valid_of_entries {W : CodedWorlds} (G : Ground W R.arity R.kinds R.logic) (right : R.Right)
    (sorted : ∀ c ∈ cs, c.sorted R.arity = true) {first : Nat}
    (known : ∀ (k : Nat) (c : InferenceCode), k < first → cs[k]? = some c → Valid (R.layers.Holds G.Holds) c)
    (below : ∀ k, first ≤ k → limit k ≤ k) {entries : List (Nat × Proof)}
    (places : entries.map (·.1) = List.range' first (cs.length - first))
    (shown : ∀ e ∈ entries, R.shows cs limit e = true) :
    ∀ c ∈ cs, Valid (R.layers.Holds G.Holds) c := by
  refine all_valid G right sorted known fun k c further there => ?_
  have inside : k ∈ entries.map (·.1) := by
    have := (List.getElem?_eq_some_iff.mp there).1
    rw [places]
    exact List.mem_range'_1.mpr ⟨further, by omega⟩
  obtain ⟨⟨_, p⟩, mem, rfl⟩ := List.mem_map.mp inside
  have here := shown _ mem
  dsimp only at there
  dsimp only [shows] at here
  rw [there] at here
  exact ⟨_, below _ further, p, here⟩

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Reasoning
