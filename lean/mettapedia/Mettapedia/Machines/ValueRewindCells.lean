module

public import Mettapedia.Machines.ValueRewind
public import Mettapedia.Machines.GenerationInvalidation

/-!
# Rewinding values, suspended calls and their argument storage

An address includes its pool. A saved mark has a separate bound for
each pool. The fixed edges of a row describe its value. Removable
entries include *all* addresses of one memo record, including keys
and outputs. An old answer to a question about a new argument is
unsafe even if the answer itself has an old address.

With all retained rows available and indivisible cache entries, the
largest safe subtable is obtained by dropping exactly the entries
that refer beyond the mark. The comparison is by inclusion, without
a numerical model of latency.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ValueRewind

variable {K I V P : Type}

abbrev Location (P : Type) := P × Nat

def below (mark : P → Nat) (k : Location P) := decide (k.2 < mark k.1)

structure Entry (K V : Type) where
  keys : List K
  answers : List K
  tag : V

def references (e : Entry K V) := e.keys ++ e.answers

structure Row (K I V : Type) where
  fixed : List K
  memo : I → Option (Entry K V)

def edges (r : Row K I V) : Set K :=
  {j | j ∈ r.fixed ∨ ∃ i e, r.memo i = some e ∧ j ∈ references e}

def fits (keep : K → Bool) (e : Entry K V) : Bool :=
  (references e).all keep

def prune (keep : K → Bool) (r : Row K I V) : Row K I V :=
  {r with memo := fun i => (r.memo i).filter (fits keep)}

variable {keep : K → Bool} {r : Row K I V} {i : I} {e : Entry K V}

theorem prune_entry :
    (prune keep r).memo i = some e ↔
      r.memo i = some e ∧ ∀ j ∈ references e, keep j = true := by
  simp [prune, Option.filter_eq_some_iff, fits]

def CoreClosed (store : K → Row K I V) (keep : K → Bool) :=
  ∀ k, keep k = true → ∀ j ∈ (store k).fixed, keep j = true

variable {store other : K → Row K I V}

theorem necessary (h : Closed edges store keep) : CoreClosed store keep :=
  fun k live j fixed => h k live j (.inl fixed)

theorem prune_iff : Closed edges (prune keep ∘ store) keep ↔ CoreClosed store keep := by
  constructor
  · exact necessary
  · intro ok k live j arc
    rcases arc with fixed | ⟨index, entry, hit, refers⟩
    · exact ok k live j fixed
    · exact (prune_entry.mp hit).2 j refers

/-- Only deletion of whole memo records is allowed. -/
def Subtable (keep : K → Bool) (small large : K → Row K I V) :=
  ∀ k, keep k = true →
    (small k).fixed = (large k).fixed ∧
    ∀ i e, (small k).memo i = some e → (large k).memo i = some e

theorem maximal (sub : Subtable keep other store) (valid : Closed edges other keep) :
    Subtable keep other (prune keep ∘ store) := by
  intro k live
  obtain ⟨same, old⟩ := sub k live
  refine ⟨same, fun i e selected => prune_entry.mpr ⟨old i e selected, ?_⟩⟩
  exact fun j refers => valid k live j (.inr ⟨i,e,selected,refers⟩)

theorem subtable_prune : Subtable keep (prune keep ∘ store) store :=
  fun _ _ => ⟨rfl, fun _ _ chosen => (prune_entry.mp chosen).1⟩

theorem safe_repair_iff :
    (∃ corrected, Subtable keep corrected store ∧ Closed edges corrected keep) ↔
      CoreClosed store keep := by
  constructor
  · rintro ⟨corrected, sub, ok⟩ k kept j here
    rw [← (sub k kept).1] at here
    exact necessary ok k kept j here
  · exact fun safe => ⟨_, subtable_prune, prune_iff.mpr safe⟩

/-- The scan need only visit the retained rows that were touched
since the last mark. A row hosting an external table also counts. -/
theorem dirty_iff {old : K → Row K I V} (closed : Closed edges old keep)
    (changed : Set K) (tracked : ∀ k, keep k = true → k ∉ changed → store k = old k) :
    Closed edges store keep ↔
      ∀ k ∈ changed, keep k = true → ∀ j ∈ edges (store k), keep j = true := by
  constructor
  · intro h k _; exact h k
  · intro check k live
    by_cases dirty : k ∈ changed
    · exact check k dirty live
    · rw [tracked k live dirty]
      exact closed k live

open GenerationInvalidation

/-- A whole table can instead change generation, provided the clear
on wrap and the invariant excluding future tags are respected.
This clears the logical links, including hidden key references. -/
theorem reset_edges (limit : Nat) (s : State I (Entry K V))
    (ok : WellFormed limit s) (xs : List K) :
    edges ⟨xs, project (invalidate limit s)⟩ = {j | j ∈ xs} := by
  rw [invalidate_empty limit s ok]
  ext j
  simp [edges]

end Mettapedia.Machines.ValueRewind
