module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedQueries
public import Mettapedia.Machines.ReadOnlyQueryRetiming
public import Mettapedia.GSLT.Contracts.ReadWindowObservations

/-!
# Moving external reads of the bounded Need machine

Logical requests carry a tick, operation and substituted argument. A
sampling policy assigns an epoch to each occurrence, monotonically for
each fixed operation and argument. Uniform comparison ranges over all
tables of primitive replies, including failures, not just one trusted
service. Equivalence is for the frontier and logical read history. The
physical epoch identifiers are not part of this observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Queries

open Mettapedia.Machines
open Mettapedia.GSLT.Contracts.ReadWindowCuts

variable {H O E F R : Type} {m : ℕ} {Time : Type*}

def clocked (states : Scene H O E F R m) (fuel : ℕ) :=
  explore Prod.mk states fuel

def sampled (whenAt : Input H O m → ℕ → Time)
    (q : ℕ × Input H O m) := (q.2, whenAt q.2 q.1)

variable (states : Scene H O E F R m) (fuel : ℕ) [PartialOrder Time]
  (early late : Input H O m → ℕ → Time)

theorem chronological (order : ∀ q, Monotone (early q)) :
    ReadOnlyQuery.Retiming.Chronological (clocked states fuel) (sampled early) Prod.fst Prod.snd := by
  intro memory
  rw [clocked, explore_reads, visits, List.pairwise_map, List.pairwise_flatMap]
  constructor
  · intro t _
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro x y
    change x = y → early x t ≤ early y t
    rintro rfl
    exact le_rfl
  · apply List.pairwise_lt_range.imp
    intro i j ij x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    change a = b → early a i ≤ early b j
    rintro rfl
    exact order a ij.le

def active (whenAt : Input H O m → ℕ → Time)
    (memory : Input H O m × Time → Output H F R m) (t : ℕ) : Handler H O F R m :=
  fun op x => memory ((op, x), whenAt (op,x) t)

theorem retiming_iff (left : ∀ q, Monotone (early q)) (right : ∀ q, Monotone (late q)) :
    ReadOnlyQuery.Retiming.Preserves (clocked states fuel) (sampled early) (sampled late) ↔
      ∀ memory : Input H O m × Time → Output H F R m,
      ∀ q ∈ visits (active early memory) states fuel, late q.2 q.1 = early q.2 q.1 := by
  let _ : Nontrivial (Output H F R m) :=
    ⟨.value (.const .anonymous), .value (.refl (.const .anonymous)), by intro h; cases h⟩
  rw [ReadOnlyQuery.Retiming.chronological_iff (clocked states fuel)
    (sampled early) (sampled late) Prod.fst Prod.snd
    (fun _ => rfl) (fun _ eq => Prod.ext rfl eq)
    (chronological states fuel early left) (chronological states fuel late right)]
  simp only [clocked, explore_reads, List.forall_mem_map]
  rfl

section Boundaries

variable {depth : ℕ} (allowed : Input H O m → Set ℕ)
  (first next : ℕ → Cut depth)

/-- A different sequence of permitted boundaries for each primitive
and substituted argument. -/
def version (q : Input H O m) (t : ℕ) := Edits.seen allowed (first t) q

theorem version_mono (order : Monotone first) (q : Input H O m) :
    Monotone (version allowed first q) := by
  intro i j le k seen
  exact ⟨seen.1, seen.2.trans (order le)⟩

theorem version_eq (q : Input H O m) (t : ℕ) :
    version allowed next q t = version allowed first q t ↔
      ∀ i ∈ allowed q, (i ≤ (next t).val ↔ i ≤ (first t).val) := by
  rw [← Edits.seen_eq_iff, record_same_key]
  exact ⟨fun h r hr => (show r = q from hr).symm ▸ h, fun h => h (Set.mem_singleton q)⟩

/-- Only reachable sites need to be protected. A permitted boundary
crossed at a reachable read is a genuine obstruction to a uniform
trace-preserving change of clock. -/
theorem move_iff (left : Monotone first) (right : Monotone next) :
    ReadOnlyQuery.Retiming.Preserves (clocked states fuel)
        (sampled (version allowed first)) (sampled (version allowed next)) ↔
      ∀ memory : Input H O m × Set ℕ → Output H F R m,
      ∀ q ∈ visits (active (version allowed first) memory) states fuel,
      ∀ i ∈ allowed q.2, (i ≤ (next q.1).val ↔ i ≤ (first q.1).val) := by
  rw [retiming_iff _ _ _ _ (version_mono _ _ left) (version_mono _ _ right)]
  simp only [version_eq]

end Boundaries

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Queries
