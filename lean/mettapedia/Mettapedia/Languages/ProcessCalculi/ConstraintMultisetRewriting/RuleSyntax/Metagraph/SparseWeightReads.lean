module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveWeightedSchedules

/-!
# Reads of a region of sparse weights

A regional read sees the weights at every selected key, including keys
that have weight zero now. A finite assignment outside the region
does not change that read. A support-only client may maintain just
the nonzero selected keys from the same assignments in the same order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SparseWeightReads

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.Machines.ReadOnlyQuery (run checkReads run_eq_of_agrees run_agrees)
open LiveAddressed.Weighted (Assignments assign assign_at patch)

variable {Cell K : Type} [Zero K]

def slice (region : Cell → Bool) (g : Space K Cell) : Space K Cell :=
  g.filter (region · = true)

theorem slice_apply (region : Cell → Bool) (g : Space K Cell) (k : Cell) :
    slice region g k = if region k then g k else 0 := rfl

theorem slice_eq_iff (region : Cell → Bool) (g h : Space K Cell) :
    slice region g = slice region h ↔ ∀ k, region k = true → g k = h k := by
  constructor
  · intro eq k hit
    simpa [slice_apply,hit] using congrArg (fun q : Space K Cell => q k) eq
  · intro same
    ext k
    by_cases hit : region k = true <;> simp [slice_apply,hit,same]

theorem support_slice (region : Cell → Bool) (g : Space K Cell) :
    (slice region g).support = g.support.filter (region · = true) := rfl

variable [DecidableEq Cell] [DecidableEq K]

theorem slice_assign (region : Cell → Bool) (g : Space K Cell) (k : Cell) (w : K) :
    slice region (assign g k w) =
      if region k then assign (slice region g) k w else slice region g := by
  ext j
  by_cases same : j = k
  · subst j
    cases hit : region k <;> simp [slice_apply,hit]
  · cases region k <;> simp [slice_apply,same]

theorem slice_patch (region : Cell → Bool) (g : Space K Cell) (edits : Assignments Cell K) :
    slice region (patch g edits) =
      patch (slice region g) (edits.filter fun e => region e.1) := by
  induction edits generalizing g with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k,w⟩ := e
    rw [patch,ih,slice_assign]
    cases hit : region k <;> simp [hit,patch]

/-- Each address test is for an assigned nonzero weight. In particular
a zero assignment removes support without probing its former path. -/
def patchSupport (region : Cell → Bool) (seen : Finset Cell) :
    Assignments Cell K → Finset Cell
  | [] => seen
  | (key,w)::tail =>
      patchSupport region
        (if w = 0 then seen.erase key
          else if region key then insert key seen else seen.erase key)
        tail

theorem support_patch (region : Cell → Bool) (g : Space K Cell) (edits : Assignments Cell K) :
    (slice region (patch g edits)).support = patchSupport region (slice region g).support edits := by
  induction edits generalizing g with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k,w⟩ := e
    rw [patch,patchSupport,ih]
    congr 1
    ext j
    by_cases same : j = k
    · subst j
      by_cases zero : w = 0 <;> cases hit : region k <;>
        simp [Finsupp.mem_support_iff,slice_apply,zero,hit]
    · by_cases zero : w = 0 <;> cases hit : region k <;>
        simp [Finsupp.mem_support_iff,slice_apply,zero,hit,same]

variable {Region Answer : Type}

/-- Regions can be chosen by an earlier answer; the complete sparse
value of each chosen region is one ordinary query read. -/
def observe (regions : Region → Cell → Bool) (g : Space K Cell) (r : Region) : Space K Cell :=
  slice (regions r) g

/-- Same verdict as materializing every currently requested slice,
but the starting point is each already sampled value and the edit
stream is complete. Empty observations are not ignored. -/
theorem patch_check (regions : Region → Cell → Bool) (g : Space K Cell)
    (edits : Assignments Cell K)
    (p : Mettapedia.Machines.ReadOnlyQuery.Program Region (Space K Cell) Answer) :
    checkReads (observe regions (patch g edits)) (run (observe regions g) p).reads =
      ((run (observe regions g) p).reads.all fun r =>
        decide (patch r.2 (edits.filter fun e => regions r.1 e.1) = r.2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkReads,List.all_eq_true,decide_eq_true_eq]
  have agrees r (hr : r ∈ (run (observe regions g) p).reads) :
      observe regions (patch g edits) r.1 = patch r.2 (edits.filter fun e => regions r.1 e.1) := by
    have old : slice (regions r.1) g = r.2 := run_agrees (observe regions g) p r hr
    rw [observe,slice_patch,old]
  exact ⟨fun h r hr => (agrees r hr).symm.trans (h r hr),
    fun h r hr => (agrees r hr).trans (h r hr)⟩

/-- A validated regional query preserves the whole read word even when
the edit produces a previously unrepresented key elsewhere. -/
theorem patch_agrees (regions : Region → Cell → Bool) (g : Space K Cell)
    (edits : Assignments Cell K)
    (p : Mettapedia.Machines.ReadOnlyQuery.Program Region (Space K Cell) Answer)
    (valid : ((run (observe regions g) p).reads.all fun r =>
      decide (patch r.2 (edits.filter fun e => regions r.1 e.1) = r.2)) = true) :
    run (observe regions (patch g edits)) p = run (observe regions g) p := by
  apply run_eq_of_agrees
  apply (Mettapedia.Machines.ReadOnlyQuery.checkReads_iff ..).mp
  rwa [patch_check]

namespace Controls
open Mettapedia.Machines.ReadOnlyQuery (Program)

def regions (r : Bool) (k : Nat) : Bool := k == (if r then 1 else 0)

def ask : Mettapedia.Machines.ReadOnlyQuery.Program Bool (Space Nat Nat) Bool :=
  .read false fun gate => if gate 0 == 0 then .read true fun found => .pure (found 1 != 0)
    else .pure false

def empty : Space Nat Nat := 0

/-- An empty second region was a real read, not an omitted dependency. -/
theorem insertion_into_empty_region :
    (run (observe regions empty) ask).answer = false ∧
    (run (observe regions (patch empty [(1,5)])) ask).answer = true ∧
    checkReads (observe regions (patch empty [(1,5)])) (run (observe regions empty) ask).reads = false := by
  refine ⟨rfl,rfl,?_⟩
  apply Bool.eq_false_iff.mpr
  intro valid
  have wrong : true = false := Mettapedia.Machines.ReadOnlyQuery.validated_answer _ _ ask valid
  cases wrong

/-- An unrelated addition need not invalidate either branch of this
query or alter its read word. -/
theorem insertion_outside_observed_regions :
    run (observe regions (patch empty [(2,9)])) ask = run (observe regions empty) ask := by
  have same : observe regions (patch empty [(2,9)]) = observe regions empty := by
    funext r
    change slice (regions r) (patch empty [(2,9)]) = slice (regions r) empty
    rw [slice_patch]
    cases r <;> rfl
  rw [same]

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SparseWeightReads
