module

public import Mettapedia.Machines.RowForecast

/-!
# Consecutive cuts on a reader of proof terms

The last row of the example mentions row 2. That one refers twice
to row 1, which uses row 0. No subsequent line contains 0 or 1.
An implicit demand on row 3 needs a separate mark.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RowRetirement.Controls

open Mettapedia.Logic.TierZero.ChronologicalClosure
open Mettapedia.Machines.DecimalMentions
open ReadOnlyQuery

def prefixRows : List (List Nat) := [[],[0],[1,1],[],[3]]
def postRows : List (List Nat) := [[2]]

def input : List Run := [⟨[0],true⟩,⟨[1],true⟩,⟨[2],true⟩,
  ⟨[3],true⟩,⟨[4],true⟩,⟨[2],false⟩]

def chunksOfInput := input.map Run.symbols

def keep (pinned : Finset Nat) := forecast 255 chunksOfInput pinned 5 0 5

theorem mentions :
    keep ∅ = {2} ∧ keep {3} = {2,3} := by
  decide +kernel

theorem cuts :
    release id {5} 0 (prefixRows ++ postRows) = {3,4} ∧
    online id id {5} (keep ∅) 0 prefixRows postRows = {3,4} ∧
    online id id {5,3} (keep {3}) 0 prefixRows postRows = {4} := by
  decide +kernel

def cells (i : Nat) := some (i+10)

theorem ordered : Earlier id 0 (prefixRows ++ postRows) := by
  simp [prefixRows,postRows,Earlier]

theorem cut_safe :
    Preserves cells id {5} 0 (prefixRows ++ postRows)
      (online id id {5} (keep ∅) 0 prefixRows postRows) := by
  rw [cuts.2.1, ← cuts.1]
  exact conservative ordered (fun _ => List.Subset.refl _) Finset.Subset.rfl

theorem hidden_required :
    ¬ Preserves cells id {5,3} 0 (prefixRows ++ postRows)
      (online id id {5,3} (keep ∅) 0 prefixRows postRows) := by
  intro h
  have gone : 3 ∈ online id id {5,3} (keep ∅) 0 prefixRows postRows := by decide +kernel
  have absent := preserves_iff.mp h 3 (.root (by decide)) gone
  cases absent

/-- Keeping just the last literal reference loses a child. -/
theorem one_hop_fails :
    ¬ Preserves cells id {5} 0 (prefixRows ++ postRows) {0,3,4} := by
  intro h
  have live : Accessible id {5} 0 (prefixRows ++ postRows) 0 := by
    apply (reaches_iff ordered).mp
    decide +kernel
  cases preserves_iff.mp h _ live (by decide)

/-- Literal tests on an overapproximation can keep additional rows.
Here the future lookup of row 1 is covered indirectly via row 2. -/
theorem indirect :
    1 ∉ keep ∅ ∧ Preserves cells id {5,1} 0 (prefixRows ++ postRows)
      (online id id {5,1} (keep ∅) 0 prefixRows postRows) := by
  refine ⟨by decide +kernel,?_⟩
  apply (greatest ordered (by simp [cells]) (by decide +kernel)).mpr
  decide +kernel

/-- The order and multiplicity of the data-dependent reads are
preserved, even though row 1 is stored just once. -/
def query : Program Nat (Option Nat) Bool :=
  .read 2 fun v => if v = some 12 then
    .read 1 fun x => .read 1 fun y => .read 0 fun z => .pure (x == y && z == some 10)
  else .read 4 fun _ => .pure false

theorem trace :
    run (retire cells (online id id {5} (keep ∅) 0 prefixRows postRows)) query =
      (⟨true,[(2,some 12),(1,some 11),(1,some 11),(0,some 10)]⟩ :
        Observation Nat (Option Nat) Bool) := by
  rw [answers cut_safe query]
  · rfl
  · intro pair used
    apply (reaches_iff ordered).mp
    change pair ∈ [(2,some 12),(1,some 11),(1,some 11),(0,some 10)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Splitting a numeral across chunks must not turn it into two
references. Overflow must not wrap 257 to 1 in an eight-bit word. -/
theorem chunk_numbers :
    (feed 255 (start 15 (fun _ => 0))
      [.digit 1,.digit 2,.boundary false]).last 12 = 15 ∧
    ([ [Symbol.digit 1], [.digit 2,.boundary false] ].foldl (feed 255)
      (start 15 (fun _ => 0))).last 2 = 0 ∧
    (feed 255 (start 15 (fun _ => 0))
      [.digit 2,.digit 5,.digit 7,.boundary false]).last 1 = 0 ∧
    (feed 255 (start 15 (fun _ => 0)) [.boundary false]).last 0 = 0 ∧
    (feed 255 (start 15 (fun _ => 0)) [.digit 0,.boundary false]).last 0 = 15 := by
  decide +kernel

end Mettapedia.Machines.RowRetirement.Controls
