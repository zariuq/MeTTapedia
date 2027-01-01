module

public import Mettapedia.GSLT.Compilation.BottomUp.StagingEmission
public import Mathlib.Tactic.Ring

/-!
# From retained equations to byte output

A syntax bound does not by itself control writing a program. This
file compares two ways to assemble a sequence of byte strings, each
terminated by one line feed. The render function can itself use any
encoding. Empty rows and rows containing newlines need no exceptions.

The cost here is volume of materialized output buffers. It is not
a bound on resident memory, allocator behavior, or the cost of rendering
an individual row. An implementation sharing immutable tails has a
different cost from one allocating a contiguous string at each suffix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Rendering

open AnswerSearch Staging

universe u v w
variable {A : Type w} (row : A → List UInt8)

/-- Format one contiguous buffer per nonempty suffix. -/
def suffixes : List A → List UInt8 × Nat
  | [] => ([],0)
  | a::as =>
    let tail := suffixes as
    let bytes := row a ++ 10 :: tail.1
    (bytes,bytes.length + tail.2)

/-- Join once, taking care to add a final newline only when there
is a last row. -/
def joined (as : List A) : List UInt8 :=
  match as with
  | [] => []
  | _::_ => List.intercalate [10] (as.map row) ++ [10]

/-- Reverse directly into the accumulator. One pass over each row,
one final reversal, no previously written bytes copied between rows. -/
def write : List A → List UInt8 → List UInt8
  | [], rev => rev.reverse
  | a::as, rev => write as (10 :: List.reverseAux (row a) rev)

theorem write_correct (as : List A) (rev : List UInt8) :
    write row as rev = rev.reverse ++ (suffixes row as).1 := by
  induction as generalizing rev with
  | nil => simp [write,suffixes]
  | cons a as ih =>
    rw [write,ih]
    simp [suffixes,List.reverseAux_eq,List.append_assoc]

theorem bytes (as : List A) : (suffixes row as).1 = joined row as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change row a ++ 10 :: (suffixes row as).1 = _
    rw [ih]
    cases as with
    | nil => simp [joined]
    | cons b bs => simp [joined,List.intercalate_cons_cons,List.append_assoc]

theorem equivalent (as : List A) : write row as [] = joined row as := by
  rw [write_correct,bytes]
  rfl

theorem volume (as : List A) :
    (joined row as).length = (as.map fun a => (row a).length).sum + as.length := by
  rw [← bytes]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [suffixes,List.length_append,List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Earlier rows are copied once, later rows once per earlier row
plus once for themselves. -/
def weighted : Nat → List A → Nat
  | _, [] => 0
  | i, a::as => i * ((row a).length + 1) + weighted (i+1) as

theorem suffix_volume (as : List A) (i : Nat) :
    weighted row (i+1) as = (suffixes row as).2 + i * (suffixes row as).1.length := by
  induction as generalizing i with
  | nil => simp [weighted,suffixes]
  | cons a as ih =>
    rw [weighted,ih]
    simp only [suffixes,List.length_append,List.length_cons]
    ring

theorem quadratic (as : List A) :
    as.length * (as.length+1) ≤ 2 * (suffixes row as).2 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have lower : as.length ≤ (suffixes row as).1.length := by
      rw [bytes,volume]
      omega
    rw [Nat.mul_add] at ih
    rw [suffixes,List.length_cons]
    simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.add_mul]
    omega

theorem flat_cost (n : Nat) (a : A) :
    2 * (suffixes row (List.replicate n a)).2 =
      n * (n+1) * ((row a).length+1) := by
  induction n with
  | zero => simp [suffixes]
  | succ n ih =>
    have amount : (suffixes row (List.replicate n a)).1.length = n * (row a).length + n := by
      rw [bytes,volume,List.length_replicate,List.map_replicate,List.sum_replicate,smul_eq_mul]
    rw [List.replicate_succ,suffixes]
    simp only [List.length_append,List.length_cons,amount,Nat.mul_add 2 _ (suffixes row _).2,ih]
    ring

/-- Two full writes suffice for the accumulating version, including
the final reversal. Count output cells as they are allocated. -/
def volumeOfWrites : List A → Nat → Nat
  | [], pending => pending
  | a::as, pending =>
    let k := (row a).length + 1
    k + volumeOfWrites as (pending+k)

theorem linear (as : List A) (pending : Nat) :
    volumeOfWrites row as pending = 2 * (joined row as).length + pending := by
  rw [← bytes]
  induction as generalizing pending with
  | nil => simp [volumeOfWrites,suffixes]
  | cons a as ih =>
    simp only [suffixes,List.length_append,List.length_cons,volumeOfWrites,ih]
    omega

variable {Q : Type u} {V : Type v} [DecidableEq Q]

/-- When rendering widths vary, use an explicit byte allowance
per counted node. No bound on names or integers is inferred from
syntax alone. The extra term pays for one separator per entry. -/
theorem staged (P : Equations Q V) (probe : Probe V) (bank : List Q) (publicKey : Q → Bool)
    (distinct : bank.Nodup) (render : Q × Code Q V → List UInt8) (width : Nat)
    (cost : ∀ a ∈ emittedBodies P probe bank publicKey, (render a).length ≤ width * size probe a.2) :
    volumeOfWrites render (emittedBodies P probe bank publicKey) 0 ≤
      2 * (width * weight (bodyCost P probe) bank + bank.length) := by
  have allowance (items : List (Q × Code Q V))
      (bound : ∀ a ∈ items, (render a).length ≤ width * size probe a.2) :
      (items.map fun a => (render a).length).sum ≤
        width * (items.map fun a => size probe a.2).sum := by
    induction items with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (bound _ List.mem_cons_self) (ih (fun _ h => bound _ (List.mem_cons_of_mem _ h)))
  have count : (emittedBodies P probe bank publicKey).length ≤ bank.length := by
    rw [emittedBodies,List.length_map,roots]
    exact List.length_filter_le _ _
  rw [linear,volume,Nat.add_zero]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add ((allowance _ cost).trans
    (Nat.mul_le_mul_left _ (output_size _ _ _ _ distinct))) count)

end Mettapedia.GSLT.Compilation.BottomUp.Rendering
