module

public import Mettapedia.Machines.TIsa.Scalar
public import Mathlib.Data.List.Basic

/-!
# Return places

A path records the most recent descent first. Zero denotes the call
entry. The binary path code records the entire route. A function with
few return places can use a table of their ranks instead, without a
bound on the depth of the source expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

abbrev Path := List Bool

def number : Path → Nat
  | [] => 1
  | b :: p => 2 * number p + b.toNat

theorem limits (p : Path) :
    2^p.length ≤ number p ∧ number p < 2^(p.length + 1) := by
  induction p with
  | nil => decide
  | cons b p ih =>
    rw [number,List.length_cons,Nat.pow_succ 2 (p.length+1),Nat.pow_succ 2 p.length]
    rw [Nat.pow_succ] at ih
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem positive (p : Path) : 0 < number p := (Nat.two_pow_pos _).trans_le (limits p).1

theorem number_injective : Function.Injective number := by
  intro p
  induction p with
  | nil =>
    rintro (_|⟨b,t⟩) eq
    · rfl
    · have h := positive t;rw [number,number] at eq;omega
  | cons b p ih =>
    rintro (_|⟨c,q⟩) eq
    · have h := positive p;rw [number,number] at eq;omega
    · rw [number,number] at eq
      cases b <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at eq <;>
        first | omega | exact congrArg _ (ih (by omega))

theorem fits_iff (p : Path) : number p < 2^64 ↔ p.length < 64 := by
  constructor
  · intro math
    by_contra shortage
    have big := Nat.pow_le_pow_right (n := 2) (by decide)
      (show 64 ≤ p.length by omega)
    exact (Nat.not_le_of_lt math) (big.trans (limits p).1)
  · intro depth
    exact (limits p).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem wraps_to_entry :
    number (List.replicate 64 false) = 2^64 ∧
    BitVec.ofNat 64 (number (List.replicate 64 false)) = 0 := by decide +kernel

/-- Only the first occurrence of a return place is needed. -/
def dense (sites : List Path) (p : Path) := sites.idxOf p + 1

theorem dense_bounds {p : Path} {sites : List Path} (mem : p ∈ sites) :
    0 < dense sites p ∧ dense sites p ≤ sites.length :=
  ⟨Nat.succ_pos _,List.idxOf_lt_length_of_mem mem⟩

theorem dense_get {p : Path} {sites : List Path} (mem : p ∈ sites) :
    sites[dense sites p - 1]? = some p := by
  simp only [dense,Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem), List.getElem_idxOf]

theorem dense_faithful {p : Path} {sites : List Path} (mem : p ∈ sites)
    (room : sites.length < 2^64) :
    let k := BitVec.ofNat 64 (dense sites p)
    k ≠ 0 ∧ sites[k.toNat - 1]? = some p := by
  obtain ⟨pos,upper⟩ := dense_bounds mem
  have eq : (BitVec.ofNat 64 (dense sites p)).toNat = dense sites p := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (upper.trans_lt room)]
  refine ⟨?_,?_⟩
  · intro zero
    rw [zero, show (0 : Word).toNat = 0 from rfl] at eq
    omega
  · rw [eq]
    exact dense_get mem

theorem deep_single :
    dense [List.replicate 64 false] (List.replicate 64 false) = 1 := by decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
