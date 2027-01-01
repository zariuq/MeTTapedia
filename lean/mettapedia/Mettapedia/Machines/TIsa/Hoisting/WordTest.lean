module

public import Mettapedia.Machines.TIsa.Hoisting.Window
public import Mettapedia.Machines.TIsa.MeasuredCharge

/-!
# The word operations for the loop entry test

The products of two 32-bit quantities fit a word. The running sum
uses carry, and a negative displacement uses borrow. The exact test
has an additional intermediate-sum requirement. A failed test selects
the checked body and does not report a fault.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Hoisting

open SourceSyntax WordExecution


namespace Span

def add (x y : Word) : Option Word :=
  if x.uaddOverflow y then none else some (x+y)

theorem added {x y z : Word} : add x y = some z ↔ z.toNat = x.toNat + y.toNat := by
  have bound := z.isLt
  simp only [add, BitVec.uaddOverflow, decide_eq_true_eq]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · rename_i fits
    rw [Option.some.injEq, ← BitVec.toNat_inj, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact eq_comm

def shift (x : Word) (d : Int) : Option Word :=
  if d < 0 then
    let amount := BitVec.ofNat 64 (-d).toNat
    if x.usubOverflow amount then none else some (x-amount)
  else add x (BitVec.ofNat 64 d.toNat)

theorem shifted {x z : Word} {d : Int} (small : -(2^64 : Int) < d ∧ d < 2^64) :
    shift x d = some z ↔ (z.toNat : Int) = x.toNat + d := by
  rw [shift]
  split
  · have mk : (BitVec.ofNat 64 (-d).toNat).toNat = (-d).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.usubOverflow, mk, decide_eq_true_eq]
    split
    · simp only [reduceCtorEq, false_iff]
      omega
    · rw [Option.some.injEq, ← BitVec.toNat_inj,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, mk]; omega), mk]
      omega
  · rw [added, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

def product (k n : BitVec 32) : Word :=
  k.zeroExtend 64 * BitVec.ofNat 64 (n.toNat - 1)

theorem product_exact (k n : BitVec 32) : (product k n).toNat = k.toNat * (n.toNat - 1) := by
  have x := k.isLt
  have y := n.isLt
  have limit := AllowanceHoist.product_fits x (show n.toNat - 1 < 2^32 by omega)
  simp only [product, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show n.toNat - 1 < 2^64 by omega), Nat.mod_eq_of_lt limit]

def test (s : Span) (q len : Word) (k n : BitVec 32) : Bool :=
  if q < BitVec.ofNat 64 (-s.lo).toNat then false else
  match (add q (product k n)).bind (fun x => shift x s.hi) with
  | none => false
  | some stop => decide (stop ≤ len)

theorem test_iff (s : Span) (q len : Word) (k n : BitVec 32)
    (low : -(2^64 : Int) < s.lo) (high : s.hi < 2^64) :
    s.test q len k n = true ↔
      s.Ends q.toNat k.toNat n.toNat len.toNat ∧ q.toNat + k.toNat * (n.toNat - 1) < 2^64 := by
  have sorted := s.sorted
  have fit : -(2^64 : Int) < s.hi ∧ s.hi < 2^64 := ⟨by omega,high⟩
  have mk : (BitVec.ofNat 64 (-s.lo).toNat).toNat = (-s.lo).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [test, BitVec.lt_def, mk]
  unfold Ends atOffset
  split
  · simp only [Bool.false_eq_true, false_iff]
    omega
  · have shape : ∀ a : Option Word,
        (match a with | none => false | some stop => decide (stop ≤ len)) = true ↔
          ∃ z, a = some z ∧ z.toNat ≤ len.toNat := by
      intro a
      cases a <;> simp [BitVec.le_def]
    rw [shape]
    constructor
    · rintro ⟨z,got,small⟩
      obtain ⟨x,first,last⟩ := Option.bind_eq_some_iff.mp got
      rw [added, product_exact] at first
      have := (shifted fit).mp last
      have := x.isLt
      omega
    · rintro ⟨⟨positive,limit⟩,room⟩
      let x := q.toNat + k.toNat * (n.toNat-1)
      let y : Int := (x : Int) + s.hi
      have eqx : (BitVec.ofNat 64 x).toNat = x := Nat.mod_eq_of_lt room
      have length := len.isLt
      have eqy : ((BitVec.ofNat 64 y.toNat).toNat : Int) = y := by
        dsimp [y,x]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg (by omega)]
      refine ⟨BitVec.ofNat 64 y.toNat, Option.bind_eq_some_iff.mpr ⟨BitVec.ofNat 64 x, ?_, ?_⟩, ?_⟩
      · rw [added, product_exact]
        exact eqx
      · rw [shifted fit, eqx, eqy]
      · rw [← Int.ofNat_le, eqy]
        dsimp [y,x]
        omega

end Span

end Mettapedia.Machines.TIsa.Hoisting
