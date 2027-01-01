module

public import Mettapedia.Machines.TIsa.EquationCompiler.DivisionConstants
import Mathlib.Tactic.FinCases

/-!
# One checked turn of the Collatz walk

The four parameters are the current starting index, the exclusive
limit, the current iterate and the number of Collatz steps so far.
The limit test comes first. Passing from one trajectory to the next
costs a turn and leaves the step count alone.

The equation uses a floored remainder and an exact quotient. Its
specialization uses a one-bit mask and a signed shift. The shift is
only read on the even branch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz

open PreparedWordGuards (Fits decode_in_range word_fits)

abbrev Inputs (V : Type) := Fin 4 → V

def args {V : Type} (i m n k : V) : Inputs V :=
  fun j => if j = 0 then i else if j = 1 then m else if j = 2 then n else k

theorem expand {V : Type} (s : Inputs V) : args (s 0) (s 1) (s 2) (s 3) = s := by
  funext j
  fin_cases j <;> rfl

def matching (i m : Word) : Option Word := some (booleanWord (i == m))

def lowBit (x mask : Word) : Option Word := some (x &&& mask)

def shift (x k : Word) : Option Word := some (x.sshiftRight k.toNat)

theorem remainder (x : Word) :
    Division.spec .floorRem x 2 = .value (x &&& 1) := by
  have mask : x &&& 1 = BitVec.ofInt 64 (x.toInt % 2) := SignedDivision.mask x 1 (by decide)
  have small : Fits (2^63) (x.toInt % 2) := by unfold Fits; omega
  rw [mask, Division.spec, ite_eq_right (by decide : (2 : Word) ≠ 0)]
  change Division.ofExactInt (x.toInt.fmod 2) = _
  rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
  exact ite_eq_left small

theorem parity (x : Word) : (x &&& 1).toInt = x.toInt % 2 := by
  have mask : x &&& 1 = BitVec.ofInt 64 (x.toInt % 2) := SignedDivision.mask x 1 (by decide)
  rw [mask, decode_in_range _ (by unfold Fits; omega)]

theorem quotient (x : Word) (even : x &&& 1 = 0) :
    Division.spec .exactQuot x 2 = .value (x.sshiftRight 1) := by
  have zero : Division.spec .floorRem x 2 = .value 0 := by rw [remainder, even]
  rw [← Division.loweredKnown_constant_exact x 2 (.inl zero)]
  change Division.Outcome.value (SignedArithmetic.divide x (1#64 <<< (1 : Nat))).1 = _
  rw [Division.sdiv_pos_pow2_eq_sar_of_mask_eq_zero x 1 (by decide) (by decide) even]

theorem half (x : Word) : (x.sshiftRight 1).toInt = x.toInt / 2 := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

def increment {X : Type} (ops : Checked.Algebra) (x : X) : Expr X Word :=
  .pair (ops .plus) (.var x) (.num 1)

def triplePlusOne {X : Type} (ops : Checked.Algebra) (x : X) : Expr X Word :=
  .pair (ops .plus) (.pair (ops .times) (.num 3) (.var x)) (.num 1)

def update {X : Type} (ρ : Fin 4 → X) (ops : Checked.Algebra) (value : Expr X Word) :
    Body Word X :=
  .again [⟨ρ 2, value⟩, ⟨ρ 3, increment ops (ρ 3)⟩]

def initialCases (ops : Checked.Algebra) (rest : Body Word (Fin 4)) : Body Word (Fin 4) :=
  .choose (.pair matching (.var 0) (.var 1)) (· == 1) (.answer (.var 3))
    (.choose (.var 2) (· == 1)
      (.again [⟨0, increment ops 0⟩, ⟨2, increment ops 0⟩]) rest)

/-- The two lexical results of the literal division compiler. -/
def written (ops : Checked.Algebra) : Body Word (Fin 4) :=
  initialCases ops <|
    .bind (Division.literal .floorRem (.var 2) 2)
      (.choose (.var none) (· == 0)
        (.bind (Division.literal .exactQuot (.var (some 2)) 2)
          (update (some ∘ some) ops (.var none)))
        (update some ops (triplePlusOne ops (some 2))))

/-- The specialized turn has no local results to save. -/
def body (ops : Checked.Algebra) : Body Word (Fin 4) :=
  initialCases ops <|
    .choose (.pair lowBit (.var 2) (.num 1)) (· == 0)
      (update id ops (.pair shift (.var 2) (.num 1)))
      (update id ops (triplePlusOne ops 2))

theorem written_valid (ops : Checked.Algebra) : (written ops).Valid := by
  simp [written, initialCases, update, Body.Valid]

theorem valid (ops : Checked.Algebra) : (body ops).Valid := by
  simp [body, initialCases, update, Body.Valid]

def next (i m : Word) : Option Word → Option Word → Result (Fin 4) Word
  | some n, some k => .again (args i m n k)
  | _, _ => .elsewhere

theorem update_read {X : Type} [DecidableEq X] (ρ : Fin 4 → X) (inj : Function.Injective ρ)
    (ops : Checked.Algebra) (value : Expr X Word) (s : X → Word) :
    ((update ρ ops value).eval s).read ρ =
      next (s (ρ 0)) (s (ρ 1)) (value.eval s) (ops .plus (s (ρ 3)) 1) := by
  cases a : value.eval s <;> cases b : ops .plus (s (ρ 3)) 1 <;>
    simp only [update, increment, Body.eval, together, a, Expr.eval, b,
      Bind.bind, Option.bind_some, Option.bind_none, pure, Result.recur, Result.read, next]
  congr 1
  funext j
  simp only [Function.comp_apply, Function.update_apply, inj.eq_iff, args]
  fin_cases j <;> rfl

theorem update_eval (ops : Checked.Algebra) (v : Expr (Fin 4) Word) (s : Inputs Word) :
    (update id ops v).eval s = next (s 0) (s 1) (v.eval s) (ops .plus (s 3) 1) := by
  have eq := update_read id Function.injective_id ops v s
  have same (r : Result (Fin 4) Word) : r.read id = r := by cases r <;> rfl
  exact (same _).symm.trans eq

theorem initialCases_eval (ops : Checked.Algebra) (rest : Body Word (Fin 4)) (s : Inputs Word) :
    (initialCases ops rest).eval s =
      if s 0 = s 1 then .answer (s 3)
      else if s 2 = 1 then
        match ops .plus (s 0) 1 with
        | some i => .again (args i (s 1) i (s 3))
        | none => .elsewhere
      else rest.eval s := by
  simp only [initialCases, Body.eval, Expr.eval, matching, booleanWord, Bind.bind, Option.bind_some,
    beq_iff_eq, Result.finish, increment, together]
  by_cases done : s 0 = s 1
  · simp [done]
  simp only [done, ↓reduceIte, show (0 : Word) ≠ 1 by decide]
  split
  · cases h : ops .plus (s 0) 1
    · rfl
    · simp only [Option.bind_some, pure, Result.recur]
      congr 1
      funext j
      fin_cases j <;> rfl
  · rfl

theorem optimize (ops : Checked.Algebra) (s : Inputs Word) :
    (written ops).eval s = (body ops).eval s := by
  rw [written, body, initialCases_eval, initialCases_eval]
  split
  · rfl
  split
  · rfl
  simp only [Body.eval, Division.literal_eq, Division.operands, Expr.eval, Bind.bind,
    Option.bind_some, remainder, Division.Outcome.read, extend, Option.elim, lowBit, beq_iff_eq]
  split
  · rename_i even
    simp only [quotient _ even, Result.read_read]
    rw [update_read (some ∘ some) (fun _ _ h => Option.some.inj (Option.some.inj h)), update_eval]
    rfl
  · rw [update_read _ (fun _ _ h => Option.some.inj h), update_eval]
    rfl

theorem body_eval (ops : Checked.Algebra) (s : Inputs Word) :
    (body ops).eval s =
      if s 0 = s 1 then .answer (s 3)
      else if s 2 = 1 then
        match ops .plus (s 0) 1 with
        | some i => .again (args i (s 1) i (s 3))
        | none => .elsewhere
      else if s 2 &&& 1 = 0 then
        next (s 0) (s 1) (some ((s 2).sshiftRight 1)) (ops .plus (s 3) 1)
      else
        next (s 0) (s 1) ((ops .times 3 (s 2)).bind (fun x => ops .plus x 1))
          (ops .plus (s 3) 1) := by
  rw [body, initialCases_eval]
  split
  · rfl
  split
  · rfl
  simp only [Body.eval, Expr.eval, Bind.bind, Option.bind_some, lowBit,
    beq_iff_eq, update_eval, triplePlusOne, shift]
  rfl

theorem optimized (s : Inputs Word) :
    (written Checked.reference).eval s = (body Checked.machine).eval s := by
  have ops : Checked.machine = Checked.reference :=
    funext fun op => funext fun a => funext (Checked.on_words op a)
  rw [ops, optimize]

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz
