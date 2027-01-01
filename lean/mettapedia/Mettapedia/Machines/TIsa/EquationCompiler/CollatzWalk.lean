module

public import Mettapedia.Machines.TIsa.EquationCompiler.Collatz
import Mathlib.Tactic.FinCases

/-!
# Signed integer semantics for every finite allowance

Each payment buys one evaluation of the four-argument walk, including
an exit test or an overflow. The reference recurrence operates on integers.
On the odd branch both the product and its successor must fit separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz

open PreparedWordGuards (Fits decode_in_range word_fits)

abbrev Within (v : Int) := Fits (2^63) v
def Representable (s : Inputs Int) : Prop := ∀ j, Within (s j)

def walk (s : Inputs Int) : Result (Fin 4) Int :=
  let i := s 0
  let m := s 1
  let n := s 2
  let k := s 3
  if i = m then .answer k
  else if n = 1 then
    if Within (i+1) then .again (args (i+1) m (i+1) k) else .elsewhere
  else if n % 2 = 0 then
    if Within (k+1) then .again (args i m (n/2) (k+1)) else .elsewhere
  else if Within (3*n) ∧ Within (3*n+1) ∧ Within (k+1) then
    .again (args i m (3*n+1) (k+1))
  else .elsewhere

theorem representable_args {i m n k : Int} :
    Representable (args i m n k) ↔ Within i ∧ Within m ∧ Within n ∧ Within k := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨hi, hm, hn, hk⟩ j
    fin_cases j
    · exact hi
    · exact hm
    · exact hn
    · exact hk

theorem preserved {s t : Inputs Int} (ok : Representable s) (h : walk s = .again t) :
    Representable t := by
  have small : Within (s 2 / 2) := by
    have := ok 2
    unfold Within Fits at *
    omega
  unfold walk at h
  dsimp only at h
  split_ifs at h <;> cases h
  · exact representable_args.mpr ⟨by assumption, ok 1, by assumption, ok 3⟩
  · exact representable_args.mpr ⟨ok 0, ok 1, small, by assumption⟩
  · rename_i fits
    exact representable_args.mpr ⟨ok 0, ok 1, fits.2.1, fits.2.2⟩

abbrev word (n : Int) := BitVec.ofInt 64 n
def encode (s : Inputs Int) : Inputs Word := word ∘ s
def decode (p : Inputs Word) : Inputs Int := fun j => (p j).toInt

theorem encode_args (i m n k : Int) :
    encode (args i m n k) = args (word i) (word m) (word n) (word k) := by
  funext j
  fin_cases j <;> rfl

theorem decode_ok (p : Inputs Word) : Representable (decode p) := fun j => word_fits (p j)

theorem encode_decode (p : Inputs Word) : encode (decode p) = p :=
  funext fun _ => BitVec.ofInt_toInt

theorem decode_encode {s : Inputs Int} (ok : Representable s) : decode (encode s) = s :=
  funext fun j => decode_in_range _ (ok j)

def encodeResult : Result (Fin 4) Int → Result (Fin 4) Word
  | .answer k => .answer (word k)
  | .again s => .again (encode s)
  | .elsewhere => .elsewhere

def encodeStop : Stop (Fin 4) Int → Stop (Fin 4) Word
  | .answer k => .answer (word k)
  | .pause s => .pause (encode s)
  | .returnToSource s => .returnToSource (encode s)

def encodeReport (r : Report (Fin 4) Int) : Report (Fin 4) Word :=
  ⟨r.spent, encodeStop r.stop⟩

theorem inc (x : Word) :
    Checked.reference .plus x 1 =
      if Within (x.toInt+1) then some (word (x.toInt+1)) else none := rfl

theorem odd (x : Word) :
    (Checked.reference .times 3 x).bind (fun y => Checked.reference .plus y 1) =
      if Within (3*x.toInt) ∧ Within (3*x.toInt+1) then some (word (3*x.toInt+1)) else none := by
  change (Checked.pack (3*x.toInt)).bind _ = _
  by_cases h : Within (3*x.toInt)
  · rw [Checked.pack, ite_eq_left h, Option.bind_some, inc, decode_in_range _ h]
    simp only [h, true_and]
  · rw [Checked.outside h, Option.bind_none]
    simp only [h, false_and, ↓reduceIte]

theorem reference_step (p : Inputs Word) :
    (body Checked.reference).eval p = encodeResult (walk (decode p)) := by
  have same (x y : Word) : x = y ↔ x.toInt = y.toInt :=
    ⟨congrArg BitVec.toInt, BitVec.eq_of_toInt_eq⟩
  rw [body_eval, odd]
  simp only [same (p 0) (p 1), same (p 2) 1, same (p 2 &&& 1) 0, parity, inc]
  have half_eq : (p 2).sshiftRight 1 = word ((p 2).toInt / 2) := by
    rw [← half, word, BitVec.ofInt_toInt]
  simp only [walk, decode, half_eq, show (1 : Word).toInt = 1 from rfl,
    show (0 : Word).toInt = 0 from rfl, ← and_assoc]
  split_ifs <;>
    simp_all only [next, encodeResult, encode_args, word, BitVec.ofInt_toInt, ↓reduceIte,
      and_false, and_true, not_true_eq_false]

theorem machine_step (p : Inputs Word) :
    (body Checked.machine).eval p = encodeResult (walk (decode p)) := by
  rw [← optimized, optimize, reference_step]

theorem placed_step {L : Type} [DecidableEq L] (ρ : Layout (Fin 4) L) (s : L → Word) :
    (((body Checked.machine).compile ρ).run s).read ρ.name =
      encodeResult (walk (decode (ρ.read s))) := by
  rw [Body.turn _ (valid _), machine_step]

theorem numeric {s : Inputs Int} (ok : Representable s) (budget : Nat) :
    calls (body Checked.machine).eval budget (encode s) =
      encodeReport (calls walk budget s) := by
  induction budget generalizing s with
  | zero => rfl
  | succ b ih =>
    rw [calls, calls, machine_step, decode_encode ok]
    cases h : walk s with
    | answer | elsewhere => rfl
    | again t =>
      simp only [encodeResult, ih (preserved ok h)]
      rfl

/-- Arbitrary sequential grants, with a choice of register and spill
layout and arbitrary scratch values at each entry. -/
theorem paid_walk (p : Inputs Word) (slices : List (Slice 4 Word)) :
    slices.foldl (more (body Checked.machine)) ⟨0, .pause p⟩ =
      encodeReport (calls walk (slices.map Slice.budget).sum (decode p)) := by
  rw [runs _ (valid _), ← numeric (decode_ok p), encode_decode]

theorem paid_written (p : Inputs Word) (slices : List (Slice 4 Word)) :
    slices.foldl (more (written Checked.machine)) ⟨0, .pause p⟩ =
      encodeReport (calls walk (slices.map Slice.budget).sum (decode p)) := by
  rw [runs _ (written_valid _), funext (optimize Checked.machine),
    ← numeric (decode_ok p), encode_decode]

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz
