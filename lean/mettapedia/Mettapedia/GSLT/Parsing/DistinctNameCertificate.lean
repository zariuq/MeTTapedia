module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.String.Basic
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.DistinctNameCertificate

def advance : Nat → List Nat → Option Nat
  | seen, [] => some seen
  | seen, key :: rest =>
    if seen.testBit key then none
    else advance (seen ||| (1 <<< key)) rest

private theorem advance_append (seen : Nat) (left right : List Nat) :
    advance seen (left ++ right) = (advance seen left).bind (fun next => advance next right) := by
  induction left generalizing seen with
  | nil => rfl
  | cons key rest ih =>
    simp only [List.cons_append, advance]
    split
    · rfl
    · exact ih _

private theorem advance_sound (seen last : Nat) (keys : List Nat)
    (accepted : advance seen keys = some last) :
    (∀ key ∈ keys, seen.testBit key = false) ∧ keys.Nodup := by
  induction keys generalizing seen with
  | nil => simp
  | cons key rest ih =>
    simp only [advance] at accepted
    split at accepted
    · contradiction
    next fresh =>
      have next := ih (seen ||| (1 <<< key)) accepted
      have keySet : (seen ||| (1 <<< key)).testBit key = true := by
        simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      have keyNotSeen : seen.testBit key = false := by
        cases h : seen.testBit key with
        | false => rfl
        | true => exact (fresh h).elim
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, next.2⟩⟩
      · intro item member
        rcases List.mem_cons.mp member with rfl | inRest
        · exact keyNotSeen
        · have absent := next.1 item inRest
          rw [Nat.testBit_or] at absent
          cases h : seen.testBit item with
          | false => rfl
          | true => simp [h] at absent
      · intro duplicate
        have clash := keySet.symm.trans (next.1 key duplicate)
        cases clash

/-- Arithmetic keys are checked, so distinct keys imply distinct names
without an injectivity assumption on the key function. -/
def nameKey (modulus : Nat) (name : String) : Nat :=
  (name.toList.foldl (fun code char => code * 257 + char.toNat + 1) 0) % modulus

def advanceNames (modulus seen : Nat) (names : List String) : Option Nat :=
  advance seen (names.map (nameKey modulus))

theorem advanceNames_append (modulus seen : Nat) (left right : List String) :
    advanceNames modulus seen (left ++ right) =
      (advanceNames modulus seen left).bind (fun next => advanceNames modulus next right) := by
  simp only [advanceNames, List.map_append, advance_append]

theorem distinct_sound (modulus finish : Nat) (names : List String)
    (accepted : advanceNames modulus 0 names = some finish) : names.Nodup :=
  List.Nodup.of_map (nameKey modulus) (advance_sound 0 finish (names.map (nameKey modulus)) accepted).2

end Mettapedia.GSLT.Parsing.DistinctNameCertificate
