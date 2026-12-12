module

public import Mettapedia.GSLT.Memo.IndexedOccurrenceReuse
public import Mettapedia.GSLT.Memo.ReuseEconomics

/-!
# Zero-error information for retained observations

For a finite family of possible histories the exact alphabet size is the
number of different observations, not the number of histories or visited
slots. This concerns unconditional replay from a key alone. A validator may
use side information or decline a hit. It is not a Shannon entropy estimate
or a lower bound on the size of every invalidation stamp.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Memo.OccurrenceInformation
open Mettapedia.GSLT.Dynamics.MemoizationObserver
open Mettapedia.Machines.Cursor.OccurrenceQueryRevisions
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex

variable {H O C : Type*}

/-- Includes the empty family and a one-element observation alphabet:
zero bits suffice for a fixed answer. -/
theorem exact_alphabet [Fintype H] [DecidableEq O] [Fintype C] (obs : H → O) :
    (∃ key : H → C, SoundKey key obs) ↔
      (Finset.univ.image obs).card ≤ Fintype.card C := by
  classical
  let alphabet := Finset.univ.image obs
  have real (a : alphabet) : ∃ h, obs h = a.val := by
    obtain ⟨h, _, eq⟩ := Finset.mem_image.mp a.property
    exact ⟨h, eq⟩
  constructor
  · rintro ⟨key, sound⟩
    let encode (a : alphabet) := key (real a).choose
    have inj : Function.Injective encode := by
      intro a b eq
      apply Subtype.ext
      exact (real a).choose_spec.symm.trans ((sound _ _ eq).trans (real b).choose_spec)
    simpa [alphabet] using Fintype.card_le_of_injective encode inj
  · intro capacity
    obtain ⟨pack⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥alphabet) (β := C) (by simpa [alphabet] using capacity)
    let symbol (h : H) : alphabet := ⟨obs h, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    exact ⟨fun h => pack (symbol h), fun _ _ eq => congrArg Subtype.val (pack.injective eq)⟩

theorem bits_suffice_iff [Fintype H] [DecidableEq O] (obs : H → O) (bits : Nat) :
    (∃ key : H → (Fin bits → Bool), SoundKey key obs) ↔
      (Finset.univ.image obs).card ≤ 2 ^ bits := by
  simpa using (exact_alphabet (C := Fin bits → Bool) obs)

/-- Operational form: a decoder with no store access succeeds on every
encoded history. Unused codewords may fail, even for an empty alphabet. -/
theorem decodable_bits_iff [Fintype H] [DecidableEq O] (obs : H → O) (bits : Nat) :
    (∃ (key : H → (Fin bits → Bool)) (decode : (Fin bits → Bool) → Option O),
      ∀ h, decode (key h) = some (obs h)) ↔ (Finset.univ.image obs).card ≤ 2 ^ bits := by
  classical
  rw [← bits_suffice_iff]
  constructor
  · rintro ⟨key,decode,correct⟩
    exact ⟨key, fun x y eq => Option.some.inj
      ((correct x).symm.trans ((congrArg decode eq).trans (correct y)))⟩
  · rintro ⟨key,sound⟩
    let decode (code : Fin bits → Bool) :=
      if rep : ∃ h, key h = code then some (obs rep.choose) else none
    refine ⟨key,decode,fun h => ?_⟩
    have rep : ∃ x, key x = key h := ⟨h,rfl⟩
    simp [decode, rep, sound _ _ rep.choose_spec]

def column : Request Bool := (0,true)
private def digit (r : Nat × Tuple Bool) : Bool := r.2[1]?.getD false

/-- Encode a word by actual single-row inserts; every row matches the same
column query, and each occurrence carries one data bit. -/
def putWord (s : State Bool) : List Bool → State Bool
  | [] => s
  | b :: rest => putWord (advance s (.put [true,b])) rest

private theorem read_word (s : State Bool) (past : Past s.store) (word : List Bool) :
    (observe (putWord s word).store column).map digit =
      (observe s.store column).map digit ++ word := by
  induction word generalizing s with
  | nil => simp [putWord]
  | cons b tail ih =>
    change (observe (putWord (advance s (.put [true,b])) tail).store column).map digit = _
    rw [ih _ (past_add _ _ past)]
    change (observe (Mettapedia.Machines.Cursor.StampedSnapshots.add s.store [true,b]) column).map digit ++ _ = _
    rw [observe_add _ _ _ past]
    simp [selectReply, column, keyMatch, digit, List.append_assoc]

/-- Same request, same width, same success count, same slot positions:
even so, all bit words are distinguished by their ordered answers. -/
def wordAnswer {n : Nat} (w : Fin n → Bool) : Answers Bool :=
  observe (putWord initial (List.ofFn w)).store column

theorem distinguishes_words (n : Nat) : Function.Injective (@wordAnswer n) := by
  intro left right same
  have eq := congrArg (List.map digit) same
  simp only [wordAnswer, read_word initial past_empty] at eq
  exact List.ofFn_injective (List.append_cancel_left eq)

theorem word_bits_exact (n bits : Nat) :
    (∃ key : (Fin n → Bool) → (Fin bits → Bool), SoundKey key wordAnswer) ↔ n ≤ bits := by
  rw [bits_suffice_iff, Finset.card_image_of_injective _ (distinguishes_words n)]
  simpa using (pow_le_pow_iff_right₀ (by decide : 1 < (2:Nat)) (n := n) (m := bits))

example : (∃ key : (Fin 0 → Bool) → (Fin 0 → Bool), SoundKey key wordAnswer) :=
  (word_bits_exact 0 0).2 le_rfl
example : ¬∃ key : (Fin 3 → Bool) → (Fin 2 → Bool), SoundKey key wordAnswer :=
  fun h => (by decide : ¬3 ≤ 2) ((word_bits_exact 3 2).1 h)

#print axioms exact_alphabet
#print axioms decodable_bits_iff
#print axioms word_bits_exact
end Mettapedia.GSLT.Memo.OccurrenceInformation
