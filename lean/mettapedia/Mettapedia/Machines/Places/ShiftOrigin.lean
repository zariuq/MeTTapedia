module

public import Mettapedia.Machines.Places.DirectOpening

/-!
# Opening a term in the gap left by an earlier shift

A shift inserts a run of unused variables. An opening inside that
run followed by another shift is a single shift of the original.
The interval condition is exact uniformly over terms and argument
rows, except that an empty edit is always legal. For a known source
the binding support gives a sharper necessary and sufficient test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ShiftOrigin

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Machines.ImageAgreement

variable {H : Type}

def rise (cut amount i : Nat) := if i < cut then i else i + amount

theorem shift_idx (cut amount i : Nat) :
    Term.lift cut amount (.idx i : Term H) = .idx (rise cut amount i) := by
  rw [Term.lift, rise]
  split <;> rfl

theorem as_map (cut amount : Nat) (t : Term H) :
    Term.lift cut amount t = Term.substituteMany (fun i => .idx (rise cut amount i)) t :=
  SupportShape.read_view ⟨.lift amount, cut, t⟩

/-- Argument rows are in de Bruijn order, innermost first. -/
def edit (d extra : Nat) (args : List (Term H)) (t : Term H) :=
  Term.lift d extra (fill args d t)

def image (d extra : Nat) (args : List (Term H)) (i : Nat) :=
  Term.lift d extra (underBinders d (slots args) i)

theorem edit_eq (d extra : Nat) (args : List (Term H)) (t : Term H) :
    edit d extra args t = Term.substituteMany (image d extra args) t := by
  rw [edit, fill, as_map, Term.substituteMany_comp]
  congr 1
  funext i
  exact (as_map d extra _).symm

theorem edit_idx (d extra i : Nat) (args : List (Term H)) :
    edit d extra args (.idx i) = image d extra args i := by
  rw [edit_eq, Term.substituteMany_idx]

theorem empty_edit (d extra : Nat) (t : Term H) :
    edit d extra [] t = Term.lift d extra t := by
  have fixed : fill [] d t = t := Images.unchanged ⟨.apply [], d, t⟩ (by simp [Images.fixed])
  rw [edit, fixed]

/-- At fixed shape the key consists of the images of the used slots.
Cut, arity, lifting and even the original free positions may differ. -/
theorem edit_key {a b : Term H} (same : SupportShape.shape a = SupportShape.shape b)
    (d k e j : Nat) (xs ys : List (Term H)) :
    edit d k xs a = edit e j ys b ↔
      SupportShape.images a (image d k xs) = SupportShape.images b (image e j ys) := by
  rw [edit_eq, edit_eq, SupportShape.image_iff same]

theorem exact_at (base gap d extra : Nat) (args : List (Term H)) (t : Term H) :
    edit d extra args (Term.lift base gap t) =
        Term.lift base (gap - args.length + extra) t ↔
      ∀ i ∈ SupportShape.support t, image d extra args (rise base gap i) =
        .idx (rise base (gap - args.length + extra) i) := by
  rw [edit_eq, as_map, Term.substituteMany_comp, as_map,
      SupportShape.image_iff (s := t) (t := t) rfl]
  simp only [SupportShape.images, List.map_inj_left, Term.substituteMany_idx]

theorem inside (base gap d extra : Nat) (args : List (Term H)) (t : Term H)
    (start : base ≤ d) (stop : d + args.length ≤ base + gap) :
    edit d extra args (Term.lift base gap t) =
      Term.lift base (gap - args.length + extra) t := by
  apply (exact_at _ _ _ _ _ _).mpr
  intro i _
  by_cases inner : i < base
  · have below : i < d := by omega
    simp [image, rise, inner, underBinders_eq, below, Term.lift]
  · have above : ¬ i + gap < d := by omega
    have past : args.length ≤ i + gap - d := by omega
    rw [rise, ite_eq_right inner, image, underBinders_eq, ite_eq_right above, slots,
        List.getElem?_eq_none past, Option.getD_none, shift_idx, shift_idx]
    unfold rise
    split_ifs <;> congr 1 <;> omega

/-- Combining adjacent or overlapping inserted intervals also covers
an insertion exactly at the right boundary of the first interval. -/
theorem combine (base gap d extra : Nat) (t : Term H)
    (start : base ≤ d) (stop : d ≤ base + gap) :
    Term.lift d extra (Term.lift base gap t) = Term.lift base (gap + extra) t := by
  simpa only [empty_edit, List.length_nil, Nat.sub_zero] using
    inside base gap d extra [] t start (by simpa)

theorem cancel (base : Nat) (args : List (Term H)) (t : Term H) :
    fill args base (Term.lift base args.length t) = t := by
  simpa only [edit, Images.lift_id, Nat.sub_self, Nat.add_zero] using
    inside base args.length base 0 args t le_rfl le_rfl

/-- The gate knows only the previous shift and the edit interval.
A single exposed index and a row of indices witness necessity, even
for a signature with no nullary constructor. -/
theorem universal_iff (base gap d width extra : Nat) :
    (∀ (args : List (Term H)), args.length = width → ∀ t,
      edit d extra args (Term.lift base gap t) = Term.lift base (gap - width + extra) t) ↔
    (width = 0 ∧ extra = 0) ∨ (base ≤ d ∧ d + width ≤ base + gap) := by
  constructor
  · intro all
    by_cases zero : width = 0
    · subst width
      by_cases skip : extra = 0
      · exact Or.inl ⟨rfl, skip⟩
      right
      have lo := all [] rfl (.idx d)
      have hi := all [] rfl (.idx base)
      simp only [empty_edit, shift_idx, Term.idx.injEq, rise] at lo hi
      split_ifs at lo hi <;> omega
    · right
      let args : List (Term H) := List.replicate width (.idx (d + gap + extra + width + 1))
      have len : args.length = width := List.length_replicate
      have changed (i : Nat) (lo : d ≤ rise base gap i) (hi : rise base gap i < d + width) :
          False := by
        have h := all args len (.idx i)
        rw [shift_idx, shift_idx] at h
        have within : rise base gap i - d < width := by omega
        rw [edit_idx, image, underBinders_eq, ite_eq_right (Nat.not_lt.mpr lo),
            slots, show args = List.replicate width (.idx (d + gap + extra + width + 1)) from rfl, List.getElem?_replicate, ite_eq_left within, Option.getD_some,
            shift_idx, shift_idx, Term.idx.injEq] at h
        unfold rise at *
        split_ifs at * <;> omega
      constructor
      · by_contra tooSoon
        exact changed d (by simp [rise, Nat.lt_of_not_ge tooSoon])
          (by simp [rise, Nat.lt_of_not_ge tooSoon]; omega)
      · by_contra tooLate
        apply changed (d + width - 1 - gap) <;> unfold rise <;> split <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨start, stop⟩) args len t
    · simp [List.length_eq_zero_iff.mp len, empty_edit, Images.lift_id]
    · subst width
      exact inside base gap d extra args t start stop

end Mettapedia.Machines.Places.ShiftOrigin
