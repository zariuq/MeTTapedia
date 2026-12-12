module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreLifting

/-!
# Ground set edits as membership changes

Consumes at most the entry presence of an atom. Making a copy cannot restore
that allowance within a firing. After checking the whole edit, unchanged
memberships may be discarded, including a valid take followed by a remake.
The result is the ground (identity-transport) case of `SetStore.update`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.PresenceDelta

inductive Edit where
  | take
  | make
  deriving DecidableEq

/-- Per-atom scan. The first flag is unspent *entry* presence; the second
records whether any make has been seen. The two flags never replenish one another. -/
def scan : Bool → Bool → List Edit → Option Bool
  | available, made, [] => some (available || made)
  | false, _, .take :: _ => none
  | true, made, .take :: rest => scan false made rest
  | available, _, .make :: rest => scan available true rest

def takeCount : List Edit → Nat
  | [] => 0
  | .take :: rest => (takeCount rest).succ
  | .make :: rest => takeCount rest

def madeAny : List Edit → Bool
  | [] => false
  | .take :: rest => madeAny rest
  | .make :: _ => true

/-- The result depends on the number of takes and the presence of a make,
not the order in which the grouped edit is traversed. -/
theorem scan_eq (available made : Bool) (edits : List Edit) :
    scan available made edits =
      if takeCount edits ≤ (if available then 1 else 0) then
        some ((available && takeCount edits == 0) || (made || madeAny edits))
      else none := by
  induction edits generalizing available made with
  | nil => cases available <;> simp [scan, takeCount, madeAny]
  | cons edit rest ih =>
    cases edit
    · cases available with
      | false => simp [scan, takeCount]
      | true =>
        rw [scan, ih]
        simp [takeCount, madeAny]
    · rw [scan, ih]
      simp [takeCount, madeAny]

theorem takeCount_pos_iff (edits : List Edit) : 0 < takeCount edits ↔ Edit.take ∈ edits := by
  induction edits with
  | nil => simp [takeCount]
  | cons edit rest ih => cases edit <;> simp [takeCount, ih]

theorem madeAny_iff (edits : List Edit) : madeAny edits = true ↔ Edit.make ∈ edits := by
  induction edits with
  | nil => simp [madeAny]
  | cons edit rest ih => cases edit <;> simp [madeAny, ih]

theorem scan_perm {left right : List Edit} (order : left.Perm right)
    (available made : Bool) : scan available made left = scan available made right := by
  have takes : takeCount left = takeCount right := by
    induction order with
    | nil => rfl
    | cons edit _ ih => cases edit <;> simp [takeCount, ih]
    | swap first second _ => cases first <;> cases second <;> rfl
    | trans _ _ left right => exact left.trans right
  have makes : madeAny left = madeAny right := Bool.eq_iff_iff.mpr (by
    rw [madeAny_iff, madeAny_iff]
    exact order.mem_iff)
  rw [scan_eq, scan_eq, takes, makes]

section Ground

variable {Atom : Type*} [DecidableEq Atom]

def select (edits : List (Atom × Edit)) (atom : Atom) : List Edit :=
  (edits.filter fun entry => entry.1 == atom).map Prod.snd

def support (edits : List (Atom × Edit)) (edit : Edit) : Finset Atom :=
  (edits.filterMap fun (atom, kind) => if kind = edit then some atom else none).toFinset

theorem mem_select {edits : List (Atom × Edit)} {atom : Atom} {edit : Edit} :
    edit ∈ select edits atom ↔ (atom, edit) ∈ edits := by
  simp [select, List.mem_map, List.mem_filter]

theorem mem_support {edits : List (Atom × Edit)} {atom : Atom} {edit : Edit} :
    atom ∈ support edits edit ↔ (atom, edit) ∈ edits := by
  simp only [support, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, k⟩, h, found⟩
    split at found <;> simp_all
  · intro h
    exact ⟨(atom, edit), h, by simp⟩

def after (entry : Finset Atom) (edits : List (Atom × Edit)) : Finset Atom :=
  update id entry (support edits .take) (support edits .make)

theorem scan_membership (entry : Finset Atom) (edits : List (Atom × Edit)) (atom : Atom) :
    scan (decide (atom ∈ entry)) false (select edits atom) =
      if takeCount (select edits atom) ≤ (if atom ∈ entry then 1 else 0) then
        some (decide (atom ∈ after entry edits))
      else none := by
  rw [scan_eq]
  simp only [decide_eq_true_eq, Bool.false_or]
  congr 1
  congr 1
  have zero : takeCount (select edits atom) = 0 ↔ (atom, Edit.take) ∉ edits := by
    rw [← mem_select, ← takeCount_pos_iff]
    omega
  have made : madeAny (select edits atom) = decide ((atom, Edit.make) ∈ edits) := by
    apply Bool.eq_iff_iff.mpr
    rw [madeAny_iff, mem_select, decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  simp [after, update, mem_support, zero, made]

def touched (edits : List (Atom × Edit)) : Finset Atom :=
  (edits.map Prod.fst).toFinset

def flips (entry : Finset Atom) (edits : List (Atom × Edit)) : Finset Atom :=
  (touched edits).filter fun a =>
    scan (decide (a ∈ entry)) false (select edits a) = some (!(decide (a ∈ entry)))

/-- Once every selected group passes its entry-presence check, the emitted
keys are precisely the changes to the store. No untouched key can flip. -/
theorem flips_eq (entry : Finset Atom) (edits : List (Atom × Edit))
    (checked : ∀ atom ∈ touched edits,
      scan (decide (atom ∈ entry)) false (select edits atom) ≠ none) :
    flips entry edits = (entry \ after entry edits) ∪ (after entry edits \ entry) := by
  ext atom
  by_cases hit : atom ∈ touched edits
  · have used := checked atom hit
    rw [scan_membership] at used
    have allowed : takeCount (select edits atom) ≤ (if atom ∈ entry then 1 else 0) := by
      by_contra h
      simp [h] at used
    simp only [flips, Finset.mem_filter, hit, true_and, scan_membership, ite_eq_left allowed]
    by_cases inEntry : atom ∈ entry <;> by_cases inAfter : atom ∈ after entry edits <;>
      simp [inEntry, inAfter]
  · have untouched (edit : Edit) : (atom, edit) ∉ edits := fun member =>
      hit (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(atom, edit), member, rfl⟩))
    have unchanged : atom ∈ after entry edits ↔ atom ∈ entry := by
      simp [after, update, mem_support, untouched]
    simp [flips, hit, unchanged]

/-- The successor is unchanged exactly when the sparse set of flips is empty. -/
theorem flips_empty_iff (entry : Finset Atom) (edits : List (Atom × Edit)) :
    ((entry \ after entry edits) ∪ (after entry edits \ entry)) = ∅ ↔ after entry edits = entry := by
  constructor
  · intro empty
    apply Finset.ext
    intro atom
    rw [Finset.eq_empty_iff_forall_notMem] at empty
    specialize empty atom
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or] at empty
    exact ⟨fun h => not_not.mp fun missing => empty.2 ⟨h, missing⟩,
      fun h => not_not.mp fun missing => empty.1 ⟨h, missing⟩⟩
  · rintro same
    simp [same]

theorem scan_stutters_iff (entry : Finset Atom) (edits : List (Atom × Edit))
    (checked : ∀ atom ∈ touched edits,
      scan (decide (atom ∈ entry)) false (select edits atom) ≠ none) :
    flips entry edits = ∅ ↔ after entry edits = entry := by
  rw [flips_eq entry edits checked, flips_empty_iff]

end Ground

section OperationalStuttering

open Mettapedia.Logic.LP (LPSignature Term)

variable {signature : LPSignature} [DecidableEq signature.vars]
  [DecidableEq signature.constants] [DecidableEq signature.functionSymbols]

/-- In the ground store, checking for zero membership flips is the
stuttering test of the existing step, which compares states up to renaming. -/
theorem scan_stutters_up_to_renaming (entry : Finset (Term signature))
    (edits : List (Term signature × Edit)) (ground : SetStoreSyntax.GroundRows entry)
    (checked : ∀ atom ∈ touched edits,
      scan (decide (atom ∈ entry)) false (select edits atom) ≠ none) :
    flips entry edits = ∅ ↔ SameRows entry (after entry edits) := by
  rw [scan_stutters_iff entry edits checked]
  constructor
  · intro same
    rw [same]
    exact sameRows_refl entry
  · exact SetStoreSyntax.sameRows_ground_eq ground

end OperationalStuttering

example : scan true false [.make, .take, .make] = some true := rfl

example : scan true false [.make, .take, .make, .take] = none := rfl

example : scan false false [.make, .take] = none := rfl

example : scan true false [.take] = some false := rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.PresenceDelta
