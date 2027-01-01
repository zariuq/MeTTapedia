module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearchTrinity

/-!
# Evidence at one position of an ordered search

Read a list of producer clauses by a fold on natural numbers. A run
returns a tuple of the chosen value, its occurrence in this menu, a
successful scan and the remaining run. These are the fields used in
`guarded_search` and `queens_search`. The interpreter on the other
side evaluates named clauses, including signed subtraction.

We work in the set interpretation, where equality at zero steps is
ordinary equality. The intensional inverse laws are proved in Relay.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches.Board.Evidence

open Mettapedia.Languages.MeTTa.Relay ScopedSearch
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open Queens.Natural

def layer (ops : List Offer) (i : Nat) (prior : List Nat) : List Nat :=
  ops.foldr (fun op tail => match op with
    | .current => i :: tail
    | .increment => i.succ :: tail
    | .earlier => prior ++ tail) []

def positive (f : Nat → List Nat → List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => f k.succ (positive f k)

def menu (ops : List Offer) : Nat → List Nat
  | 0 => layer ops 0 []
  | k+1 => positive (layer ops) (k+1)

theorem layer_eq (ops : List Offer) (i : Nat) (prior : List Nat) :
    widen (layer ops i prior) = Offer.layer ops i (widen prior) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [layer, widen, Offer.layer] at ih ⊢ <;> rw [ih]

theorem menu_eq (ops : List Offer) (n : Nat) :
    widen (menu ops n) = Offer.menu ops n := by
  induction n with
  | zero => exact layer_eq ops 0 []
  | succ n ih =>
    cases n with
    | zero => exact layer_eq ops 1 []
    | succ k =>
      change widen (layer ops (k+2) (menu ops (k+1))) = _
      rw [layer_eq, ih, Offer.menu]

/-- The order of the products follows the two nested disjunctions of
the source test, with the negative diagonal rewritten by addition. -/
def Passes (q : Nat) : Nat → List Nat → Type
  | _, [] => PUnit
  | d, r :: tail => ((Apart q r × Apart q (r+d)) × Apart (q+d) r) × Passes q (d+1) tail

def scan (q d : Nat) (xs : List Nat) : Passes q d xs ≃ Clear q d xs := by
  induction xs generalizing d with
  | nil =>
    exact ⟨fun _ => .noRows d, fun _ => PUnit.unit, fun _ => rfl, by intro x; cases x; rfl⟩
  | cons r tail ih =>
    rw [Passes]
    exact {
      toFun := fun ⟨⟨⟨a,b⟩,c⟩,rest⟩ => .pass a b c (ih (d+1) rest)
      invFun := fun | .pass a b c rest => ⟨⟨⟨a,b⟩,c⟩, (ih (d+1)).symm rest⟩
      left_inv := by
        rintro ⟨⟨⟨a,b⟩,c⟩,rest⟩
        simp
      right_inv := by
        intro h
        cases h
        simp }

/-- A guarded state update. The occurrence family is a parameter so the
same choice can have several distinct witnesses. -/
def Runs {A S : Type} (offer : A → Type) (guard : A → S → Type)
    (push : A → S → S) : Nat → S → S → Type
  | 0, x, y => PLift (x = y)
  | k+1, x, y => Σ a, offer a × guard a x × Runs offer guard push k (push a x) y

noncomputable section

abbrev Run (D : PresentedType Nat) (cs : List Nat) :=
  Runs (fun q => Occurs D q cs) (fun q => Passes q 1) List.cons

def evidence (D : PresentedType Nat) (cs : List Nat) (k : Nat) (xs ys : List Nat) :
    Run D cs k xs ys ≃ Route D cs k xs ys := by
  induction k generalizing xs with
  | zero =>
    exact {
      toFun := by rintro ⟨h⟩; cases h; exact .finish
      invFun := by intro r; cases r; exact ⟨rfl⟩
      left_inv := by rintro ⟨h⟩; cases h; rfl
      right_inv := by intro r; cases r; rfl }
  | succ k ih =>
    unfold Run
    rw [Runs]
    exact {
      toFun := fun ⟨q,slot,ok,rest⟩ => .put slot (scan q 1 xs ok) (ih (q::xs) rest)
      invFun := fun
        | .put (q := q) slot ok rest =>
          ⟨q,slot,(scan q 1 xs).symm ok,(ih (q::xs)).symm rest⟩
      left_inv := by
        rintro ⟨q,slot,ok,rest⟩
        simp
      right_inv := by
        intro r
        cases r with
        | @put _ q _ _ slot ok rest =>
          change Route.put slot (scan q 1 xs ((scan q 1 xs).symm ok))
            (ih (q::xs) ((ih (q::xs)).symm rest)) = _
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }

open MaterialOccurrence (Position)

variable (D : PresentedType Nat) (ops : List Offer) (order : Order) (cut : Methods List)
  (n k : Nat) (xs ys : List Nat)

abbrev positions :=
  Position (widen ys) (answers ops .letForm "q" order cut n k (widen xs))

abbrev offered := menu (order.arrange ops) n

theorem ordered :
    answers ops .letForm "q" order cut n k (widen xs) =
      Queens.stream (widen (offered ops order n)) k (widen xs) := by
  rw [execute _ _ _ (by decide) (by decide) (by decide), Queens.Source.answers_eq,
    Queens.Source.offers, offered, menu_eq]

def address :
    positions ops order cut n k xs ys ≃
      Position (widen ys) (Queens.stream (widen (offered ops order n)) k (widen xs)) :=
  Equiv.subtypeEquivRight fun i => by rw [ordered]

/-- Every occurrence, including a repeated answer, corresponds to exactly
one nested tuple from the natural-number interpretation of the program. -/
def runs :
    positions ops order cut n k xs ys ≃ Run D (offered ops order n) k xs ys :=
  (address ops order cut n k xs ys).trans ((Queens.atOutput _ _ _ _).trans
    ((routes D _ _ _ _).symm.trans (evidence D _ _ _ _).symm))

theorem same_choices (i : positions ops order cut n k xs ys) :
    (evidence D _ _ _ _ (runs D ops order cut n k xs ys i)).choices =
      (Queens.atOutput _ _ _ _ (address ops order cut n k xs ys i)).choices := by
  simp only [runs, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact reflects_choices D _

/-- The selected column and its rank among equal offers at each step. -/
def labels (i : positions ops order cut n k xs ys) :=
  (evidence D _ _ _ _ (runs D ops order cut n k xs ys i)).labels

theorem distinguished :
    Function.Injective (labels D ops order cut n k xs ys) :=
  fun _ _ h => (runs D ops order cut n k xs ys).injective
    ((evidence D _ _ _ _).injective (labels_injective h))

/-- After arbitrary edits to the producer clauses, a delivered answer
can keep this evidence precisely when each chosen copy still exists.
The new output position can then be determined uniquely. -/
theorem reuse_iff (E : PresentedType Nat) (new : List Offer) (after : Order)
    (other : Methods List) (i : positions ops order cut n k xs ys) :
    (∃! j : positions new after other n k xs ys,
      labels E new after other n k xs ys j = labels D ops order cut n k xs ys i) ↔
      ∀ p ∈ labels D ops order cut n k xs ys i, p.2 < (offered new after n).count p.1 := by
  let old := evidence D _ _ _ _ (runs D ops order cut n k xs ys i)
  rw [show labels D ops order cut n k xs ys i = old.labels from rfl, ← transfer_iff E]
  constructor
  · rintro ⟨j,h,_⟩
    exact ⟨evidence E _ _ _ _ (runs E new after other n k xs ys j),h⟩
  · rintro ⟨r,h⟩
    let j := (runs E new after other n k xs ys).symm ((evidence E _ _ _ _).symm r)
    have match_j : labels E new after other n k xs ys j = old.labels := by
      simp only [labels, j, Equiv.apply_symm_apply, h]
    exact ⟨j,match_j,fun m hm => distinguished _ _ _ _ _ _ _ _ (hm.trans match_j.symm)⟩

/-- Deleting a duplicate retains the first witness for the same answer.
The second witness has no destination, even though its board survives. -/
theorem deletion :
    let twice := [Offer.current, Offer.current, Offer.earlier]
    let once := [Offer.current, Offer.earlier]
    Nonempty (positions once .written cut 1 1 [] [1]) ∧
    ∃ i : positions twice .written cut 1 1 [] [1],
      ¬ ∃ j : positions once .written cut 1 1 [] [1],
        labels D once .written cut 1 1 [] [1] j = labels D twice .written cut 1 1 [] [1] i := by
  intro twice once
  let f (ops : List Offer) := (runs D ops .written cut 1 1 [] [1]).trans (evidence D _ _ _ _)
  let select (ops : List Offer) (i : Fin ((offered ops .written 1).count 1)) :
      Route D (offered ops .written 1) 1 [] [1] :=
    .put ((occurrenceRank D 1 _).symm i) (.noRows 1) .finish
  let lost := (f twice).symm (select twice ⟨1,by decide⟩)
  refine ⟨⟨(f once).symm (select once ⟨0,by decide⟩)⟩, lost, ?_⟩
  rintro ⟨j,h⟩
  have bound := rank_bound (f once j)
  change (f once j).labels = (f twice lost).labels at h
  rw [h] at bound
  simp only [lost, Equiv.apply_symm_apply, select, Route.labels, List.forall_mem_cons] at bound
  exact (by decide : ¬ 1 < (offered once .written 1).count 1) bound.1

end

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedSearches.Board.Evidence
