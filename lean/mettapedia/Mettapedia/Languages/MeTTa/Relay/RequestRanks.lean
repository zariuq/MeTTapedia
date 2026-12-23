module

public import Mettapedia.Languages.MeTTa.Relay.RequestPrefixes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedRowPartitions
public import Mathlib.Data.List.Perm.Subperm

/-!
# Moving a saved response when the menu changes

Rank the witness among equal replies, using the existing partition
of indexed rows. Transport by this rank preserves distinctions
between duplicate replies. Remembering only the reply does not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RequestPaths.Rank

open Mettapedia.GSLT.Compilation.Correctness
open RowPartitions (indexed lookup lookup_iff project)
open MaterialOccurrence (Position)

section Positions
variable {U : Type} [DecidableEq U]

theorem size (x : U) (xs : List U) : (indexed id x xs).length = xs.count x := by
  rw [← List.length_map (f := Prod.fst), project,List.count_eq_length_filter]
  unfold RowPartitions.select
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  exact Bool.eq_iff_iff.mpr (by simp)

def number (x : U) (xs : List U) (i : Position x xs) : Fin (xs.count x) :=
  ⟨(RowPartitions.select id x (xs.take i.val)).length,by
    rw [← size]
    exact (List.getElem?_eq_some_iff.mp
      ((lookup_iff id x xs _ i.val x).mpr ⟨i.property,rfl,rfl⟩)).choose⟩

theorem number_at (x : U) (xs : List U) (i : Position x xs) :
    lookup id x xs (number x xs i).val = some (x,i.val) :=
  (lookup_iff ..).mpr ⟨i.property,rfl,rfl⟩

def row (x : U) (xs : List U) (k : Fin (xs.count x)) : U × Nat :=
  (indexed id x xs)[k.val]'(by rw [size]; exact k.isLt)

theorem read_row (x : U) (xs : List U) (k : Fin (xs.count x)) :
    lookup id x xs k.val = some (row x xs k) :=
  List.getElem?_eq_getElem (by rw [size]; exact k.isLt)

def locate (x : U) (xs : List U) (k : Fin (xs.count x)) : Position x xs :=
  ⟨(row x xs k).2,by
    obtain ⟨a,b,_⟩ := (lookup_iff id x xs k.val (row x xs k).2 (row x xs k).1).mp
      (read_row x xs k)
    exact a.trans (congrArg some b)⟩

def rank (x : U) (xs : List U) : Position x xs ≃ Fin (xs.count x) where
  toFun := number x xs
  invFun := locate x xs
  left_inv i := by
    have same := Option.some.inj ((read_row x xs (number x xs i)).symm.trans (number_at x xs i))
    exact Subtype.ext (congrArg Prod.snd same)
  right_inv k := by
    obtain ⟨_,_,n⟩ := (lookup_iff id x xs k.val (row x xs k).2 (row x xs k).1).mp
      (read_row x xs k)
    exact Fin.ext n

theorem all_distinct (x : U) (xs ys : List U) :
    Nonempty (Position x xs ↪ Position x ys) ↔ xs.count x ≤ ys.count x := by
  constructor
  · rintro ⟨f⟩
    let h := (rank x xs).symm.toEmbedding.trans (f.trans (rank x ys).toEmbedding)
    simpa using Fintype.card_le_of_injective h h.injective
  · intro le
    exact ⟨(rank x xs).toEmbedding.trans
      ((Fin.castLEEmb le).trans (rank x ys).symm.toEmbedding)⟩

end Positions

variable {Q A : Type} {R : Q → Type} (old fresh : Menu R) [∀ q, DecidableEq (R q)]

def move (q : Q) (r : R q) (e : Listed old q r) : Option (Listed fresh q r) :=
  let n := (rank r (old q) e).val
  if h : n < (fresh q).count r then some ((rank r (fresh q)).symm ⟨n,h⟩) else none

theorem move_iff (q : Q) (r : R q) (e : Listed old q r) (y : Listed fresh q r) :
    move old fresh q r e = some y ↔
      (rank r (old q) e).val = (rank r (fresh q) y).val := by
  dsimp only [move,Listed] at *
  split
  · constructor
    · intro h
      have eq := congrArg (rank r (fresh q)) (Option.some.inj h)
      exact congrArg Fin.val (((rank r (fresh q)).apply_symm_apply _).symm.trans eq)
    · intro h
      exact congrArg some ((rank r (fresh q)).symm_apply_eq.mpr (Fin.ext h))
  · rename_i h
    exact iff_of_false (by simp) (fun eq => h (eq.symm ▸ (rank r (fresh q) y).isLt))

theorem injective (q : Q) (r : R q) {e f : Listed old q r} {y : Listed fresh q r}
    (a : move old fresh q r e = some y) (b : move old fresh q r f = some y) : e = f :=
  (rank r (old q)).injective
    (Fin.ext (((move_iff ..).mp a).trans ((move_iff ..).mp b).symm))

theorem possible :
    (∀ q r, Nonempty (Listed old q r ↪ Listed fresh q r)) ↔
      ∀ q, (old q).Subperm (fresh q) := by
  simp only [Listed,all_distinct,List.subperm_ext_iff]
  constructor
  · exact fun h q r _ => h q r
  · intro h q r
    by_cases hr : r ∈ old q
    · exact h q r hr
    · have h0 := Nat.eq_zero_of_not_pos (mt List.count_pos_iff.mp hr)
      rw [h0]; exact Nat.zero_le _

theorem enough :
    (∀ q r e, (move old fresh q r e).isSome) ↔
      ∀ q, (old q).Subperm (fresh q) := by
  constructor
  · intro h
    apply (possible old fresh).mp
    intro q r
    let pick (e : Listed old q r) := (move old fresh q r e).get (h q r e)
    have hit (e : Listed old q r) : move old fresh q r e = some (pick e) :=
      (Option.some_get _).symm
    refine ⟨pick,?_⟩
    intro x y eq
    exact injective old fresh q r ((hit x).trans (congrArg some eq)) (hit y)
  · intro ok q r i
    have le := (List.subperm_ext_iff.mp (ok q)) r (List.mem_of_getElem? i.property)
    have inside := lt_of_lt_of_le (rank r (old q) i).isLt le
    exact Option.isSome_iff_exists.mpr
      ⟨(rank r (fresh q)).symm ⟨_,inside⟩,(move_iff ..).mpr
        (congrArg Fin.val ((rank r (fresh q)).apply_symm_apply ⟨_,inside⟩)).symm⟩

theorem all_prefixes [DecidableEq Q] :
    (∀ (p s : Handler.Program Q R A) (xs : Prefix.Tape (Listed old)),
      Prefix.cut (Listed old) p xs = some s →
        ∃ ys, xs.mapM (Prefix.translate (Listed old) (move old fresh)) = some ys ∧
          Prefix.cut (Listed fresh) p ys = some s) ↔
      ∀ q r, Nonempty (Listed old q r ↪ Listed fresh q r) := by
  rw [Prefix.handoff_iff,enough,possible]

/-- Endpoint agreement cannot remove the obligation to traverse
the intermediate inventory. A later addition can restore a rank
that did not have a holder at the middle stage. -/
theorem through (mid : Menu R) (q : Q) (r : R q)
    (e : Listed old q r) (y : Listed fresh q r) :
    (move old mid q r e).bind (move mid fresh q r) = some y ↔
      move old fresh q r e = some y ∧
        (rank r (old q) e).val < (mid q).count r := by
  rw [Option.bind_eq_some_iff,move_iff]
  constructor
  · rintro ⟨z,a,b⟩
    rw [move_iff] at a b
    exact ⟨a.trans b,lt_of_eq_of_lt a (rank r (mid q) z).isLt⟩
  · rintro ⟨h,i⟩
    let j := (rank r (mid q)).symm ⟨_,i⟩
    have eq : (rank r (old q) e).val = (rank r (mid q) j).val :=
      (congrArg Fin.val ((rank r (mid q)).apply_symm_apply ⟨_,i⟩)).symm
    exact ⟨j,(move_iff ..).mpr eq,(move_iff ..).mpr (eq.symm.trans h)⟩

omit [∀ q, DecidableEq (R q)] in
theorem admits (q : Q) (r : R q) :
    Nonempty (Listed old q r) ↔ r ∈ old q := by
  exact ⟨fun ⟨e⟩ => List.mem_of_getElem? e.property,fun h => by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
    exact ⟨⟨i,hi⟩⟩⟩

omit [∀ q, DecidableEq (R q)] in
theorem replies :
    (∀ q r, Nonempty (Listed old q r) → Nonempty (Listed fresh q r)) ↔
      ∀ q, old q ⊆ fresh q := by
  simp only [admits]
  exact ⟨fun h q _ => h q _,fun h q _ => @h q _⟩

namespace Controls

open Prefix.Controls (firstMenu changed)

def short : Menu (Q := Bool) (fun _ => Bool) := fun _ => [false,true]

def last : Listed firstMenu true true := ⟨2,rfl⟩

theorem independence :
    Prefix.byPosition firstMenu changed true true last = none ∧
    move firstMenu changed true true last = some ⟨1,rfl⟩ ∧
    (∀ q, firstMenu q ⊆ short q) ∧
    ¬ Nonempty (Listed firstMenu true true ↪ Listed short true true) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro q b _
    simp [short]
  · rw [Listed,Listed,all_distinct]
    decide

theorem missing_middle :
    move firstMenu firstMenu true true last = some last ∧
    (move firstMenu short true true last).bind (move short firstMenu true true) = none := by
  exact ⟨rfl,rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.Relay.RequestPaths.Rank
