module

public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.GSLT.Control.ComparisonRankTransport

/-! # Reindexing the facts of an authored comparison

Changing a rank keeps the row in its original table position. It therefore
keeps the first matching body. The presentation's generated conversions are
insensitive to the rank. The comparison strategy also preserves its exact
question sequence when its choices between distinct waiting heads agree.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationComparison.Theory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.Comparison

def mapRanks (S : Theory) (f : Nat → Nat) : Theory :=
  {S with atoms := fun rel => (S.atoms rel).map fun (i,xs) => (f i,xs)}

private theorem first_map {α β γ : Type} (xs : List α) (g : α → Option β) (f : β → γ) :
    (xs.findSome? g).map f = xs.findSome? (fun x => (g x).map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases val : g x <;> simp [val,ih]

private theorem table_ranks (xs : List (Nat × List Pattern)) (key : List Pattern) (f : Nat → Nat) :
    (xs.map (fun p => (f p.1,p.2))).findSome? (entry? key) =
        (xs.findSome? (entry? key)).map (fun p => (f p.1,p.2)) := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨i,fields⟩ := row
    by_cases same : fields.dropLast = key <;> cases last : fields.getLast? <;>
      simp [entry?,same,last] at ih ⊢ <;> exact ih

theorem waiting_mapRanks (S : Theory) (f : Nat → Nat) (t : Pattern) :
    (S.mapRanks f).waiting t = (S.waiting t).map fun p => (f p.1,p.2) := by
  cases t <;> try rfl
  rename_i h xs
  simp only [waiting,mapRanks]
  rw [first_map]
  apply congrArg ((S.extension.rewrites.filterMap table?).findSome? ·)
  funext r
  by_cases same : r.1 = h <;> simp [same,table_ranks]

private theorem offer_ranks (S : Theory) (f : Nat → Nat) (t : Pattern) (w : Control.LocalStrategy.Word) :
    (S.mapRanks f).offer t w = S.offer t w := by
  induction w with
  | nil => rfl
  | cons instruction rest ih =>
    cases instruction with
    | root =>
      simp only [offer,mapRanks] at ih ⊢
      split <;> first | rfl | exact ih
    | field _ mode_ => cases mode_ <;> rfl
    | _ => rfl

private theorem back_ranks (S : Theory) (f : Nat → Nat) (t : Pattern) (fs : List (Frame Pattern Key)) :
    (S.mapRanks f).back t fs = S.back t fs := by
  induction fs generalizing t with
  | nil => cases t <;> rfl
  | cons frame fs ih =>
    simp only [back,offer_ranks,ih]
    rfl

theorem language_mapRanks (S : Theory) (f : Nat → Nat) :
    (S.mapRanks f).language = S.language.rerank (fun _ => f) := by
  change Language.mk _ _ _ _ _ = Language.mk _ _ _ _ _
  congr 1
  · funext t fs
    change (S.mapRanks f).move t fs = S.move t fs
    simp only [move,offer_ranks,back_ranks]; rfl
  · exact funext (waiting_mapRanks S f)

theorem order_iff (S : Theory) (f : Nat → Nat) :
    (∀ q, (S.mapRanks f).language.next q = S.language.next q) ↔ S.language.OrderAgreement (fun _ => f) := by
  rw [language_mapRanks,Language.next_rerank_iff]

theorem strictlyMonotone_agrees (S : Theory) (f : Nat → Nat) (ordered : StrictMono f) :
    S.language.OrderAgreement (fun _ => f) := by
  intro _ _ i _ j _ _ _ _
  change S.first.yields (f i) (f j) = S.first.yields i j
  cases S.first <;> simp [First.yields,ordered.lt_iff_lt]

theorem budget_mapRanks (S : Theory) (f : Nat → Nat) (agree : S.language.OrderAgreement (fun _ => f))
    (fuel : Nat) (a b : Pattern) : (S.mapRanks f).language.answer fuel a b = S.language.answer fuel a b := by
  rw [language_mapRanks,Language.budget_rerank agree]

private theorem within_transfer {S U : Theory} (program : S.program = U.program) (ext : S.extension = U.extension)
    (tables : ∀ rel n xs, (n,xs) ∈ S.atoms rel → ∃ j, (j,xs) ∈ U.atoms rel)
    {n a b} (d : S.Within n a b) : U.Within n a b := by
  induction d with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | more le _ ih => exact .more le ih
  | rewrite valid => exact .rewrite (program ▸ valid)
  | equation bindings included free => exact .equation bindings (ext ▸ included) free
  | argument xs ys _ ih => exact .argument xs ys ih
  | body x _ ih => exact .body x ih
  | table included rule held => exact .table (ext ▸ included) rule (tables _ _ _ held).choose_spec

/-- The presentation admits the same conversions with the same bound on
source rule instances under arbitrary changes of declaration rank. -/
theorem within_mapRanks (S : Theory) (f : Nat → Nat) (n) (a b : Pattern) :
    (S.mapRanks f).Within n a b ↔ S.Within n a b := by
  constructor
  · apply within_transfer (S := S.mapRanks f) (U := S) rfl rfl
    intro rel i xs mem
    obtain ⟨⟨j,ys⟩,inside,equal⟩ := List.mem_map.mp mem
    obtain ⟨_,rfl⟩ := Prod.mk.inj equal
    exact ⟨j,inside⟩
  · apply within_transfer (S := S) (U := S.mapRanks f) rfl rfl
    intro rel i xs mem
    exact ⟨f i,List.mem_map_of_mem (f := fun p : Nat × List Pattern => (f p.1,p.2)) mem⟩

end Mettapedia.GSLT.Compilation.EvaluationComparison.Theory
