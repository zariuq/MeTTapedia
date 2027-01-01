module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Dispatch
public import Mathlib.Data.Finset.Card

/-!
# Consecutive labels in discovery order

The first occurrence of a destination adds a new name in front.
The numerical label counts from the end. Repeated references cost
no new label and later discoveries keep all old labels valid.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

section Labels

variable {α : Type} [DecidableEq α]

def includeName (book : List α) (p : α) :=
  if p ∈ book then book else p :: book

def catalog (refs : List α) (book : List α := []) :=
  refs.foldl includeName book

theorem included {p q : α} {book : List α} :
    p ∈ includeName book q ↔ p = q ∨ p ∈ book := by
  by_cases seen : q ∈ book
  · rw [includeName,ite_eq_left seen]
    exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ seen) id⟩
  · simp [includeName,seen]

theorem catalog_mem {p : α} {refs book : List α} :
    p ∈ catalog refs book ↔ p ∈ refs ∨ p ∈ book := by
  induction refs generalizing book with
  | nil => simp [catalog]
  | cons q qs ih =>
    change p ∈ catalog qs (includeName book q) ↔ _
    rw [ih,included,List.mem_cons]
    exact ⟨fun h => h.elim (fun e => .inl (.inr e)) (Or.imp_left Or.inl),
      fun h => h.elim (fun e => e.elim (fun eq => .inr (.inl eq)) Or.inl)
        (fun e => .inr (.inr e))⟩

theorem catalog_distinct (refs : List α) {book : List α} (ok : book.Nodup) :
    (catalog refs book).Nodup := by
  induction refs generalizing book with
  | nil => exact ok
  | cons q qs ih =>
    apply ih
    rw [includeName]
    split
    · exact ok
    · exact List.nodup_cons.mpr ⟨by assumption,ok⟩

theorem first_label {book : List α} {p : α} (new : p ∉ book) :
    suffixLabel (includeName book p) p = book.length + 1 := by
  simp [suffixLabel,includeName,new]

theorem keep_label {book : List α} {p : α} (old : p ∈ book) (refs : List α) :
    suffixLabel (catalog refs book) p = suffixLabel book p := by
  induction refs generalizing book with
  | nil => rfl
  | cons q qs ih =>
    change suffixLabel (catalog qs (includeName book q)) p = _
    rw [ih (included.mpr (.inr old)),includeName]
    split
    · rfl
    · rename_i fresh
      have diff : p ≠ q := by rintro rfl; contradiction
      simp [suffixLabel,Ne.symm diff]

theorem catalog_count (refs : List α) :
    (catalog refs).length = refs.toFinset.card := by
  have same : (catalog refs).toFinset = refs.toFinset := by
    ext p
    simp [catalog_mem]
  rw [← same,List.toFinset_card_of_nodup (catalog_distinct refs (List.nodup_nil))]


end Labels

theorem catalog_safe {m : Nat} {f : FunctionBody m} {refs : List Path}
    (room : refs.toFinset.card < 2^64) :
    Admitted (.named (catalog refs)) f ↔ ∀ p, p.reverse ∈ sites f → p ∈ refs := by
  rw [named_iff (by rwa [catalog_count])]
  simp [catalog_mem]

theorem from_sites {m : Nat} {f : FunctionBody m} (room : (sites f).length < 2^64) :
    Admitted (.named (catalog ((sites f).map List.reverse))) f := by
  have bounded : ((sites f).map List.reverse).toFinset.card < 2^64 :=
    lt_of_le_of_lt (List.toFinset_card_le _) (by simpa using room)
  apply (catalog_safe bounded).mpr
  intro p h
  exact List.mem_map.mpr ⟨p.reverse,h,List.reverse_reverse p⟩

theorem repeated :
    let a := List.replicate 70 false
    let book := catalog [a,[true],a]
    book.length = 2 ∧ suffixLabel book a = 1 ∧ suffixLabel book [true] = 2 ∧
      suffixLabel book [false] = 0 := by decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
