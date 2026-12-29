module

public import Mathlib.Tactic

/-!
# A space file's general terms: nested fields and a fact's variables

A file fact may hold nested terms and variables.  A variable's name means
nothing outside its fact; what the fact says is which of its places hold
the same variable.  The file therefore writes each variable as a slot
number, numbered by first occurrence in the fact, and reading the fact back
makes one fresh variable per slot.

This file proves, over terms of symbols, variables and applications:
* `decode_encode`: reading an encoded fact back gives the fact with its
  variables renamed by `rename`, an injective renaming; so the fact is
  recovered up to the renaming of its variables;
* `shared_reads_back_shared`: two places of a fact hold the same variable
  exactly when the read-back fact's places do;
* `encode_alpha_invariant`: two facts that differ only by an injective
  renaming of their variables are written as the same record, so a file
  holds a fact once whatever its variables were called.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SpaceFileTerms

/-- Terms: symbols, variables (by name), and binary applications (an
expression's argument list is a chain of them). -/
inductive Tm
  | sym (s : Nat)
  | var (x : Nat)
  | app (f : Tm) (a : Tm)
  deriving DecidableEq

/-- The order in which the prefix reader encounters variable tokens. -/
@[simp] def visits : Tm → List Nat
  | .sym _ => []
  | .var x => [x]
  | .app f a => visits f ++ visits a

/-- Slot numbers are assigned at first occurrence. List.dedup keeps
the last occurrence, hence the two reversals. -/
def firsts (xs : List Nat) := xs.reverse.dedup.reverse

theorem mem_firsts {x : Nat} {xs : List Nat} : x ∈ firsts xs ↔ x ∈ xs := by
  simp [firsts]

theorem firsts_snoc (xs : List Nat) (x : Nat) :
    firsts (xs ++ [x]) = if x ∈ xs then firsts xs else firsts xs ++ [x] := by
  by_cases seen : x ∈ xs <;> simp [firsts, seen]

theorem firsts_prefix (xs ys : List Nat) : firsts xs <+: firsts (xs ++ ys) := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [← List.append_assoc,firsts_snoc]
    split
    · exact ih
    · exact ih.trans (List.prefix_append _ _)

/-- The variables of a term in order of first occurrence, each once. -/
def varsOf (t : Tm) : List Nat := firsts (visits t)

theorem varsOf_distinct (t : Tm) : (varsOf t).Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

theorem mem_varsOf (x : Nat) (t : Tm) : x ∈ varsOf t ↔ x ∈ visits t :=
  mem_firsts

/-- Renaming the variables of a term. -/
def rename (r : Nat → Nat) : Tm → Tm
  | .sym s => .sym s
  | .var x => .var (r x)
  | .app f a => .app (rename r f) (rename r a)

/-- A slot table: the variables in slot order. -/
abbrev Slots := List Nat

/-- Writing a term against a slot table: each variable becomes its slot. -/
def encodeWith (slots : Slots) : Tm → Tm
  | .sym s => .sym s
  | .var x => .var (slots.idxOf x)
  | .app f a => .app (encodeWith slots f) (encodeWith slots a)

/-- A fact's record: its term with each variable replaced by its slot,
slots numbered by first occurrence. -/
def encode (t : Tm) : Tm := encodeWith (varsOf t) t

/-- The renaming encoding performs on a term's variables. -/
def slotOf (t : Tm) (x : Nat) : Nat := (varsOf t).idxOf x

theorem encodeWith_eq_rename (slots : Slots) (t : Tm) :
    encodeWith slots t = rename (fun x => slots.idxOf x) t := by
  induction t with
  | sym s => rfl
  | var x => rfl
  | app f a ihf iha => simp [encodeWith, rename, ihf, iha]

/-- Reading back: the record is the fact under the slot renaming. -/
theorem decode_encode (t : Tm) : encode t = rename (slotOf t) t := by
  unfold encode slotOf
  exact encodeWith_eq_rename _ t

/-- The slot renaming is injective on the term's variables, so two places
hold the same variable exactly when they hold the same slot. -/
theorem shared_reads_back_shared (t : Tm) (x y : Nat) (hx : x ∈ varsOf t) :
    slotOf t x = slotOf t y ↔ x = y := by
  unfold slotOf
  exact List.idxOf_inj hx

theorem rename_rename (f g : Nat → Nat) (t : Tm) :
    rename f (rename g t) = rename (f ∘ g) t := by
  induction t with
  | sym s => rfl
  | var x => rfl
  | app a b iha ihb => simp [rename, iha, ihb]

theorem rename_congr (f g : Nat → Nat) (t : Tm) (h : ∀ x ∈ varsOf t, f x = g x) :
    rename f t = rename g t := by
  induction t with
  | sym s => rfl
  | var x => simp [rename, h x (by simp [mem_varsOf])]
  | app a b iha ihb =>
      simp only [mem_varsOf, visits, List.mem_append] at h
      rw [rename,rename,iha (fun x hx => h x (.inl ((mem_varsOf x a).mp hx))),
        ihb (fun x hx => h x (.inr ((mem_varsOf x b).mp hx)))]

theorem visits_rename (r : Nat → Nat) (t : Tm) :
    visits (rename r t) = (visits t).map r := by
  induction t <;> simp [rename, *]

theorem varsOf_rename (r : Nat → Nat) (hr : Function.Injective r) (t : Tm) :
    varsOf (rename r t) = (varsOf t).map r := by
  simp only [varsOf, visits_rename, firsts, List.map_reverse,
    ← List.dedup_map_of_injective hr]

theorem idxOf_map_injective (r : Nat → Nat) (hr : Function.Injective r)
    (l : List Nat) (x : Nat) : (l.map r).idxOf (r x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      by_cases h : y = x
      · subst h; simp [List.idxOf_cons_self]
      · have : r y ≠ r x := fun e => h (hr e)
        simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ this, ih]

/-- Facts that differ by an injective renaming of their variables are
written as the same record. -/
theorem encode_alpha_invariant (r : Nat → Nat) (hr : Function.Injective r) (t : Tm) :
    encode (rename r t) = encode t := by
  rw [decode_encode, decode_encode, rename_rename]
  apply rename_congr
  intro x _
  simp only [Function.comp, slotOf, varsOf_rename r hr t, idxOf_map_injective r hr]

/-- A new variable extends the local table. A later use names its
slot explicitly. The table of one expression is not carried into the
next one. -/
inductive Marker where
  | introduce
  | use (i : Nat)
  deriving DecidableEq

def mark : Slots → List Nat → List Marker
  | _, [] => []
  | seen, x :: xs =>
    if x ∈ seen then .use (seen.idxOf x) :: mark seen xs
    else .introduce :: mark (seen ++ [x]) xs

def restore (capacity : Nat) : Nat → List Marker → Option (List Nat)
  | used, [] => if used ≤ capacity then some [] else none
  | used, .introduce :: ms =>
    if used < capacity then (restore capacity (used + 1) ms).map (used :: ·)
    else none
  | used, .use i :: ms =>
    if i < used then (restore capacity used ms).map (i :: ·)
    else none

/-- Processing a prefix once fixes every slot in it permanently.
The final slot order is the same as if the entire term had been read
before assigning any numbers. -/
theorem restore_mark (capacity : Nat) (earlier xs : List Nat) :
    let slots := firsts (earlier ++ xs)
    restore capacity (firsts earlier).length (mark (firsts earlier) xs) =
      if slots.length ≤ capacity then
        some (xs.map slots.idxOf) else none := by
  induction xs generalizing earlier with
  | nil => simp [restore,mark]
  | cons x xs ih =>
    dsimp only
    have later := ih (earlier ++ [x])
    simp only [List.append_assoc,List.singleton_append] at later
    have small := (firsts_prefix (earlier ++ [x]) xs).length_le
    simp only [List.append_assoc,List.singleton_append] at small
    rw [mark, List.map_cons]
    by_cases h : x ∈ earlier
    · have old := mem_firsts.mpr h
      rw [ite_eq_left old, restore,ite_eq_left (List.idxOf_lt_length_of_mem old)]
      rw [firsts_snoc,ite_eq_left h] at later
      rw [later,(firsts_prefix earlier (x :: xs)).idxOf_eq_of_mem old]
      split <;> rfl
    · have new : x ∉ firsts earlier := fun m => h (mem_firsts.mp m)
      rw [ite_eq_right new, restore]
      rw [firsts_snoc,ite_eq_right h,List.length_append,List.length_singleton] at small
      rw [firsts_snoc,ite_eq_right h,List.length_append,List.length_singleton] at later
      have slot : (firsts (earlier ++ x :: xs)).idxOf x = (firsts earlier).length := by
        have starts := firsts_prefix (earlier ++ [x]) xs
        rw [firsts_snoc,ite_eq_right h,List.append_assoc,List.singleton_append] at starts
        rw [← starts.idxOf_eq_of_mem (by simp : x ∈ firsts earlier ++ [x]),
            List.idxOf_append_of_notMem new]
        simp
      rw [slot]
      split
      · rw [later]
        split <;> rfl
      · rw [ite_eq_right (by omega)]

theorem slots_of_record (capacity : Nat) (t : Tm) :
    restore capacity 0 (mark [] (visits t)) = some (visits (encode t)) ↔
      (varsOf t).length ≤ capacity := by
  rw [decode_encode,visits_rename]
  have process := restore_mark capacity [] (visits t)
  change restore capacity 0 (mark [] (visits t)) =
    (if (varsOf t).length ≤ capacity then
      some ((visits t).map (slotOf t)) else none) at process
  rw [process]
  split
  · rename_i fits; exact iff_of_true rfl fits
  · rename_i exceeds; exact iff_of_false (by simp) exceeds

/-- A variable repeated after a different variable must keep slot zero. -/
theorem crossing :
    let t := Tm.app (.app (.var 4) (.var 3)) (.var 4)
    varsOf t = [4,3] ∧ mark [] (visits t) = [.introduce,.introduce,.use 0] ∧
      restore 2 0 (mark [] (visits t)) = some [0,1,0] ∧
      restore 1 0 (mark [] (visits t)) = none := by
  decide

theorem no_forward_reference (capacity : Nat) :
    restore capacity 0 [.use 0,.introduce] = none := by
  simp [restore]

end Mettapedia.Machines.SpaceFileTerms
