module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptCoverage

/-!
# Replacing commitments by traces modulo conversion

A receiving block has its own exterior representatives. After
substitution of nonempty blocks all joins hold precisely when the
new term action preserves the finite list of old joins. No global
hypothesis about the preservation of all equations is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

variable {X : Setoid Pattern} {x x' y z : Pattern} {cs ds : List Call}

theorem shift (eq : X.r x x') :
    Satisfies X (changes x y cs) ↔ Satisfies X (changes x' y cs) := by
  have same (u : Pattern) : X.r x u ↔ X.r x' u :=
    ⟨fun h => X.iseqv.trans (X.iseqv.symm eq) h,fun h => X.iseqv.trans eq h⟩
  cases cs <;> simp [changes,Satisfies,same]

theorem append_iff (first : Satisfies X (changes x y cs)) :
    Satisfies X (changes x z (cs ++ ds)) ↔ Satisfies X (changes y z ds) := by
  induction cs generalizing x with
  | nil => exact shift (first _ List.mem_cons_self)
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp first
    rw [List.cons_append,changes,Satisfies,List.forall_mem_cons,and_iff_right head]
    exact ih tail

theorem replace_iff (first : Joins X x' y cs) :
    Satisfies X (changes x z (cs ++ ds)) ↔ X.r x x' ∧ Satisfies X (changes y z ds) := by
  cases cs with
  | nil => exact (first.1 rfl).elim
  | cons c cs =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp first.2
    have same : X.r x c.start ↔ X.r x x' :=
      ⟨fun h => X.iseqv.trans h (X.iseqv.symm head),fun h => X.iseqv.trans h head⟩
    rw [List.cons_append,changes,Satisfies,List.forall_mem_cons]
    exact and_congr same (append_iff tail)

theorem substitute_iff {α : Type} (f : Pattern → Pattern) (site : α → Call)
    (block : α → List Call) (xs : List α)
    (next : ∀ p ∈ xs, Joins X (f (site p).start) (f (site p).finish) (block p)) :
    Satisfies X (changes (f x) (f y) (xs.flatMap block)) ↔
      Satisfies X ((changes x y (xs.map site)).map (Prod.map f f)) := by
  induction xs generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,replace_iff (next p List.mem_cons_self),
      List.map_cons,changes,List.map_cons]
    conv_rhs => rw [Satisfies,List.forall_mem_cons]
    exact and_congr_right (fun _ => ih (fun _ m => next _ (List.mem_cons_of_mem _ m)))

theorem join_iff {α : Type} (f : Pattern → Pattern) (site : α → Call)
    (block : α → List Call) (xs : List α) (positive : xs ≠ [])
    (next : ∀ p ∈ xs, Joins X (f (site p).start) (f (site p).finish) (block p)) :
    Joins X (f x) (f y) (xs.flatMap block) ↔
      Satisfies X ((changes x y (xs.map site)).map (Prod.map f f)) := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ positive
  obtain ⟨c,hit⟩ := List.exists_mem_of_ne_nil _ (next p hp).1
  have nonempty : xs.flatMap block ≠ [] :=
    List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨_,hp,hit⟩)
  rw [Joins,and_iff_right nonempty]
  exact substitute_iff f site block xs next

#print axioms replace_iff
#print axioms join_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
