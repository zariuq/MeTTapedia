module

public import Mathlib.Data.List.OfFn

/-! # A finite observation of a discrete-time stream -/

@[expose] public section
namespace Mettapedia.Logic.StreamPrefix
variable {A : Type*}

def wordAt (path : Nat → A) (n : Nat) : List A := List.ofFn (fun i : Fin n => path i.val)

def Completes (w : List A) (path : Nat → A) : Prop := ∀ i (hi : i < w.length), path i = w[i]

@[simp] theorem prefix_length (path : Nat → A) (n : Nat) : (wordAt path n).length = n := by simp [wordAt]

theorem prefix_succ (path : Nat → A) (n : Nat) : wordAt path (n+1) = wordAt path n ++ [path n] := by
  rw [wordAt,List.ofFn_succ',List.concat_eq_append]; rfl

theorem completes_iff (path : Nat → A) (w : List A) :
    Completes w path ↔ wordAt path w.length = w := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i _ hl
    simpa [wordAt] using h i hl
  · intro h i hi
    have term := congrArg (fun l => l[i]?) h
    simpa [wordAt,List.getElem?_eq_getElem,hi] using term

end Mettapedia.Logic.StreamPrefix
