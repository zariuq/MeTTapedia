module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenSchedules

/-!
# Capture extraction depends exactly on rewrites

The grammar and organization of the rest of the language are not
needed once an installation has fixed its rewrite table. This lets
an open proof be prepared from the recovered declaration positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ContextSubstitution (Assignment substitute lift)

variable {L K : LanguageDef.Source} (h : L.rewrites = K.rewrites)

mutual
theorem book (agree : L.rewrites = K.rewrites) : ∀ (w : Witness) (d : Nat), record L d w = record K d w
  | .rule i bs ws,d => by
    simp only [record,agree]
    exact congrArg (fun f => (K.rewrites[i]?).bind f)
      (funext fun r => by rw [bookList agree ws])
  | .base ..,_ | .premiseStep ..,_ | .forAll ..,_ => rfl

theorem bookList (agree : L.rewrites = K.rewrites) : ∀ (ws : List Witness) (d : Nat) (s : Frame) (ps : List Premise),
    recordList L d s ps ws = recordList K d s ps ws
  | [],_,_,_ => rfl
  | _ :: _,_,_,[] => rfl
  | w :: ws,_,_,_ :: _ => by rw [recordList,recordList,bookOne agree w,bookList agree ws]

theorem bookOne (agree : L.rewrites = K.rewrites) : ∀ (w : Witness) (d : Nat) (s : Frame) (p : Premise),
    recordOne L d s p w = recordOne K d s p w
  | .rule ..,_,_,_ | .base ..,_,_,_ => rfl
  | .premiseStep child ..,_,_,_ => by simp only [recordOne,book agree child]
  | .forAll ws,_,_,p => by
    cases p <;> simp only [recordOne]
    rw [bookMembers agree ws]

theorem bookMembers (agree : L.rewrites = K.rewrites) : ∀ (ws : List Witness) (d : Nat) (s : Frame) (p : Premise),
    recordMembers L d s p ws = recordMembers K d s p ws
  | [],_,_,_ => rfl
  | w :: ws,_,_,_ => by rw [recordMembers,recordMembers,bookOne agree w,bookMembers agree ws]
end

include h
theorem same_book (a : Call) : annotate L a = annotate K a := by
  rw [annotate,annotate,book h]

theorem prepare_book {L' K' : LanguageDef.Source} (other : L'.rewrites = K'.rewrites)
    (n : Nat) (r : Schedule) (a : Call) :
    prepare n r L L' a = prepare n r K K' a := by
  simp only [prepare,same_book h,Respects,same_book other]

#print axioms prepare_book

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Scoped
