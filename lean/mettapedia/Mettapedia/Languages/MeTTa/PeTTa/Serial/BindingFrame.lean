module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Conclusion
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameEntry

/-!
# Selecting the effectful part of a sequence of bindings

Separate preliminary computations from the final bindings of a procedure.
The initial segment can change only its permitted spaces and cells. The
remaining computation retains the actual bindings of that segment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


namespace FrameRule

variable {p : Program} {perm : Permission} {s t : State} {b env : Subst}
  {pairs ps qs vs : List Atom} {n k : Nat} {e body a : Atom} {head : String}

def checkedPairs (p : Program) (perm : Permission) (depth : Nat) (pairs : List Atom) : Bool :=
  pairs.all fun pair =>
    match pair with
    | .expression [_,rhs] => checks p perm depth [] rhs
    | _ => false

theorem Certified.bindings (cert : Certified p perm)
    (ok : checkedPairs p perm n pairs = true) (tr : BindingsDone p s b pairs t env) :
    Preserved perm s t := by
  induction tr with
  | empty => exact (law perm).refl _
  | next first _ _ ih =>
    simp only [checkedPairs, List.all_cons,Bool.and_eq_true] at ok
    exact (law perm).trans (cert.term ok.1 first) (ih ok.2)

/-- The last bindings and the final expression are compared literally.
The preceding bindings need only obey the specified frame. -/
def hasTail (p : Program) (perm : Permission) (depth start : Nat)
    (last : List Atom) (result : Atom) : Atom → Bool
  | .expression [.symbol "let*",.expression pairs,body] =>
    checkedPairs p perm depth (pairs.take start) && pairs.drop start == last && body == result
  | _ => false

theorem Certified.tail (cert : Certified p perm)
    (ok : hasTail p perm n k qs body e = true) (run : Gives p s b e t a) :
    ∃ u v locals after, Preserved perm s u ∧ locals.lookupExtends b ∧
      BindingsDone p u locals qs v after ∧ Gives p v after body t a := by
  unfold hasTail at ok
  split at ok
  · rename_i all ret
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨init,rfl⟩,rfl⟩ := ok
    obtain ⟨_,_,tr,out⟩ := run.bindings
    rw [← List.take_append_drop k all] at tr
    obtain ⟨_,_,early,late⟩ := tr.split
    exact ⟨_,_,_,_,cert.bindings init early,early.extends_lookup,late,out⟩
  · contradiction

end FrameRule

end Mettapedia.Languages.MeTTa.PeTTa.Serial
