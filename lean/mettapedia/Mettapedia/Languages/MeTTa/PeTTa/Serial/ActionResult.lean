module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Conclusion
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.ArgumentTrace

/-!
# Actions chosen by a program

A dispatcher can receive the result of a computation. Check the possible
return symbols of a single defining equation, including both branches
of a test and the final expression after bindings. This only constrains
the returned action. The frame check still examines the effects of
the test, every binding, and every argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s t : State} {b : Subst} {e a : Atom} {test : String → Bool}

def resultSymbols (test : String → Bool) : Atom → Bool
  | .symbol name => test name
  | .expression [.symbol "if", _, yes, no] => resultSymbols test yes && resultSymbols test no
  | .expression [.symbol "let", _, _, body] => resultSymbols test body
  | .expression [.symbol "let*", .expression _, body] => resultSymbols test body
  | _ => false

theorem resultSymbols_sound (valid : resultSymbols test e = true)
    (run : Gives p s b e t a) : ∃ name, a = .symbol name ∧ test name = true := by
  induction e using resultSymbols.induct generalizing s b with
  | case1 name => exact ⟨name,run.symbol.2,valid⟩
  | case2 cond yes no left right =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_,_,_,next⟩ := run.branch
    split at next
    · exact left l next
    · exact right r next
  | case3 _ _ _ ih =>
    obtain ⟨_,_,_,_,_,body⟩ := run.bind
    exact ih valid body
  | case4 _ _ ih =>
    obtain ⟨_,_,_,body⟩ := run.bindings
    exact ih valid body
  | case5 => simp_all [resultSymbols]

def chooses (p : Program) (test : String → Bool) : Atom → Bool
  | .expression (.symbol fn :: args) =>
    !DeclarativeSpec.controlForm (form fn args) &&
      checkedDef p fn args.length (resultSymbols test)
  | _ => false

theorem chooses_sound (good : chooses p test e = true) (run : Gives p s b e t a) :
    ∃ name, a = .symbol name ∧ test name = true := by
  unfold chooses at good
  split at good
  · obtain ⟨plain,checked⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,_,args,call⟩ := (checked_dispatch checked).operands rfl (by simpa only [Bool.not_eq_true'] using plain) run
    obtain ⟨_,_,valid,body⟩ := checked_result checked args.length call
    exact resultSymbols_sound valid body
  · contradiction

end Mettapedia.Languages.MeTTa.PeTTa.Serial
