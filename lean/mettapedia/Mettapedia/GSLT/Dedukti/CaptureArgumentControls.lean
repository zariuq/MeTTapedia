module

public import Mettapedia.GSLT.Dedukti.CaptureTelescopes
public import Mettapedia.GSLT.Dedukti.CaptureControls

/-!
# Argument order and a duplicated input

Two different projections have the same type. Supplying the same
argument twice erases their difference. An extra local between the
two arguments is harmless, even in reversed order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures.Arguments.Example

open Mettapedia.GSLT.LanguageDef LF LFProfile
open Dedukti.Example ConfluenceExamples
open Controls (P)

theorem headed : withoutRule.Headed := fun _ h => nomatch h

def choose (i : Nat) := close [P,P] (.var i)
def typeOfChoice := product [P,P] P

theorem typed (i : Nat) (position : i = 0 ∨ i = 1) :
    LambdaPiModulo withoutRule [] (choose i) typeOfChoice := by
  have rule : (⟨.type, .type, .type⟩ : ProductRule) ∈ standardLF.products := by decide
  refine HasType.lam (.con rfl) (.pi (.con rfl) (.con rfl) rule) rule
    (.lam (.con rfl) (.con rfl) rule (.var ?_))
  rcases position with rfl | rfl <;> rfl

theorem separate : ¬ ConvApplied withoutRule 2 (choose 1) (choose 0) := by
  intro same
  have conflict := (bodies (ds := [P,P]) (es := [P,P]) (f := .var 1) (g := .var 0)
    withoutRule_orthogonal.closedBodies rfl).mp same
  exact not_conv_of_normal_of_orthogonal withoutRule_orthogonal
    (var_normal headed 1) (var_normal headed 0)
    (by decide) conflict

theorem swapped :
    ¬ Conv withoutRule (call 3 [0,2] (choose 1)) (call 3 [0,2] (choose 0)) :=
  fun same => separate ((call_iff withoutRule_orthogonal.closedBodies (by decide)
    (by simp) (xs := [0,2]) (n := 3)).mp same)

theorem duplicate :
    Conv withoutRule (call 1 [0,0] (choose 1)) (call 1 [0,0] (choose 0)) := by
  have atZero (i : Nat) (hit : i = 0 ∨ i = 1) :
      Conv withoutRule (call 1 [0,0] (choose i)) (.var 0) := by
    have body := applied withoutRule_orthogonal.closedBodies [P,P] (.var i)
    rw [← arranged]
    have edge := Conv.instantiate withoutRule_orthogonal.closedBodies
      (vars (route (after 1) [0,0])) 0 body
    rcases hit with rfl | rfl <;> exact edge
  exact .trans _ _ _ (atZero 1 (.inr rfl)) (.symm _ _ (atZero 0 (.inl rfl)))

theorem outside :
    ¬ ∀ v w, Conv withoutRule (call 1 [1] v) (call 1 [1] w) → ConvApplied withoutRule 1 v w := by
  intro all
  have ok := (faithful withoutRule_orthogonal.closedBodies
    (confluent_of_orthogonal withoutRule_orthogonal) headed 1 [1]).mp all
  exact Nat.lt_irrefl _ (ok.2 1 List.mem_cons_self)

end Mettapedia.GSLT.Dedukti.Captures.Arguments.Example
