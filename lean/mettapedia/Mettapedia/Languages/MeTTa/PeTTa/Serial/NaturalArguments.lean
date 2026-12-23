module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.NoResults

/-!
# Natural arithmetic in strict arguments

The primitives operate on signed integers. A natural subtraction
requires a bound on the operands and a remainder requires a nonzero
divisor. The input expressions may change the state from left to right.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s u r : State} {b : Subst} {e f : Atom} {i j : Nat}

theorem Returns.mul (first : Returns p s b e u [.grounded (.int i)])
    (last : Returns p u b f r [.grounded (.int j)]) :
    Returns p s b (form "*" [e,f]) r [.grounded (.int (i*j : Nat))] :=
  Returns.builtin₂ rfl rfl rfl rfl rfl first last rfl

theorem Returns.sub (first : Returns p s b e u [.grounded (.int i)])
    (last : Returns p u b f r [.grounded (.int j)]) (fits : j ≤ i) :
    Returns p s b (form "-" [e,f]) r [.grounded (.int (i-j : Nat))] := by
  rw [Int.ofNat_sub fits]
  exact Returns.builtin₂ rfl rfl rfl rfl rfl first last rfl

theorem Returns.mod (first : Returns p s b e u [.grounded (.int i)])
    (last : Returns p u b f r [.grounded (.int j)]) (positive : 0 < j) :
    Returns p s b (form "%" [e,f]) r [.grounded (.int (i%j : Nat))] :=
  Returns.builtin₂ rfl rfl rfl rfl rfl first last (StdLib.natural_remainder r i j positive)

theorem Returns.eqNat (first : Returns p s b e u [.grounded (.int i)])
    (last : Returns p u b f r [.grounded (.int j)]) :
    Returns p s b (form "==" [e,f]) r [Effects.boolean (decide (i = j))] := by
  have same : (Atom.grounded (.int i) == Atom.grounded (.int j)) = decide (i = j) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [← same]
  exact Returns.equal first last

end Mettapedia.Languages.MeTTa.PeTTa.Serial
