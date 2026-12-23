module

public import Mettapedia.Languages.MeTTa.PeTTa.PatternReadback

/-!
# Controls for reading matched records

The same spelling of a list constructor can describe a list view,
literal syntax, or data received from the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.BoundOperands.Pattern.Controls

open OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (matchBinding)

def raw : Atom := .expression [.symbol "cons",.var "x",.var "tail"]
def quoted : Atom := .expression [.symbol "quote",raw]
def env : Subst := [("tail",.expression [.symbol "b"]),("x",.symbol "a")]
def intended := Atom.expression [.symbol "a",.symbol "b"]
def literal := Atom.expression [.symbol "cons",.symbol "a",.expression [.symbol "b"]]

theorem list_view : matchBinding [] raw intended = some env ∧ binding env raw = some intended := by
  have yes : matchBinding [] raw intended = some env := by decide +kernel
  exact ⟨yes,bound yes (Subst.lookupExtends_refl _)⟩

theorem quote_view : matchBinding [] quoted literal = some env ∧ binding env quoted = some literal ∧
    matchBinding [] quoted intended = none := by
  have yes : matchBinding [] quoted literal = some env := by decide +kernel
  exact ⟨yes,bound yes (Subst.lookupExtends_refl _),by decide +kernel⟩

theorem raw_substitution_differs : specialize env raw = some literal ∧
    specialize env raw ≠ binding env raw := by
  rw [specialize_eq,list_view.2]
  decide +kernel

theorem inserted_view :
    binding [("v",raw),("x",.symbol "a"),("tail",.expression [])] (.var "v") = some raw := by
  rw [binding,read,specialize_eq]
  · rfl
  · simp

theorem malformed_tail : binding [("x",.symbol "a"),("tail",.symbol "b")] raw = none := by
  rw [binding,read,specialize_eq]
  · rfl
  · simp [raw]

theorem repeated :
    matchBinding [] (.expression [.symbol "Edge",.var "x",.var "x"])
      (.expression [.symbol "Edge",.symbol "a",.symbol "b"]) = none := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.BoundOperands.Pattern.Controls
