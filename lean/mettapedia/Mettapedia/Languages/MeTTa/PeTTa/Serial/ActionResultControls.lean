module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameSyntax

/-!
A selector may choose either read operation. A write in the other
branch, an unknown return value, or a write while computing a harmless
return value prevents certification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameRule.SelectorExamples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open SpaceSemantics (Program Equation)

def policy : Permission where
  spaces := []
  removable := []
  cells := []
  forbidden := []
  dispatchers := ["each"]
  reserved := "Add"

def selector (effect result : Atom) : Equation :=
  ⟨"choose", [.var "condition"], form "if" [.var "condition",.symbol "ReadType",
    form "let*" [.expression [.expression [.var "seen",effect]],result]]⟩

def useReader : Equation :=
  ⟨"read", [.var "flag", .var "rows"],
    form "each" [form "choose" [.var "flag"],.var "rows"]⟩

def checked (selectors : List Equation) : Bool :=
  let p : Program := ⟨useReader :: selectors,[],[],[],[]⟩
  p.equations.all (checksBody p policy 12)

theorem two_readers :
    checked [selector (.symbol "OK") (.symbol "ReadFeatures")] = true := by decide +kernel

theorem reserved_branch :
    checked [selector (.symbol "OK") (.symbol "Add")] = false := by decide +kernel

theorem variable_branch :
    checked [selector (.symbol "OK") (.var "condition")] = false := by decide +kernel

theorem writes_before_returning :
    checked [selector (form "add-atom" [.symbol "&file",.symbol "Entry"])
      (.symbol "ReadFeatures")] = false := by decide +kernel

theorem competing_equations :
    checked [selector (.symbol "OK") (.symbol "ReadFeatures"),
      selector (.symbol "OK") (.symbol "Add")] = false := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameRule.SelectorExamples
