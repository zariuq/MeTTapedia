module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationOrder
meta import Mettapedia.GSLT.Compilation.Correctness.DeclarationOrder

/-!
# Reordered declarations and shadowing

A permutation can preserve the multiset and change the type seen
at a name. The admission checks both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DeclarationOrder

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.DeclarationOrder

def a := TypeExpr.base "A"
def b := TypeExpr.base "B"

def fields : Context := [("x",a),("y",b)]
def shadow : Context := [("x",a),("x",b)]

#guard check fields fields.reverse
#guard !check fields [("y",a),("x",b)]
#guard !check fields [("x",a)]
#guard !check shadow shadow.reverse

theorem changed : shadow.reverse.Perm shadow ∧ shadow.reverse.lookup "x" ≠ shadow.lookup "x" :=
  ⟨List.reverse_perm _,by decide +kernel⟩

def row : RewriteRule := {
  name := "Project",typeContext := fields,left := .apply "K" [.fvar "x",.fvar "y"]
  premises := [],right := .fvar "x" }

#guard matchesRule row (atRule row fields.reverse)
#guard !matchesRule row {atRule row fields.reverse with right := .fvar "y"}
#guard !matchesRule row {atRule row fields.reverse with
  premises := [.congruence (.fvar "x") (.fvar "y")]}

end Mettapedia.Validation.GSLT.DeclarationOrder
