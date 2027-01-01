module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! Query relation names have their own quoted source syntax. Punctuation in
an authored relation must survive module printing and reading unchanged. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.PrinterQueryControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
open scoped Commands

Module QueryRoundtrip {
  Theory Data() {
    Types { Datum; }
    Terms {
      Zero . |- "zero" : Datum;
      Query . input:Datum |- "query" input : Datum;
      "~>" . lhs:Datum, rhs:Datum |- "(" lhs "~>" rhs ")" : Datum;
    }
    Rewrites {
      QueryNamed . input:Datum, output:Datum | "ml-primitive"(input, output) |-
        (Query input) ~> output;
      QueryEscaped . input:Datum, output:Datum | "quoted\"relation\\name"(input, output) |-
        (Query input) ~> output;
      QueryPlain . input:Datum, output:Datum | ordinary(input, output) |-
        (Query input) ~> output;
      Project . x:Datum, y:Datum | ordinary((x ~> y), y) |- (x ~> y) ~> x;
    }
  }
  theory Data()
}

#guard QueryRoundtrip.language.isOk
#module_roundtrip QueryRoundtrip
-- Only the outer arrow declares a move. Its input and the first
-- argument of the premise are the same piece of guest syntax.
#guard (do
  let l ← QueryRoundtrip.language.toOption
  let r ← l.rewrites.getLast?
  let [.relationQuery _ [p,_]] := r.premises | none
  return (r.left,p,r.right)) == some
    (.apply "~>" [.fvar "x",.fvar "y"],.apply "~>" [.fvar "x",.fvar "y"],.fvar "x")
#guard Printer.premise (.relationQuery "ml-primitive" [.fvar "input", .fvar "output"]) ==
  "\"ml-primitive\"(? \"input\", ? \"output\")"
#guard Printer.premise (.relationQuery "ordinary" []) == "\"ordinary\"()"

end Mettapedia.GSLT.LanguageDef.ModuleSource.PrinterQueryControls
