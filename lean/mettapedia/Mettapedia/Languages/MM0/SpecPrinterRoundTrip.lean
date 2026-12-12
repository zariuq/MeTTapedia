module

public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer
public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile
public import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Controls

public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer
public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile
public meta import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Controls
import all Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Controls
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Standalone `.mm0` Concrete-Syntax Printer and End-to-End Round-Trip (Phase D.4)

Facade re-exporting the four layered submodules of the standalone concrete-syntax `.mm0` printer
and its end-to-end round-trip proofs (without touching `Translation/FirstOrderPrinting.lean`):

1. `SpecPrinterRoundTrip.Stage1Printer`: Byte/ASCII foundations and all-11-statement Stage 0/1
   printer (`printRawStmt`, `printRawStmts`, `printRawStmts_stage1Reads`).
2. `SpecPrinterRoundTrip.Stage2MathPrinter`: `Kernel.Preterm` spine decomposition and Stage 2
   parenthesized math-expression printer (`pretermToSExpr?`, `printSExprMath`,
   `printSExprMath_elabMathExpr`, `printSExprMath_elabFormula`).
3. `SpecPrinterRoundTrip.WholeFile`: Whole-file `List Kernel.SpecificationEntry` printer
   (`printSpecEntries`, `PrintSpecWF`, `printSpecEntries_specFileMeaning`,
   `printSpecEntries_verify_sound`).
4. `SpecPrinterRoundTrip.Controls`: Kernel-checked positive and negative controls
   (`decide +kernel`).
-/

end
