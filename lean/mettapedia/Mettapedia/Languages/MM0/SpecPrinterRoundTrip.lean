import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage1Printer
import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Stage2MathPrinter
import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.WholeFile
import Mettapedia.Languages.MM0.SpecPrinterRoundTrip.Controls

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
