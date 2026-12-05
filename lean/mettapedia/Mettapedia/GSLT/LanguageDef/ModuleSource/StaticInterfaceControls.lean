import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodon
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanToLeanExport
import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.MeTTaToLean

/-! # Static interfaces of the Lean, MeTTa and Megalodon translation modules

The source entries use nominal parameters. These checks identify the
literal embeddings of their rule-free required signatures in the supplied
theories. Checking a correspondence of reduction rules is a separate
obligation for an interface that specifies behavior.
-/
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax

private def signature (sort : String) : LanguageDef :=
  { LanguageDef.empty "interface" with
    «types» := [TypeDecl.plain "A", TypeDecl.plain "B"]
    terms := [{label := "Read", category := sort, params := [], syntaxPattern := []}] }

theorem result_sort_matters : check (signature "A") (signature "B") = false := by decide +kernel

theorem directed_interface_needs_behavior :
    check {signature "A" with rewrites := [⟨"loop",[],[],.apply "Read" [],.apply "Read" [],none⟩]}
      (signature "A") = false := by decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls
