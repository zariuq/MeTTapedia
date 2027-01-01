module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodon
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanToLeanExport
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.MeTTaToLean

public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodon
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanExportToMegalodon
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanToLeanExport
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.LeanToLeanExport
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.MeTTaToLean
import all Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterfaceCertificates.MeTTaToLean
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # Static interfaces of the Lean, MeTTa and Megalodon translation modules

The source entries use nominal parameters. These checks identify the
literal embeddings of their rule-free required signatures in the supplied
theories. Checking a correspondence of reduction rules is a separate
obligation for an interface that specifies behavior.
-/
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax

def signature (sort : String) : LanguageDef.Source :=
  { LanguageDef.Source.empty "interface" with
    «types» := [TypeDecl.plain "A", TypeDecl.plain "B"]
    terms := [{label := "Read", category := sort, params := [], syntaxPattern := []}] }

theorem result_sort_matters : check (signature "A") (signature "B") = false := by decide +kernel

theorem directed_interface_needs_behavior :
    check {signature "A" with rewrites := [⟨"loop",[],[],.apply "Read" [],.apply "Read" [],none⟩]}
      (signature "A") = false := by decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls

end
