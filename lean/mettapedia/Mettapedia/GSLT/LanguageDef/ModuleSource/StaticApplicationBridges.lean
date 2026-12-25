module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication

/-! # Applying the three authored translation modules

The normal entry emits two rule inventories under identity inclusion of
static signatures. The Lean-export to Megalodon module passes its outer
static requirement and reaches a nested request for the operational
KernelPrim theory. Positive inclusion supplies its required rules.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication.Bridges

open StaticInterface.Controls

private def inventory (lib : List (String × Module)) (m : Module) (policy : ApplicationPolicy := .staticInclusion) :=
  (elaborateAuthored lib m policy).toOption.map fun l =>
    (l.name,l.types.length,l.terms.length,l.equations.length,l.rewrites.length,
     l.rewrites.head?.map (·.name),l.rewrites.getLast?.map (·.name))

#guard inventory LeanToLeanExportView.Source.library LeanToLeanExportView.Source.module ==
  some ("Bridge",41,160,0,204,some "NAT-CMP-ZZ",some "L2LE-DECLS-CONS")
#guard inventory MeTTaToLeanView.Source.library MeTTaToLeanView.Source.module ==
  some ("Bridge",43,253,0,562,some "NAT-CMP-ZZ",some "M2L-DS-EVAL")

/-- Reading retains the supplied kernel rows in order and extends them with
the declarations of the translation. A kernel extension can introduce new
rows anywhere in its own inventory. -/
private def readingExtendsKernel : Option Bool := do
  let k ← (elaborateAuthored LeanExportToMegalodonView.MegalodonTerms.library
    LeanExportToMegalodonView.MegalodonTerms.module).toOption
  let r ← (elaborateAuthored LeanExportToMegalodonView.Source.library
    LeanExportToMegalodonView.Source.module .positiveInclusion).toOption
  return k.name == "Syntax" && !k.rewrites.isEmpty && r.name == "Reading" &&
    r.types.take k.types.length == k.types &&
    r.terms.take k.terms.length == k.terms && r.equations == k.equations &&
    r.rewrites.take k.rewrites.length == k.rewrites &&
    r.types.length == k.types.length + 30 && r.terms.length == k.terms.length + 185 &&
    r.rewrites.length == k.rewrites.length + 397 &&
    (r.rewrites.getLast?.map (·.name)) == some "LM-CLOSE-CTX-PF-CONS"

#guard readingExtendsKernel == some true

#guard (elaborateAuthored LeanExportToMegalodonView.Source.library LeanExportToMegalodonView.Source.module
  .positiveInclusion).toOption.any (fun l => l.validate.isEmpty)

private def refuses (lib : List (String × Module)) (m : Module) (p : ApplicationPolicy) : Option (String × String × String) :=
  match elaborate lib m p with
  | .error (.notInstance owner param expected) => some (owner,param,expected)
  | _ => none

#guard refuses LeanToLeanExportView.Source.library LeanToLeanExportView.Source.module .nominal ==
  some ("LeanToLeanExport.RulesOver","base","LeanToLeanExport.ExportLeanSig")
#guard refuses MeTTaToLeanView.Source.library MeTTaToLeanView.Source.module .nominal ==
  some ("MeTTaToLean.RulesOver","base","MeTTaToLean.CoreLeanSig")
#guard refuses LeanExportToMegalodonView.Source.library LeanExportToMegalodonView.Source.module .nominal ==
  some ("LeanExportToMegalodon.ReadingOver","base","LeanExportToMegalodon.MgSig")
#guard refuses LeanExportToMegalodonView.Source.library LeanExportToMegalodonView.Source.module .staticInclusion ==
  some ("LeanExport.AST","p","KernelPrim.Prim")

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication.Bridges
