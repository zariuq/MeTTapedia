module

public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! # A MeTTa literal through the three authored translation theories

The composite asks the MeTTa-to-Lean, Lean-to-LeanExport and
LeanExport-to-Megalodon relations inside one rewrite. The reading supplies
distinct named Megalodon constants for the numeral and zero symbols. One completed table checks the requested composite source move
and excludes the target with those symbols reversed.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ComposedTranslationReplay

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

#module_tree "../../../../../metta/gslt/examples/MeTTaMegalodonComposition.module" as Translation

abbrev app := Pattern.apply
def zero : Pattern := app "nat.z" []
def emptyName : Pattern := app "Tm.named" [app "nm.o" [app "nm.nil" []]]
def numName : Pattern := app "Tm.named" [app "nm.i" [app "nm.nil" []]]
def reading : Pattern :=
  app "lm.ctx" [app "lm.names" [
    app "lm.names-a" [emptyName,emptyName,emptyName,emptyName],
    app "lm.names-b" [emptyName,emptyName,emptyName,emptyName],
    app "lm.names-c" [emptyName,emptyName,emptyName,numName,emptyName]],zero,zero,app "lxs.nil" []]

def run : IO UInt32 := do
  let .ok entry := ModuleProgram.read Translation.library Translation.module .positiveInclusion |
    IO.println "Composite source refused"; return 1
  let supply := entry.language.terms.map (·.label)
  let .ok program := entry.compileAt (.base "Tm") supply | IO.println "Composite Tm compilation refused"; return 1
  IO.println s!"Composite compiled at Tm with {program.clauses.length} clauses"
  let input := app "m2mg.expr" [app "l2le.nil" [],reading,app "m2le.nil" [],app "ma.nat" [zero]]
  let target := app "Tm.app" [numName,emptyName]
  let swapped := app "Tm.app" [emptyName,numName]
  let typed := Mettapedia.GSLT.LanguageDef.WellSorted.checkOpenPatternWellSorted entry.language.eraseBinderMetadata
    Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Tm")
  unless [input,target,swapped].all typed do
    IO.println "A requested endpoint failed admission at Tm"
    return 1
  let inputRow := Uniform.EquationRules.placeRow [] (.base "Tm") input
  let table := DemandRunner.runQuery (DemandPremises.source RelationEnv.empty entry.language.eraseBinderMetadata)
    program.clauses Uniform.EquationRules.moves inputRow 160
  let verdict := fun candidate : Pattern =>
    let targetRow := Uniform.EquationRules.placeRow [] (.base "Tm") candidate
    DemandMembershipVerdict.readout
      [Uniform.DemandTransformation.answer Uniform.EquationRules.moveRelation inputRow targetRow] table
  match verdict target, verdict swapped with
  | .yes,.no =>
    IO.println "The completed table reaches the specified Megalodon numeral and excludes the swapped symbols"
    return 0
  | .pending,_ | _,.pending => IO.println "A composite query is pending"; return 2
  | _,_ => IO.println "Composite result disagrees with the source translation"; return 1

end Mettapedia.GSLT.Compilation.ComposedTranslationReplay

def main : IO UInt32 := Mettapedia.GSLT.Compilation.ComposedTranslationReplay.run
