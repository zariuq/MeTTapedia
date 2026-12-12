module

public import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public meta import Mettapedia.GSLT.Compilation.ModuleMoveQuery
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticBridgeInputs
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Compiled moves of the Lean, MeTTa and Megalodon translation modules

Supply the module's own constructor labels, compile the declaration-list
or term sort, and query the emitted clauses. Each successful case uses a rewrite
with a recursive step premise.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.StaticBridgeExecution

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open LanguageDef.ModuleSource
open StaticInterface.Controls
open PrefixVerdicts (Verdict)

def fired (lib : ModuleProgram.Library) (m : ModuleData) (sort : String)
    (source target : Pattern) (policy : ApplicationPolicy := .staticInclusion) : Option (Nat × Verdict) := do
  let e ← (ModuleProgram.read lib m policy).toOption
  let out ← (e.compileAt (.base sort) (e.language.terms.map (·.label))).toOption
  return (out.clauses.length,out.askMove RelationEnv.empty [] source target 64)

def c (label : String) : Pattern := .apply label []

/-- A one-element Lean declaration list containing an empty datatype.
The translation looks up its name, translates its empty constructor list,
and emits an inductive declaration at sort level one. -/
def emptyDatatype : Option (Nat × Verdict) :=
  let n := c "nm.nil"
  let zero := c "ll.zero"
  let environment := Pattern.apply "l2le.cons" [n,.apply "lx.sort" [zero],c "l2le.nil"]
  let declaration := Pattern.apply "ld.data" [n,c "lctors.nil"]
  let target := Pattern.apply "led.ind" [n,.apply "lx.sort" [.apply "ll.succ" [zero]],c "lectors.nil"]
  fired LeanToLeanExportView.Source.library LeanToLeanExportView.Source.module "LEDecls"
    (.apply "l2le.decls" [environment,.apply "lds.cons" [declaration,c "lds.nil"]])
    (.apply "leds.cons" [target,c "leds.nil"])

#guard emptyDatatype == some (437,.yes)

/-- This MeTTa program contains one top-level evaluation of unit. The
declaration translation processes the remaining program recursively and
produces the empty Lean declaration list. -/
def evaluateUnit : Option (Nat × Verdict) :=
  let program := Pattern.apply "mp.cons" [.apply "md.eval" [c "ma.unit"],c "mp.nil"]
  fired MeTTaToLeanView.Source.library MeTTaToLeanView.Source.module "LDecls"
    (.apply "m2l.decls" [program,program,c "bool.f"]) (c "lds.nil")

#guard evaluateUnit == some (888,.yes)

/-- Close a Megalodon proposition under one translated guard. The reading
uses the primitive kernel's operational interface. The outer rule
recurses on the empty remainder of the guard list. -/
def guardedProposition : Option (Nat × Verdict) :=
  let z := c "nat.z"
  let guardTerm := Pattern.apply "Tm.prim" [z]
  let claim := Pattern.apply "Tm.named" [c "nm.nil"]
  let guards := Pattern.apply "lgs.cons" [guardTerm,c "lgs.nil"]
  fired LeanExportToMegalodonView.Source.library LeanExportToMegalodonView.Source.module "Tm"
    (.apply "lm.close-ctx-prop" [guards,claim])
    (.apply "Tm.all" [.apply "Tp.base" [z],.apply "Tm.imp" [guardTerm,claim]]) .positiveInclusion

private def kernelClauseCount : Option Nat := do
  let e ← (ModuleProgram.read LeanExportToMegalodonView.MegalodonKernel.library
    LeanExportToMegalodonView.MegalodonKernel.module).toOption
  let out ← (e.compileAt (.base "Tm") (e.language.terms.map (·.label))).toOption
  return out.clauses.length

/- At Tm the translation adds 588 clauses to those emitted for its kernel. -/
#guard (do
  let kernel ← kernelClauseCount
  let (clauses,verdict) ← guardedProposition
  return clauses == kernel + 588 && verdict == .yes) == some true

end Mettapedia.GSLT.Compilation.StaticBridgeExecution
