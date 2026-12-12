module

public meta import Lean.Elab.Command
meta import Lean.Meta.Match.Match

/-! Give a reusable constructor matcher an explicit public name for modular callers. -/

public meta section

namespace Mettapedia.Tools

open Lean Meta Elab Command

/-- Publish the exhaustive constructor matcher used by a derived operation.
The compiler can then reuse it in private implementation code. -/
elab "expose_constructor_matcher " id:ident matcher:str : command => do
  let definition ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  let name := (← getCurrNamespace) ++ matcher.getString.toName
  let subject ← withFreshMacroScope do
    pure (addMacroScope (← getEnv).mainModule `x (← getCurrMacroScope))
  liftTermElabM do
    let input ← getConstInfoInduct definition
    unless input.levelParams.isEmpty && input.numParams == 0 && input.numIndices == 0 do
      throwErrorAt id "expected an inductive with no parameters, indices or universe arguments"
    let alternatives ← input.ctors.mapM fun constructor => do
      let info ← getConstInfoCtor constructor
      forallTelescope info.type fun fields _ => do
        let locals ← fields.toList.mapM fun field => withFreshMacroScope do
          let label := addMacroScope (← getEnv).mainModule `a (← getCurrMacroScope)
          return (← field.fvarId!.getDecl).setUserName label
        let patterns := [.ctor constructor [] [] (fields.toList.map fun field => .var field.fvarId!)]
        return { ref := id, fvarDecls := locals, patterns : Match.AltLHS }
    let type := Expr.forallE subject (mkConst definition) (mkConst ``Nat) .default
    let result ← Match.mkMatcher {
      matcherName := name
      matchType := type
      discrInfos := #[{}]
      lhss := alternatives
    }
    unless result.counterExamples.isEmpty && result.unusedAltIdxs.isEmpty do
      throwErrorAt id "constructor alternatives did not form an exhaustive matcher"
    unless result.matcher.getAppFn.constName? == some name do
      throwErrorAt matcher "the compiler already uses a different name for this matcher"
    result.addMatcher

end Mettapedia.Tools
