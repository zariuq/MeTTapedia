module

public import Mettapedia.Tools.Formats.MeTTa.NaturalTerms
public import Mettapedia.Validation.MeTTa.Relay.StagedApplication

/-! A staging request names the code tree, its proposed literal
application and the proposed payload type. Literal comparison is
on the received syntax, before semantic decoding can reorder cases. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.StagedApplication

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.Relay.StagedApplication
open Mettapedia.Validation.MeTTa.Relay.StagedApplication
open NaturalTerms NativeSyntax

def source (fuel : Nat) (t : J) : Option Closed := do
  decode 0 (← readTerm .literal fuel t)

def readPlan : Nat → J → Option (Plan Tower.Head 0 × J)
  | 0,_ => none
  | fuel+1,input => do
    match ← expression input with
    | [.str "quote",t] => return (.source (← source fuel t),t)
    | [.str "CodeApp",f,a] =>
      let (op,left) ← readPlan fuel f
      let (arg,right) ← readPlan fuel a
      return (.apply op arg,.arr #[.str "App",left,right])
    | _ => none

inductive Verdict where
  | established
  | changed
  | unresolved

def replay (line : String) : Option Verdict := do
  let j ← (Lean.Json.parse line).toOption
  let [.str "Stage",lv,fuel,u,tree,out,ty] ← expression j | none
  let level ← lv.getNat?.toOption
  let budget ← fuel.getNat?.toOption
  let sort ← u.getNat?.toOption
  let (p,literal) ← readPlan line.utf8ByteSize tree
  let [.str "quote",material] ← expression out | none
  if material != literal then return .changed
  let output ← source line.utf8ByteSize material
  let T ← source line.utf8ByteSize ty
  return if check (.const level) budget sort p output T then .established else .unresolved

end Mettapedia.Tools.Formats.MeTTa.StagedApplication
