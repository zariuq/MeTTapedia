import Mettapedia.Validation.GSLT.RootReplay
import Mettapedia.Validation.GSLT.LazyReplay
import Mettapedia.GSLT.Compilation.EvaluationComparisonTables
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

set_option autoImplicit false

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.PrivateCalls.Source
open Mettapedia.Validation.GSLT
open Mettapedia.Tools.Formats.GSLT
open Mettapedia.GSLT.Compilation.PrivateCalls.Source.ScopedRootRules
open Mettapedia.GSLT.Compilation.EvaluationComparison
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open LanguageDef.WellSorted (FreeTypeContext)

#module_tree "../examples/evaluation/MegalodonConversion.module" as Megalodon

private def tm : TypeExpr := .base "Tm"
private def tp : TypeExpr := .base "Tp"
private def prop : Pattern := .apply "Prop" []
private def lam (type body : Pattern) := Pattern.apply "Lam" [type, .lambda none body]
private def typeLam (body : Pattern) := Pattern.apply "TypeLam" [.lambda none body]
private def identity := lam prop (.bvar 0)

-- Type substitution crosses a term binder and preserves local type and term indices.
private def typeSource := Pattern.apply "TypeApp"
  [typeLam (lam (.bvar 0) (typeLam (lam (.apply "Arr" [.bvar 2, .bvar 0]) (.bvar 2)))), prop]
private def typeTarget := lam prop (typeLam (lam (.apply "Arr" [prop, .bvar 0]) (.bvar 2)))

-- Term substitution crosses a type binder while leaving its type annotation intact.
private def termSource := Pattern.apply "App" [lam prop (typeLam (lam (.bvar 0) (.bvar 2))), identity]
private def termTarget := typeLam (lam (.bvar 0) identity)

private def externalContext : FreeTypeContext :=
  FreeTypeContext.ofList [("d",.base "Name"),("p",.base "Index")]

private def namedTerm := Pattern.apply "Named" [.fvar "d"]
private def primitiveTerm := Pattern.apply "Prim" [.fvar "p"]
private def externalSource := Pattern.apply "App"
  [lam prop (.apply "Imp" [namedTerm,.bvar 0]),primitiveTerm]
private def externalTarget := Pattern.apply "Imp" [namedTerm,primitiveTerm]

-- These two raw shapes distinguish a wrong local sort from an inapplicable rule.
private def illSorted := Pattern.apply "TypeApp" [typeLam (lam (.bvar 0) (.bvar 1)), prop]
private def noStep := Pattern.apply "App" [typeLam (lam (.bvar 0) (.bvar 0)), identity]

private def weakened : RewriteRule :=
  ⟨"weakened-capture", [("body",tm)], [], lam prop (.fvar "body"),
    lam prop (typeLam (.fvar "body")), none⟩

private def twoBinders : RewriteRule :=
  let shape := typeLam (lam prop (.fvar "body"))
  RewriteRule.mk "two-binder-capture" [("body",tm)] [] shape shape none

private def literalBinder : RewriteRule :=
  ⟨"literal-binder", [], [], identity, identity, none⟩

private def repeated : RewriteRule :=
  let shape := lam prop (.fvar "body")
  RewriteRule.mk "repeated-capture" [("body",tm)] [] (.apply "Imp" [shape,shape]) shape none

example : captureLocals [tm,tp] [tp] = some [1] := rfl
example : captureLocals [tm,tp] [tm] = none := rfl

private def caseLine (language : LanguageDef.Source) (label : String) (source target : Pattern)
    (free : FreeTypeContext := .empty) : Except String String := do
  let subject ← input language tm source free
  let cases ← language.rewrites.zipIdx.flatMapM fun (rule,ordinal) => do
    let plan ← compile language rule
    (matchRule rule source).mapM fun capture => do
      let some result := ruleReduct? rule capture | throw "reference rule failed to construct its reduct"
      unless result == target do throw s!"{label}: source reduction changed the binding structure"
      let proof ← plan.expectedEvidence ordinal capture free
      return (← input language tm result free, proof)
  let [(result, proof)] := cases | throw s!"{label}: expected exactly one reference root firing"
  return String.intercalate "\t" [label, subject, result, proof]

private def noStepLine (language : LanguageDef.Source) (label : String) (source : Pattern) :
    Except String String := do
  unless (language.rewrites.flatMap (fun rule => matchRule rule source)).isEmpty do
    throw s!"{label}: the reference accepted the negative control"
  return String.intercalate "\t" [label, ← input language tm source, "-", "-"]

private def replay (language : LanguageDef.Source) (case_ : Lean.Json) (source target : Pattern)
    (free : FreeTypeContext := .empty) : Except String Unit := do
  let (value,proof) ← ScopedEvaluationWire.readSingle case_
  let checked ← RootReplay.check language .empty tm source value proof free
  unless checked.target == target do throw "the checked step did not recover the source target"
  let .apply label captures := proof | throw "no capture constructor in the root proof"
  let wrongCaptureOrder := Pattern.apply label captures.reverse
  if (RootReplay.check language .empty tm source value wrongCaptureOrder free).isOk then
    throw "the checker accepted reordered captures"
  let wrongResult := Pattern.apply "PcCtor7" [.apply "PcCtor0" [],.apply "PcBinder" [.bvar 0]]
  if (RootReplay.check language .empty tm source wrongResult proof free).isOk then
    throw "the checker accepted a different reduct at the same sort"
  if source == externalSource && (RootReplay.check language .empty tm source value proof).isOk then
    throw "the checker accepted the external names in an empty context"

private def applyTerm (f x : Pattern) := Pattern.apply "App" [f,x]
private def applyType (f : Pattern) := Pattern.apply "TypeApp" [f,prop]
private def imp (a b : Pattern) := Pattern.apply "Imp" [a,b]
private def named (n : String) := Pattern.apply "Named" [.fvar n]

private def replayComparison (packets : Lean.Json) : Except String Unit := do
  let frozen := fun rows => Theory.read Megalodon.library Megalodon.document "Computation" "Conversion" "WeakHead"
    (fun rel => Tables.table rel rows)
  let S ← frozen []
  let free := FreeTypeContext.ofList [("d",.base "Name"),("e",.base "Name"),("o",.base "Name")]
  let p := imp (named "d") (named "d")
  let left := applyTerm (named "d") p
  let right := applyTerm (named "e") (imp (named "e") (named "e"))
  let under := applyType (applyTerm identity (named "d"))
  for (label,subject) in [("head-value",p),("head-nested",applyType left),
      ("head-failed-resume",applyTerm p identity),("head-contract",under)] do
    let (_,trace) ← HeadReplay.check S free subject (← packets.getObjVal? label)
    if label == "head-contract" then
      let .apply "PcHeadFire" [before,after,proof,stack,.apply "PcEnd" []] := trace
        | throw "the strict field did not report its contraction"
      let sourceObject ← ScopedEvaluationWire.term S.program.presentation before
      let frames ← HeadReplay.readFrames S stack
      let checked ← RootReplay.check S.program.presentation .empty tm sourceObject after proof free
      unless plug sourceObject frames == under && plug checked.target frames == applyType (named "d") do
        throw "the beta event did not occur at the stated position"
    else unless trace == .apply "PcEnd" [] do throw "unexpected computation event"
  let row := fun n rank => Tables.Row.mk "defined" rank [.fvar n,identity]
  let twice := [row "d" 404,row "e" 4294967300,
    Tables.Row.mk "defined" 14 [.fvar "e",lam prop p]]
  for (label,rev,rows,side) in [
      ("lazy-later",9,twice,LazyReplay.Side.right),
      ("lazy-reverse",10,[row "d" 4294967300,row "e" 404],.left),
      ("lazy-tie",11,[row "d" 404,row "e" 404],.left),
      ("lazy-only",12,[row "e" 910],.right)] do
    let model ← frozen rows
    let packet ← packets.getObjVal? label
    let result ← LazyReplay.checkResume model free left right 7 rev packet
    unless result.side == side do throw "unexpected ranked side"
    if (LazyReplay.checkResume model free left right 7 (rev+1) packet).isOk then
      throw "a read was accepted in a different revision"
    if (LazyReplay.checkResume model free left right 8 rev packet).isOk then
      throw "a read was accepted for a different snapshot owner"
  let wrong ← frozen [row "d" 404,row "e" 4294967301]
  if (LazyReplay.checkResume wrong free left right 7 9 (← packets.getObjVal? "lazy-later")).isOk then
    throw "the checker accepted a different declaration rank"

private def replayFile (language : LanguageDef.Source) (file : System.FilePath) : IO Unit := do
  let packets ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  IO.ofExcept (do
    replay language (← packets.getObjVal? "type-beta") typeSource typeTarget
    replay language (← packets.getObjVal? "term-beta") termSource termTarget
    replay language (← packets.getObjVal? "external-beta") externalSource externalTarget externalContext)
  IO.println "Lean replay checked all three native root receipts and refused altered captures, targets and context"
  if (packets.getObjVal? "head-value").isOk then
    IO.ofExcept (replayComparison packets)
    IO.println "Lean replay checked the stopped continuations and ranked definition returns"

def main (args : List String) : IO Unit := do
  let folder :: tasks := args | throw (IO.userError "expected an output directory")
  let some document := Megalodon.document.atTheory (some "Computation")
    | throw (IO.userError "cannot select Megalodon's authored computation")
  let language ← IO.ofExcept ((LanguageDef.ModuleSource.elaborate Megalodon.library document).mapError reprStr)
  let file := System.FilePath.mk folder
  if tasks == ["readback"] then
    replayFile language (file / "WeakHead.json")
    return
  unless tasks.isEmpty do throw (IO.userError "expected readback or no operation")
  let (program, cases, limits) ← IO.ofExcept (do
    unless language.rewrites.map (·.name) == ["Beta", "TypeBeta"] do
      throw "the authored computation inventory changed"
    let program ← rootProgram language
    let first ← caseLine language "type-beta" typeSource typeTarget
    let second ← caseLine language "term-beta" termSource termTarget
    unless (input language tm illSorted).isOk == false do throw "the wrong binder sort was admitted"
    let some typeBeta := language.rewrites[1]? | throw "missing type beta"
    if (compile language { typeBeta with typeContext := [("argument",tm)] }).isOk then
      throw "the wrong declared argument type was admitted"
    if (compile language { typeBeta with typeContext := typeBeta.typeContext ++ [("ghost",tp)] }).isOk then
      throw "a declaration with no source capture was admitted"
    if (compile language { weakened with right := prop }).isOk then
      throw "a result of the wrong sort was admitted"
    if (compile language { weakened with left := .apply "Lam" [prop,.fvar "body"] }).isOk then
      throw "a bare variable in a binder field was admitted"
    if (compile language { weakened with left := lam (.fvar "body") (.fvar "body") }).isOk then
      throw "one capture was admitted at two different sorts"
    let captured ← compile language weakened
    let paired ← compile language twoBinders
    let literal ← compile language literalBinder
    let inert ← noStepLine language "no-step" noStep
    let limits := [("weakened-capture",captured.paper 0),("two-binder-capture",paired.paper 0),
      ("literal-binder",literal.paper 0)]
    return (program, [first, second, inert], limits))
  IO.FS.writeFile (file / "scoped-roots.tcalc") program
  IO.FS.writeFile (file / "scoped-roots.tsv") (String.intercalate "\n" cases ++ "\n")
  let external ← IO.ofExcept (caseLine language "external-beta" externalSource externalTarget externalContext)
  IO.FS.writeFile (file / "scoped-external.tsv") (external ++ "\n")
  for entry in limits do
    IO.FS.writeFile (file / (entry.1 ++ ".tcalc")) (paperProgram [entry.2])
  let nonlinear := LanguageDef.Source.ofRows language.name language.types language.terms language.equations [repeated]
  let repeatedProgram ← IO.ofExcept (rootProgram nonlinear)
  let otherBody := lam prop (.apply "Imp" [.bvar 0,.bvar 0])
  let hit ← IO.ofExcept (caseLine nonlinear "same-capture"
    (.apply "Imp" [identity,identity]) identity)
  let miss ← IO.ofExcept (noStepLine nonlinear "different-captures" (.apply "Imp" [identity,otherBody]))
  IO.FS.writeFile (file / "repeated-capture.tcalc") repeatedProgram
  IO.FS.writeFile (file / "repeated-capture.tsv") (hit ++ "\n" ++ miss ++ "\n")
