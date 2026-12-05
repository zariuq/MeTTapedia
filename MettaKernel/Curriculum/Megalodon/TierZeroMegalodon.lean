import Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest
import Lean.Data.Json

/-! Replay the selected SetMM import specimen using the primitive types from
the independently selected upstream inventory and proof rows from stock
-sexprinfo. This readout covers a direct KNOWN proof of a named proposition.
The host checks the authority manifest pin before supplying its grants. -/
open Mettapedia.Languages.Megalodon MathdataKernel NativeAdmission BorrowedProofCursor
open Mettapedia.Logic.TierZero Scoped Adequacy.MegalodonManifest
open Lean (Json)

private partial def readType (j : Json) : Option Tp := do
  match (← j.getArr?.toOption).toList with
  | [.str "PROP"] => pure .prop
  | [.str "SET"] => pure (.base 0)
  | [.str "AR",x,y] => return .arr (← readType x) (← readType y)
  | _ => none

private def field (j : Json) (name : String) := (j.getObjVal? name).toOption
private def atom (j : Json) := j.getStr?.toOption

private def primAlias (j : Json) : Option Item := do
  let #[id,i,ty] ← j.getArr?.toOption | none
  return .definition (← atom id) (← readType ty) (.prim (← i.getNat?.toOption))

private def checkRoot (env : Environment) (proofId : String) (goal : Tm) : Bool × Bool × Bool :=
  let t := theory env
  let j : Judgment := ⟨⟨0,[],[]⟩,goal⟩
  let tag : Nat × Witness := (8,.known proofId)
  let r : Reason t.Rule := .applyRule (tag,[],j)
  let g : Graph t := [(r,[],[])]
  let target : Sequent t := ([],j)
  let rows := Flat.install t (Flat.keysOf t g)
  (checkGraph [] g (.node 0) target,
   check (P := Flat.machine rows) [] (Flat.code rows (Flat.emit t 0 g)) (.node 0) target,
   decide (Frames.exec (T := t) [] [[target]] [.enter (.inference r),.ret,.ret] = some []))

private def observations (wire : Json) : Option (List (Bool × Bool × Bool)) := do
  let types ← (← (← field wire "types").getArr?.toOption).toList.mapM readType
  let aliases ← (← (← field wire "aliases").getArr?.toOption).toList.mapM primAlias
  let #[id,claim] ← (← field wire "granted").getArr?.toOption | none
  let id ← atom id
  let claim := Tm.named (← atom claim)
  let initial : Environment := {primitives := types}
  let authority : Authority := ⟨.setmm,[],[⟨id,claim⟩]⟩
  let imports := aliases ++ [.known id claim]
  let m : Manifest := ⟨authority,initial,imports⟩
  let env ← resolve m .setmm imports 8
  let srcGoal ← atom (← field wire "goal")
  let proof ← atom (← field wire "known")
  let target ← normalize env 8 (.named srcGoal)
  guard ((resolve m .hf imports 8).isNone && (resolve m .setmm aliases 8).isNone)
  guard (inferProof env 8 0 [] [] (.known proof) = some target)
  return [checkRoot env proof target, checkRoot env "absent" target,
          checkRoot env proof (.imp target target)]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected selected SetMM readout")
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  unless observations j == some [(true,true,true),(false,false,false),(false,false,false)] do
    throw (IO.userError "SetMM manifest, native root or proof observation refused")
  IO.println "SetMM: scoped DAG, installed flat and frames checked the stock KNOWN root; alien grant and altered root refused"
