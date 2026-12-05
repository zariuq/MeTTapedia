import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEquationDataReads
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaDataCallOnTransform
import Lean.Data.Json

/-! Replay the stated guest fixture over literal atom occurrences.
The oracle is the PeTTa matcher, quote semantics and actual returned word.
It does not read candidate ordinals or equation names from a host trace. -/
open Lean
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.StdLib (parseAtom)
open Mettapedia.Languages.MeTTa.SpaceTheory
open PeTTaQuotedEquationSelection (word)
private def read (s : String) : IO Atom :=
  match parseAtom (.symbol s) with
  | .ok a => pure a
  | .error _ => throw (IO.userError ("bad fixture atom: "++s))

private partial def render : Atom → String
  | .expression xs => "("++String.intercalate " " (xs.map render)++")"
  | .symbol s => s
  | .var s => "$"++s
  | .grounded (.int i) => toString i
  | .grounded _ => "<opaque>"

private def interpret (file : String) : IO Unit := do
  let mut atoms : List Atom := []
  let mut generation := 0
  for line in (← IO.FS.readFile file).splitOn "\n" do
    let l := line.trimAscii.toString
    if l == "" then continue
    unless l.startsWith "!" do throw (IO.userError "expected request")
    match ← read (l.drop 1).toString with
    | .expression [.symbol "add-atom",.symbol "&self",data_] =>
      atoms := atoms++[data_]; generation := generation+1
    | .expression [.symbol "remove-atom",.symbol "&self",data_] =>
      unless atoms.count data_ == 1 do throw (IO.userError "fixture needs a unique removal")
      atoms := atoms.erase data_; generation := generation+1
    | .expression [.symbol "base-size",_] =>
      unless atoms.isEmpty do throw (IO.userError "baseline includes declarations")
    | .expression [.symbol label,.expression [.symbol "collapse",query]] =>
      let (call,limit) := match query with
        | .expression [.symbol "once",q] => (q,true)
        | q => (q,false)
      let .expression (.symbol head :: args) := call | throw (IO.userError "not a call")
      let some result := word atoms head args | throw (IO.userError "unsupported closure producer")
      let used := if limit then result.take 1 else result
      let issued ← used.mapM fun (id,v) => do
        let some data_ := atoms[id]? | throw (IO.userError "dangling citation")
        pure (Json.mkObj [("slot",toJson id),("schema",toJson (render data_)),("value",toJson (render v))])
      IO.println (Json.mkObj [("query",toJson label),("edit",toJson generation),("issued",toJson issued)]).compress
    | _ => throw (IO.userError "unrecognized fixture operation")

/-- A nonquoted selected body declines even when an earlier body is eligible;
a rejected alternative is not silently dropped. The nonselected body in a
different head is not relevant. -/
private def boundaries : IO Unit := do
  let good ← read "(= (generate $x) (quote (rule sample (read (flag $x)) (make (flag dst)))))"
  let other ← read "(= (else $x) (println! forbidden))"
  let bad ← read "(= (generate $x) (println! forbidden))"
  let unsupported ← read "(= (generate $x) (quote (rule sample (take (flag $x)) (make (flag dst)))))"
  let unbound ← read "(= (generate $x) (quote (rule sample (read (flag $x)) (make (flag $y)))))"
  let decode : Atom → Option String
    | .expression [.symbol "flag",.symbol v] => some v
    | _ => none
  let cook := fun atoms => PeTTaQuotedClosure.quotedCall decode atoms "generate" [.symbol "a"]
  let some rules := cook [good,other,good] | throw (IO.userError "lost a good alternative")
  unless rules.map (·.origin)==[0,2] && rules.all (fun r => r.reads==["a"] && r.makes==["dst"]) do
    throw (IO.userError "wrong physical occurrence or bindings")
  unless (cook [good,bad]).isNone && (cook [good,unsupported]).isNone && (cook [unbound]).isNone &&
      (cook [other]).isNone do throw (IO.userError "illegal or unmatched rule silently admitted")
  let plain ← read "(= (generate $x) (rule sample (read (flag $x)) (make (flag dst))))"
  let nowCallable ← read "(= (flag $x) (changed $x))"
  let ask := fun atoms => PeTTaEquationDataBodies.issue atoms "generate" [.symbol "a"]
  -- An authored constructor consults the live program; a quotation does not.
  unless ask [plain,other,good] == word [good,other,good] "generate" [.symbol "a"] &&
      (ask [plain,nowCallable,good]).isNone && (ask [good,nowCallable]).isSome do
    throw (IO.userError "live constructor mistaken for inert data or quotation executed")
  let hash_ := fun _ : String => (0 : Fin 1)
  for n in [0,1,2,3] do
    let some (out,done_) := PeTTaQuotedClosure.saturate hash_ decode [good,good] "generate"
      [.symbol "a"] ["a","a"] n | throw (IO.userError "eligible public request refused")
    unless (out "a").present && (out "dst").present == (n>0) && done_ == (n>1) do
      throw (IO.userError "premature publication or wrong completion bit")
    let some (live,bit) := PeTTaEquationDataBodies.run hash_ decode [plain,other,good] "generate"
      [.symbol "a"] ["a","a"] n | throw (IO.userError "inert authored recipe declined")
    unless ["a","dst","missing"].all (fun k => live k == out k) && bit==done_ do
      throw (IO.userError "admitted constructor and quotation give different closures")

private def surface : IO Unit := do
  let signature ← read "(: mixed-recipe (-> Atom Expression Expression))"
  let eq ← read "(= (mixed-recipe $left $right) (quote (recipe-pair $left $right)))"
  let held ← read "(println! must-stay-held)"
  let strict ← read "(quote (strict value))"
  let value ← read "(recipe-pair (println! must-stay-held) (strict value))"
  let src := [signature,eq,eq]
  let runner := fun atoms => PeTTaDataCallOnTransform.evaluate atoms [] "mixed-recipe" [held,strict]
  unless runner src == some [(1,value),(2,value)] && (runner [eq,eq]).isNone do
    throw (IO.userError "raw vs strict demand changed, or a duplicate source was lost")
  let q ← read "(quote (tag a))"
  let whole ← read "(recipe-pair (quote (tag a)) (strict value))"
  let unwrapped ← read "(recipe-pair (tag a) (strict value))"
  let substituted := fun atoms => PeTTaDataCallOnTransform.evaluate atoms [] "mixed-recipe" [q,strict]
  unless substituted [signature,eq] == some [(1,whole)] && substituted [eq] == some [(0,unwrapped)] do
    throw (IO.userError "quoted argument evaluated under the wrong live declaration")

/-- An entered outer call owns its pending tail. A nested call and a
subsequent outer call use the edited raw catalogue. No source rank is
inferred from either body's returned value. -/
private def retained : IO Unit := do
  let editor ← read "(= (port-origin outer) (quote editor))"
  let kept ← read "(= (port-origin outer) (quote retained))"
  let nested ← read "(= (port-origin inner) (quote nested))"
  let replaced ← read "(= (port-origin outer) (quote replacement))"
  let before := [editor,kept,nested]
  let after := before.erase kept ++ [replaced]
  let some (first::rest) := word before "port-origin" [.symbol "outer"] | throw (IO.userError "no outer offers")
  let some child := word after "port-origin" [.symbol "inner"] | throw (IO.userError "no edited child")
  let some next := word after "port-origin" [.symbol "outer"] | throw (IO.userError "no fresh outer")
  for (stamp,atoms,offers) in [(3,before,[first]),(5,after,child),(3,before,rest),(5,after,next)] do
    let issued ← offers.mapM fun (slot,value) => do
      let some source := atoms[slot]? | throw (IO.userError "missing original")
      return Json.mkObj [("slot",toJson slot),("schema",toJson (render source)),("value",toJson (render value))]
    IO.println (Json.mkObj [("edit",toJson stamp),("issued",toJson issued)]).compress

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected guest request files")
  boundaries
  surface
  if args==["--retained"] then retained else for file in args do interpret file
