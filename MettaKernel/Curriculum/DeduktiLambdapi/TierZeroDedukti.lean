import Mettapedia.Logic.TierZero.Adequacy.Dedukti
import Mettapedia.GSLT.Dedukti.Render

/-! A dependent identity whose body changes type by the single declared rule
`P x ⟶ Q x`. The output is rendered from the terms checked by the three machines. -/

open Mettapedia.GSLT.LanguageDef LF LFProfile
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.TierZero Scoped Adequacy.Dedukti

private def a : Term := .con "A"
private def familyType : Term := .pi a (.srt .type)
private def pred (i : Nat) : Term := .app (.con "P") (.var i)
private def out (i : Nat) : Term := .app (.con "Q") (.var i)
private def signature : LFTyping.Sig := [.const "A" (.srt .type),.const "P" familyType,.const "Q" familyType]
private def rewrite : RewriteRule := ⟨pred 0,out 0⟩
private abbrev T (rules : List RewriteRule) := theory standardLF signature rules
private def goalType := Term.pi a (.pi (pred 0) (out 1))
private def goalBody := Term.lam a (.lam (pred 0) (.var 0))

private def graph (rules : List RewriteRule) (innerVar : Nat) : Graph (T rules) :=
  let c := [a]
  let d := [pred 0,a]
  let node := fun (Γ : List Term) (r : Rule) (ps : List Nat) => (Reason.applyRule r,Γ,ps.map Kid.node)
  [node [] (.constant "A") [],                            -- 0
   node c (.constant "P") [], (.localAt 0,c,[]),
   node c (.app (.con "P") (.var 0) a (.srt .type)) [1,2],  -- 3
   node d (.constant "Q") [], (.localAt 1,d,[]),
   node d (.app (.con "Q") (.var 1) a (.srt .type)) [4,5],  -- 6
   (.localAt innerVar,d,[]),
   node d (.rewrite .hole 0 [.var 1]) [],
   node d (.conversion (.var 0) (pred 1) (out 1) .type) [7,8,6],
   node c (.lam (pred 0) (.var 0) (out 1) typeTypeType) [3,6,9],
   node c (.pi (pred 0) (out 1) typeTypeType) [3,6],
   node [] (.lam a (.lam (pred 0) (.var 0)) (.pi (pred 0) (out 1)) typeTypeType) [0,11,10]]

private def frameRow (t : Scoped.Theory) [DecidableEq t.Decl] [DecidableEq t.J]
    (cache : List (Sequent t)) (row : Node (presentation t)) : Option (List (Sequent t)) := do
  let (_,g) ← (presentation t).inst row.1 row.2.1
  let calls ← row.2.2.mapM fun k => match k with
    | .node i => some [Frames.Command.enter (.citation i),.ret]
    | .hyp _ => none
  let tape := .enter (.inference row.1) :: (calls.flatten ++ [.ret,.ret])
  guard (Frames.exec (T := t) cache [[g]] tape = some [])
  return cache ++ [g]

private def checkAll (rules : List RewriteRule) (i : Nat) (body : Term := goalBody) (ty : Term := goalType) : Bool × Bool × Bool :=
  let t := T rules
  let g := graph rules i
  let goal : Sequent t := ([],.typing body ty)
  let root := Kid.node 12
  let rows := Flat.install t (Flat.keysOf t g)
  (checkGraph [] g root goal,
   check (P := Flat.machine rows) [] (Flat.code rows (Flat.emit t 0 g)) root goal,
   ((g.foldlM (frameRow t) []).bind (fun c => c[12]?)) == some goal)

private def source (rules : List RewriteRule) (body : Term) : String :=
  Render.declaration false "A" (.srt .type) ++ Render.declaration true "P" familyType ++
  Render.declaration false "Q" familyType ++ String.join (rules.map (Render.rule ["z"])) ++
  Render.renderDefinition "cast" goalType body

private partial def decodeTerm (json : Lean.Json) : Option Term := do
  match (← json.getArr?.toOption).toList with
  | [.str "type"] => pure (.srt .type)
  | [.str "kind"] => pure (.srt .kind)
  | [.str "var",i] => pure (.var (← i.getNat?.toOption))
  | [.str "con",.str n] => pure (.con n)
  | [.str "app",f,x] => pure (.app (← decodeTerm f) (← decodeTerm x))
  | [.str "pi",a,b] => pure (.pi (← decodeTerm a) (← decodeTerm b))
  | [.str "lam",a,b] => pure (.lam (← decodeTerm a) (← decodeTerm b))
  | _ => none

/-- The selected module interface fixes its declaration order, definable
symbol and licensed rule. The observed root is decoded from the native parser.
The witness checker compares that root to the proof's actual output. -/
private def replaySource (json : Lean.Json) : Option (Bool × Bool × Bool) := do
  let aDecl :: pDecl :: qDecl :: rest := (← json.getArr?.toOption).toList | none
  for (decl,role,name,ty) in [(aDecl,"static","A",Term.srt .type),
      (pDecl,"definable","P",familyType),(qDecl,"static","Q",familyType)] do
    let #[.str tag,.str sym,t] ← decl.getArr?.toOption | none
    guard (role == tag && name == sym && decide ((← decodeTerm t) = ty))
  let (rules,defn) ← match rest with
    | [defn] => pure ([],defn)
    | [decl,defn] => do
      let #[.str "rules",r] ← decl.getArr?.toOption | none
      let #[.str "rewrite",n,lhs,rhs] ← r.getArr?.toOption | none
      let candidate : RewriteRule := ⟨← decodeTerm lhs,← decodeTerm rhs⟩
      guard ((← n.getNat?.toOption) == 1 && decide (candidate = rewrite))
      pure ([candidate],defn)
    | _ => none
  let #[.str "definition",.str "cast",ty,body] ← defn.getArr?.toOption | none
  return checkAll rules 0 (← decodeTerm body) (← decodeTerm ty)

def main (args : List String) : IO Unit := do
  if let ["read",file] := args then
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
    unless replaySource j == some (true,true,true) do throw (IO.userError "declaration history or proof refused")
    IO.println "Native Dedukti source retained its licensed rule, de Bruijn scope, term and type in all three presentations"
    return
  let [dir] := args | throw (IO.userError "expected output directory")
  for (rules,i,expected) in [([rewrite],0,true),([],0,false),([rewrite],1,false)] do
    unless checkAll rules i == (expected,expected,expected) do
      throw (IO.userError s!"unexpected DAG/flat/frame verdict for {rules.length} rules and local {i}")
  for (name,src) in [("licensed",source [rewrite] goalBody),("omitted",source [] goalBody),
      ("wrong_body",source [rewrite] (.lam a (.lam (pred 0) (.var 1)))),
      ("bad_rule",source [⟨pred 0,.var 0⟩] goalBody)] do
    IO.FS.writeFile (System.FilePath.mk dir / (name ++ ".dk")) src
  IO.println "Dedukti dependent conversion: three presentations accepted; missing rule and wrong local refused"
