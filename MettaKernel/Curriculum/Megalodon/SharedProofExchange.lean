import Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest
import Lean.Data.Json

/-! Source adapter for monomorphic stock Megalodon proof terms. Each prior
definition and theorem must be admitted in document order without axiom grants.
Proof sharing is indexed by the entire binder context and the proof term. -/
open Lean (Json toJson)
open Mettapedia.Languages.Megalodon MathdataKernel BorrowedProofCursor NativeAdmission
open Mettapedia.Logic.TierZero Scoped Adequacy.MegalodonManifest

namespace MegalodonShared

private partial def tp (j : Json) : Option Tp := do
  match (← j.getArr?.toOption).toList with
  | [.str "PROP"] => pure .prop
  | [.str "SET"] => pure (.base 0)
  | [.str "AR",a,b] => return .arr (← tp a) (← tp b)
  | _ => none

private partial def term (j : Json) : Option Tm := do
  match (← j.getArr?.toOption).toList with
  | [.str "DB",i] => return .db (← i.getNat?.toOption)
  | [.str "TMH",s] => return .named (← s.getStr?.toOption)
  | [.str "AP",a,b] => return .app (← term a) (← term b)
  | [.str "IMP",a,b] => return .imp (← term a) (← term b)
  | [.str "ALL",a,b] => return .all (← tp a) (← term b)
  | [.str "LAM",a,b] => return .lam (← tp a) (← term b)
  | _ => none

private partial def proof (j : Json) : Option Pf := do
  match (← j.getArr?.toOption).toList with
  | [.str "HYP",i] => return .hyp (← i.getNat?.toOption)
  | [.str "KNOWN",s] => return .known (← s.getStr?.toOption)
  | [.str "PTMAP",p,t] => return .termApp (← proof p) (← term t)
  | [.str "PPFAP",p,q] => return .proofApp (← proof p) (← proof q)
  | [.str "TLAM",a,p] => return .termLam (← tp a) (← proof p)
  | [.str "PLAM",a,p] => return .proofLam (← term a) (← proof p)
  | _ => none

private def tag (s : String) (xs : List Json) : Json := .arr ((.str s :: xs).toArray)

private def tpJ : Tp → Json
  | .prop => tag "PROP" []
  | .base i => if i == 0 then tag "SET" [] else tag "BASE" [toJson i]
  | .arr a b => tag "AR" [tpJ a,tpJ b]
  | .var i => tag "TVAR" [toJson i]
  | .all a => tag "TPALL" [tpJ a]

private def tmJ : Tm → Json
  | .db i => tag "DB" [toJson i]
  | .named n => tag "TMH" [.str n]
  | .prim i => tag "PRIM" [toJson i]
  | .app a b => tag "AP" [tmJ a,tmJ b]
  | .imp a b => tag "IMP" [tmJ a,tmJ b]
  | .all t b => tag "ALL" [tpJ t,tmJ b]
  | .lam t b => tag "LAM" [tpJ t,tmJ b]
  | .typeApp a t => tag "TPAP" [tmJ a,tpJ t]
  | .typeLam a => tag "TPLAM" [tmJ a]
  | .typeAll a => tag "TPALL" [tmJ a]

private def pfJ : Pf → Json
  | .hyp i => tag "HYP" [toJson i]
  | .known n => tag "KNOWN" [.str n]
  | .gpa n => tag "GPA" [.str n]
  | .termApp p t => tag "PTMAP" [pfJ p,tmJ t]
  | .proofApp p q => tag "PPFAP" [pfJ p,pfJ q]
  | .termLam t p => tag "TLAM" [tpJ t,pfJ p]
  | .proofLam t p => tag "PLAM" [tmJ t,pfJ p]
  | .typeApp p t => tag "PTPAP" [pfJ p,tpJ t]
  | .typeLam p => tag "PTPLAM" [pfJ p]

private structure Row where
  proof : Pf
  goal : Judgment
  witness : Witness
  premises : List Judgment
  parents : List Nat

private abbrev fuel := 128
private abbrev emptyCtx : ProofJudgment.Context := ⟨0, [], []⟩
private def synth (env : Environment) (ctx : ProofJudgment.Context) (p : Pf) :=
  inferProof env fuel ctx.typeDepth ctx.terms ctx.hypotheses p

private def decompose (env : Environment) (ctx : ProofJudgment.Context) (p : Pf) :
    Option (Witness × List Pf) := do
  match p with
  | .hyp i => return (.hyp i, [])
  | .known id => return (.known id, [])
  | .termLam _ b => return (.termLam, [b])
  | .proofLam t b => return (.proofLam t, [b])
  | .termApp p t =>
    let .all d b ← synth env ctx p | none
    return (.termApp t d b, [p])
  | .proofApp p q =>
    let .imp d _ ← synth env ctx p | none
    return (.proofApp d, [p,q])
  | _ => none

private partial def compile (env : Environment) (ctx : ProofJudgment.Context) (p : Pf)
    (rs : Array Row) : Option (Array Row × Nat) := do
  if let some i := rs.findIdx? (fun r => r.goal.context == ctx && r.proof == p) then
    return (rs,i)
  let goal : Judgment := ⟨ctx, ← synth env ctx p⟩
  let (w,children) ← decompose env ctx p
  let needs ← requirements env fuel w goal
  guard (children.length == needs.length)
  let mut table := rs
  let mut parents := #[]
  for (sub,need) in children.zip needs do
    let (next,i) ← compile env need.context sub table
    guard ((← next[i]?).goal == need)
    table := next
    parents := parents.push i
  return (table.push ⟨p,goal,w,needs,parents.toList⟩,table.size)

private def rebuild (rule : Witness) (g : Judgment) (ps : List Pf) : Option Pf := do
  match rule, ps with
  | .known n,[] => return .known n
  | .hyp n,[] => return .hyp n
  | .termApp t ..,[p] => return .termApp p t
  | .proofApp _,[p,q] => return .proofApp p q
  | .termLam,[p] =>
    let .all d _ := g.proposition | none
    return .termLam d p
  | .proofLam t,[p] => return .proofLam t p
  | _,_ => none

private def why (env : Environment) (r : Row) : Reason (theory env).Rule :=
  .applyRule ((fuel,r.witness),r.premises,r.goal)

private def kids (xs : List Kid) : Option (List Nat) :=
  xs.mapM fun k => match k with | .node i => some i | _ => none

private def recover (env : Environment) : Reason (theory env).Rule → Option (Witness × Judgment)
  | .applyRule ((_,w),_,j) => some (w,j)
  | _ => none

private def exec (env : Environment) (rs : Array Row) (root : Nat) (target : Judgment)
    (b : Backend) : Option Pf := do
  let t := theory env
  let graph : Graph t := rs.toList.map fun r => (why env r,[],r.parents.map .node)
  let mut instructions : Array ((Witness × Judgment) × List Nat) := #[]
  match b with
  | .dag =>
    guard (checkGraph [] graph (.node root) ([],target))
    for n in graph do instructions := instructions.push (← recover env n.1, ← kids n.2.2)
  | .flat =>
    let keys := Flat.keysOf t graph
    let image := Flat.install t keys
    let tape := Flat.emit t 0 graph
    guard (check (P := Flat.machine image) [] (Flat.code image tape) (.node root) ([],target))
    for cmd in tape do
      let key ← keys[cmd.1]?
      instructions := instructions.push (← recover env key.1, ← kids cmd.2)
  | .frames =>
    let mut cache : List (Sequent t) := []
    for r in rs do
      let code : List (Frames.Command t.Rule) := [.enter (.inference (why env r))] ++
        (r.parents.flatMap (fun i => [.enter (.citation i), .ret])) ++ [.ret,.ret]
      guard (Frames.exec (T := t) cache [[([],r.goal)]] code == some [])
      let is := code.filterMap fun c => match c with | .enter (.citation i) => some i | _ => none
      let some (.enter (.inference reason)) := code.head? | none
      instructions := instructions.push (← recover env reason, is)
      cache := cache ++ [([],r.goal)]
    guard (cache[root]? == some ([],target))
  let mut ps : Array Pf := #[]
  for (r,((w,g),is)) in rs.zip instructions do
    let rebuilt ← rebuild w g (← is.mapM fun i => ps[i]?)
    guard (rebuilt == r.proof)
    ps := ps.push rebuilt
  ps[root]?

private def checkSource (wire : Json) : Option Json := do
  let mut env : Environment := {}
  let mut results := #[]
  for item in ← wire.getArr?.toOption do
    match (← item.getArr?.toOption).toList with
    | [.str "DEF",.str id,t,v] =>
      env ← admit ⟨.setmm,[],[]⟩ fuel env (.definition id (← tp t) (← term v))
    | [.str "THM",.str id,t,p] =>
      let goal ← term t
      let original ← proof p
      let (rs,root) ← compile env emptyCtx original #[]
      let target : Judgment := ⟨emptyCtx, ← normalize env fuel goal⟩
      let mut returned := #[]
      for b in [Backend.dag,.flat,.frames] do
        let actual ← exec env rs root target b
        guard (actual == original)
        returned := returned.push (pfJ actual)
      let citations := rs.toList.flatMap (·.parents)
      let shared := citations.eraseDups.filter (fun i => (citations.filter (· == i)).length > 1)
      for parent in shared do
        let some atRow := rs.findIdx? (fun r => r.parents.contains parent) | none
        let bad := rs.modify atRow (fun r => {r with parents := r.parents.map (fun k => if k == parent then rs.size else k)})
        for b in [Backend.dag,.flat,.frames] do guard ((exec env bad root target b).isNone)
        let some old := (List.range atRow).find? (fun i => (rs[i]?).map (·.goal) != (rs[parent]?).map (·.goal)) | none
        let wrong := rs.modify atRow (fun r => {r with parents := r.parents.map (fun k => if k == parent then old else k)})
        for b in [Backend.dag,.flat,.frames] do guard ((exec env wrong root target b).isNone)
      results := results.push (Lean.Json.mkObj [("returned", .arr returned),("rows",toJson rs.size),
        ("premises",toJson citations.length),("repeated", toJson (citations.length - citations.eraseDups.length)),
        ("sharedNodes", toJson shared)])
      env ← admit ⟨.setmm,[],[]⟩ fuel env (.theorem_ id goal original)
    | _ => none
  return .arr results

def run (args : List String) : IO Unit := do
  let [source,out] := args | throw (IO.userError "expected ROWS.json RETURNS.json")
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile source))
  let some r := checkSource j | throw (IO.userError "stock term, proof, sharing or declaration refused")
  IO.FS.writeFile out (r.compress ++ "\n")

end MegalodonShared

def main := MegalodonShared.run
