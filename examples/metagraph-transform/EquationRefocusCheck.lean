import Mettapedia.Languages.MeTTa.EquationKernel.Refocusing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusOrder
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.EquationRefocusCost

/-! Compare the selected path, skipped prefix and cost across an edit.
The complete postorder enumeration never uses the saved focus. -/
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.EquationKernel (Context)
open Mettapedia.Languages.MeTTa.ContextualTransform.OperandPositions (value read?)
open EquationRefocus

private def locate : Tree → Path → Option (Shell × Tree)
  | t,[] => some (.hole,t)
  | .leaf _,_::_ => none
  | .node h xs,i::p => do
    let c ← xs[i]?
    let (inner,hit) ← locate c p
    return (.underLink h (xs.take i) inner (xs.drop (i+1)),hit)

private def leaves : List Tree := [.leaf [],.leaf [false],.leaf [true]]
private def small : List Tree := leaves ++ ([.node [] [],.node [true] []] : List Tree) ++
  (leaves.flatMap fun a => leaves.map fun b => .node [false] [a,b])
private def inputs : List Tree := small ++ small.flatMap (fun x => small.map (fun y => .node [false] [x,y]))
private def test : Tree → Bool
  | .leaf [true] | .node [] [] => true
  | _ => false
private def dynamic : RulePositions.Policy := fun _ (xs : List Tree) i =>
  if i=0 then match xs[1]? with
    | some (Mettapedia.Algorithms.Compression.FramedTree.Tree.leaf []) => true
    | _ => false
  else true

private def valid (m : RulePositions.Policy) : Shell → Tree → Tree → Bool
  | .hole,_,_ => true
  | .underLink h l c r,t,u =>
    (List.range (l.length+1)).all (fun i => m h (l++c.fill t::r) i == m h (l++c.fill u::r) i) && valid m c t u

private def stack : Shell → List EquationRefocusCursor.Layer → List EquationRefocusCursor.Layer
  | .hole,acc => acc
  | .underLink h l c r,acc => stack c (⟨h,l,r⟩::acc)

private structure Run where
  terminal : Tree
  checks : Nat
  firings : Nat
  pops : Nat

private def coldRun : Nat → Tree → Option Run
  | 0,_ => none
  | n+1,t => do
    let s := seek RulePositions.anywhere EquationRefocusCost.rootRedex t
    match s.found with
    | none => return ⟨t,s.checks,0,0⟩
    | some p =>
      let some (.node [] [child]) := part? t p | none
      let next ← replace? t p child
      let later ← coldRun n next
      return {later with checks := s.checks+later.checks, firings := later.firings+1}

private def cursorRun : Nat → List EquationRefocusCursor.Layer → Tree → Option Run
  | 0,_,_ => none
  | n+1,parents,t => do
    let s := EquationRefocusCursor.continueAt RulePositions.anywhere EquationRefocusCost.rootRedex parents t
      (seek RulePositions.anywhere EquationRefocusCost.rootRedex t)
    match s.hit with
    | none => return ⟨(EquationRefocusCursor.assemble parents .hole).fill t,s.checks,0,s.pops⟩
    | some (saved,base,path) =>
      let (context,.node [] [child]) ← locate base path | none
      let later ← cursorRun n (stack context saved) child
      return {later with checks := s.checks+later.checks, firings := later.firings+1, pops := s.pops+later.pops}

def main : IO Unit := do
  let mut edits := 0
  let mut stable := 0
  let mut declines := 0
  let mut wrong := 0
  let mut misses := 0
  for m in [RulePositions.anywhere, RulePositions.replacementMap (fun h _ => h != [true]), dynamic] do
    for t in inputs do
      let first := seek m test t
      unless first.found == (choices m test t).head? do throw (IO.userError "bad initial discovery")
      match first.found with
      | none => misses := misses+1
      | some p =>
        let some (c,old) := locate t p | throw (IO.userError "nonexistent selected occurrence")
        for u in small do
          edits := edits+1
          let s := c.fill u
          let oracle := (choices m test s).head?
          let cold := seek m test s
          let hot := resume m test c u
          let cursor := EquationRefocusCursor.continueAt m test (stack c []) u (seek m test u)
          unless EquationRefocusCursor.decode cursor == hot &&
              (cursor.hit.all (fun (_,base,p) => ((part? base p).map test) == some true)) do
            throw (IO.userError "cursor lost the local redex, address, or inspection cost")
          unless cold.found == oracle do throw (IO.userError "restart failed against independent list")
          if valid m c old u then
            stable := stable+1
            unless hot.found == oracle && hot.checks+skipped m test c u == cold.checks do
              throw (IO.userError "address or tariff differs after a licensed reuse")
          else
            declines := declines+1
            if hot.found != oracle then wrong := wrong+1
  unless stable>0 && wrong>0 && misses>0 do throw (IO.userError "missing positive, negative or miss control")
  -- The kernel counts expression fields. An operand-only port 0 is field 1 in this application.
  let ctx := Context.arg [.symbol "quote"] .hole []
  let a := Atom.symbol "focus"
  let eligible := fun t => read? t == some a
  let quotePolicy : RulePositions.Policy := fun h xs i => h==[true] && i>0 &&
    !(xs[0]?.bind read? == some (.symbol "quote"))
  unless (seek RulePositions.anywhere eligible (value (ctx.fill a))).found == some [1] &&
      (seek quotePolicy eligible (value (ctx.fill a))).found.isNone do
    throw (IO.userError "quoted operand is inspectable but not authorized")
  IO.println s!"{edits} edits, {stable} licensed, {declines} requiring recheck, {wrong} wrong without recheck; {misses} initial misses; quote boundary passed"
  for depth in [0,1,7,100,200,400,800] do
    let input := EquationRefocusCost.nest depth
    let some fresh := coldRun (depth+1) input | throw (IO.userError "incomplete restart")
    let some saved := cursorRun (depth+1) [] input | throw (IO.userError "incomplete cursor run")
    let done_ : Tree → Bool | .leaf [] => true | _ => false
    unless done_ fresh.terminal && done_ saved.terminal && fresh.firings == depth && saved.firings == depth &&
      2*fresh.checks == depth*depth+5*depth+2 && saved.checks == 3*depth+1 && saved.pops == depth-1 do
      throw (IO.userError s!"bad bounded trace at {depth}: {fresh.checks}/{saved.checks}, pops {saved.pops}")
    IO.println s!"depth {depth}: {fresh.checks} restart checks, {saved.checks} cursor checks, {saved.pops} parent pops"
