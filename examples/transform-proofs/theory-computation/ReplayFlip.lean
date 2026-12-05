import Mettapedia.Logic.TierZero.ComputedConversion
import Lean.Data.Json

open Lean Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.ComputedConversion

namespace FlipReplay

inductive Expr | call (n : Nat) (b : Bool) | lit (b : Bool) deriving DecidableEq, Repr
inductive Instr | zero | succFalse | succTrue deriving DecidableEq

def flipValue : Nat → Bool → Bool
  | 0,b => b
  | n+1,b => flipValue n (!b)

def meaning : Expr → Bool
  | .lit b => b
  | .call n b => flipValue n b

abbrev machine : DeclaredComputation where
  T := Expr
  Rule := Instr
  Pos := Unit
  fire r _ t := match r,t with
    | .zero,.call 0 b => some (.lit b)
    | .succFalse,.call (n+1) false => some (.call n true)
    | .succTrue,.call (n+1) true => some (.call n false)
    | _,_ => none

theorem fire_preserves {r : Instr} {a b : Expr} (hit : machine.fire r () a = some b) :
    meaning a = meaning b := by
  cases a with
  | lit v => cases r <;> cases hit
  | call n v =>
    cases n <;> cases v <;> cases r <;> simp [machine] at hit <;> subst b <;> simp [meaning,flipValue]

private theorem run_invariant {C : DeclaredComputation} (v : C.T → Bool)
    (step : ∀ {i p a b}, C.fire i p a = some b → v a = v b)
    {n : Nat} {a b : C.T} (h : C.Reaches n a b) : v a = v b := by
  induction h with
  | refl => rfl
  | head _ _ fire _ ih => exact (step fire).trans ih

theorem reaches_preserves {n : Nat} {a b : Expr} (h : machine.Reaches n a b) :
    meaning a = meaning b := run_invariant (C := machine) meaning (fun hit => fire_preserves hit) h

/-- Distinct endpoint values rule out a common reduct at *any* lengths. -/
theorem wrong_has_no_common (n : Nat) (b claimed : Bool) (wrong : meaning (.call n b) ≠ claimed) :
    ¬ ∃ m k z, machine.Reaches m (.call n b) z ∧ machine.Reaches k (.lit claimed) z := by
  rintro ⟨_,_,_,l,r⟩
  exact wrong (by simpa [meaning] using (reaches_preserves l).trans (reaches_preserves r).symm)

theorem odd_wrong : ¬ ∃ m k z, machine.Reaches m (.call 5 false) z ∧ machine.Reaches k (.lit false) z :=
  wrong_has_no_common 5 false false (by decide)

structure Receipt where
  name : String
  left : Expr
  right : Expr
  witness : Expr
  common : Bool
  leftRun : List Instr
  rightRun : List Instr
  witnessRun : List Instr

private def parseBit : Json → Option Bool
  | .str "true" => some true
  | .str "false" => some false
  | _ => none

private def numeral : Nat → Json → Option Nat
  | _+1,.str "z" => some 0
  | k+1,.arr #[.str "s",n] => (numeral k n).map Nat.succ
  | _,_ => none

private def term (fuel : Nat) : Json → Option Expr
  | .arr #[.str "flipN",n,b] => return .call (← numeral fuel n) (← parseBit b)
  | j => Expr.lit <$> parseBit j

private def tags : Nat → Json → Option (List Instr)
  | _+1,.str "end" => some []
  | k+1,.arr #[.str step,tail] => do
    let r ← match step with
      | "zero" => some Instr.zero | "succ-false" => some .succFalse
      | "succ-true" => some .succTrue | _ => none
    return r :: (← tags k tail)
  | _,_ => none

def decode (fuel : Nat) : Json → Option Receipt
  | .arr #[.str "checked",.str name,.arr #[.str "=",a,b],.arr #[.str "refl",w],
            .arr #[.str "via",z,l,r,wr]] => do
    return ⟨name,← term fuel a,← term fuel b,← term fuel w,← parseBit z,
      (← tags fuel l).reverse,(← tags fuel r).reverse,(← tags fuel wr).reverse⟩
  | _ => none

/-- Replay the supplied instructions; never infer a missing rewrite. -/
def endpoints (start : Expr) : List Instr → Option (Expr × List (Expr × Instr))
  | [] => some (start,[])
  | step::rest => do
    let next ← machine.fire step () start
    let (last,path) ← endpoints next rest
    return (last, (start,step)::path)

theorem endpoints_sound {start finish : Expr} {steps : List Instr} {path}
    (ok : endpoints start steps = some (finish,path)) : machine.Reaches steps.length start finish := by
  induction steps generalizing start path with
  | nil =>
    simp [endpoints] at ok
    exact ok.1 ▸ DeclaredComputation.Reaches.refl _
  | cons step rest ih =>
    change ((machine.fire step () start).bind fun next =>
      (endpoints next rest).bind fun pair => some (pair.1,(start,step)::pair.2)) = some (finish,path) at ok
    obtain ⟨next,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨z,ps⟩,hp,last⟩ := Option.bind_eq_some_iff.mp tail
    have same : z = finish := congrArg Prod.fst (Option.some.inj last)
    subst z
    exact .head step () h (ih hp)

theorem common_receipt_derivable {c : Receipt} {ls rs}
    (left : endpoints c.left c.leftRun = some (.lit c.common,ls))
    (right : endpoints c.right c.rightRun = some (.lit c.common,rs)) :
    Derivable (conversion machine) [] (c.left,c.right) :=
  (derivation_of_common_reduct (endpoints_sound left) (endpoints_sound right)).1

abbrev Program := Array (Node (conversion machine))

/-- Append a root-to-end proof, citing each intermediate firing explicitly. -/
def chain (start : Expr) (steps : List (Expr × Instr)) (program : Program) : Option (Program × Kid) := do
  let mut prog := program
  let mut root : Option Kid := none
  for (input,instr) in steps do
    let output ← machine.fire instr () input
    let step := Kid.node prog.size
    prog := prog.push (.firing,.firing input instr (),[])
    if let some previous := root then
      root := some (.node prog.size)
      prog := prog.push (.trans,.terms [start,input,output],[previous,step])
    else root := some step
  if let some k := root then return (prog,k)
  return (prog.push (.refl,.terms [start],[]),.node prog.size)

/-- The equality exported by a source refl is meaningful only if its own
operand, as well as both requested endpoints, reduces to this common value. -/
def expand (c : Receipt) : Option (Program × Kid) := do
  let common := Expr.lit c.common
  let (l,ls) ← endpoints c.left c.leftRun
  let (r,rs) ← endpoints c.right c.rightRun
  let (w,_) ← endpoints c.witness c.witnessRun
  guard (l == common && r == common && w == common)
  let (prog,kl) ← chain c.left ls #[]
  if rs.isEmpty then return (prog,kl)
  let (prog,kr) ← chain c.right rs prog
  let reverse := Kid.node prog.size
  let prog := prog.push (.symm,.terms [c.right,common],[kr])
  return (prog.push (.trans,.terms [c.left,common,c.right],[kl,reverse]),.node prog.size)

def checkReceipt (c : Receipt) : Option Nat := do
  let (prog,k) ← expand c
  guard (check (P := conversion machine) [] prog.toList k (c.left,c.right))
  return prog.size

theorem accepted_derivable {c : Receipt} {n : Nat} (ok : checkReceipt c = some n) :
    Derivable (conversion machine) [] (c.left,c.right) := by
  unfold checkReceipt at ok
  cases e : expand c with
  | none => simp [e] at ok
  | some pair =>
    obtain ⟨prog,k⟩ := pair
    cases checked : check (P := conversion machine) [] prog.toList k (c.left,c.right) with
    | false => simp [e,checked] at ok
    | true => exact check_sound checked

#print axioms wrong_has_no_common
#print axioms odd_wrong
#print axioms accepted_derivable
#print axioms common_receipt_derivable

def requested (fuel : Nat) : Json → Option (String × Expr × Expr × Expr)
  | .arr #[.str "prove",.str name,.arr #[.str "=",l,r],.arr #[.str "refl",w]] =>
      return (name,← term fuel l,← term fuel r,← term fuel w)
  | _ => none

def exprJson : Expr → Json
  | .lit b => toJson b
  | .call n b => .arr #[.str "flipN",toJson n,toJson b]

private def instrName : Instr → String
  | .zero => "zero"
  | .succFalse => "succ-false"
  | .succTrue => "succ-true"

def nodeJson (n : Node (conversion machine)) : Json :=
  let args := match n.2.1 with
    | .firing a r _ => #[exprJson a,.str (instrName r),.str "root"]
    | .terms ts => ts.toArray.map exprJson
  let op := match n.1 with | .firing => "fire" | .refl => "refl" | .symm => "symm" | .trans => "trans"
  let refs := n.2.2.map fun | .node i => toJson i | .hyp i => .arr #[.str "hyp",toJson i]
  .arr #[.str op,.arr args,toJson refs]

private def explicitTerm : Json → Option Expr
  | .bool b => some (.lit b)
  | .arr #[.str "flipN",n,.bool b] => return .call (← n.getNat?.toOption) b
  | _ => none

private def explicitNode : Json → Option (Node (conversion machine))
  | .arr #[.str "fire",.arr #[a,.str rule,.str "root"],.arr #[]] => do
    let r ← match rule with
      | "zero" => some Instr.zero | "succ-false" => some .succFalse
      | "succ-true" => some .succTrue | _ => none
    return (.firing,.firing (← explicitTerm a) r (),[])
  | .arr #[.str op,.arr values,.arr citations] => do
    let r ← match op with
      | "refl" => some ConversionRule.refl | "symm" => some .symm
      | "trans" => some .trans | _ => none
    let ts ← values.toList.mapM explicitTerm
    let kids ← citations.toList.mapM fun k => Kid.node <$> k.getNat?.toOption
    return (r,.terms ts,kids)
  | _ => none

/-- Check the serialized expanded proof as a new submission at a pinned
goal. This route reads neither the native run nor its compact receipt. -/
def checkDocument (l r : Expr) (doc : Json) : Bool := (do
  let root ← (doc.getObjVal? "root").toOption >>= fun j => j.getNat?.toOption
  let arr ← (doc.getObjVal? "nodes").toOption >>= fun j => j.getArr?.toOption
  let nodes ← arr.toList.mapM explicitNode
  return check (P := conversion machine) [] nodes (.node root) (l,r)).getD false

end FlipReplay

def main (files : List String) : IO Unit := do
  if let "--walk" :: target :: paths := files then
    let txt ← IO.FS.readFile target
    let some (_,l,r,_) := (Json.parse txt).toOption.bind (FlipReplay.requested (txt.length+1))
      | throw (IO.userError "malformed request")
    let good :: bad := paths | throw (IO.userError "expected an explicit proof")
    let checkFile (f : String) := do
      let code ← IO.FS.readFile f
      return (Json.parse code).toOption.any (FlipReplay.checkDocument l r)
    unless ← checkFile good do throw (IO.userError "serialized proof refused")
    for f in bad do
      if ← checkFile f then throw (IO.userError "changed explicit proof accepted")
    IO.println "independently read and checked the serialized proof"
    return
  let target :: good :: outFile :: bad := files | throw (IO.userError "expected request, receipt, output and controls")
  let s ← IO.FS.readFile target
  let some fixed := (Json.parse s).toOption.bind (FlipReplay.requested (s.length+1))
    | throw (IO.userError "malformed independent request")
  let read (p : String) := do
    let txt ← IO.FS.readFile p
    return (do
      let c ← (Json.parse txt).toOption.bind (FlipReplay.decode (txt.length+1))
      guard ((c.name,c.left,c.right,c.witness) == fixed)
      let n ← FlipReplay.checkReceipt c
      let (prog, root) ← FlipReplay.expand c
      let .node i := root | none
      return (n,Json.mkObj [("root",toJson i),("nodes",.arr (prog.map FlipReplay.nodeJson))]))
  let some (size,doc) ← read good | throw (IO.userError "invalid native receipt for the submitted goal")
  for f in bad do
    if (← read f).isSome then throw (IO.userError s!"unexpected acceptance: {f}")
  IO.FS.writeFile outFile (doc.compress ++ "\n")
  IO.println s!"expanded {size} Tier-0 nodes; checked root and {bad.length} refusals"
