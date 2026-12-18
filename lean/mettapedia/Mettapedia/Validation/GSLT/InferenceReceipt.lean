module

public import Mettapedia.Validation.GSLT.InferenceOrder
public import Mettapedia.GSLT.Compilation.Correctness.FormationActionEquality

/-!
# Checking a cited inference graph in the selected source language

Every edge goes to an earlier node. The issue order of the declarations
can differ from the source order. Read the actual assignment at the
identified position and reconstruct its subgoals. Each request must agree
with the cited sequent, including the scope left by its caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.InferenceReceipt

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Runtime.parseProgram)

open Judgments.Meaning (Judgment slots declIndex)
open Patterns.Closed (Proposal check entered issue issue_checked replay semantics tests)
open Transport (Stage Certified)

variable (p : Program)

abbrev Fact := Judgment (semantics p .empty) p.declarations
abbrev Goal := InferenceSearch.Goal (semantics p .empty) p.declarations

def arguments : Atom → Decode (List Atom)
  | .sym "arguments" => return []
  | .expr (.sym "arguments" :: xs) => return xs
  | _ => throw "expected judgment arguments"

def fact (scope : Scope) (j ins outs : Atom) : Decode (Fact p) := do
  let i ← natural j
  if h : i < p.declarations.length then
    let d := p.declarations[i]
    let left ← arguments ins
    let right ← arguments outs
    unless left.length == d.inputs.length && right.length == d.outputs.length do
      throw "judgment input and output arities changed"
    let xs ← terms p scope ((d.inputs ++ d.outputs).map some) (left ++ right)
    return (⟨i,h⟩,xs.map (·.eraseBinderMetadata))
  else throw "unknown judgment number"

structure Sequent where
  layout : List (Option String)
  names : List (String × TypeExpr)
  facts : List (Nat × Fact p)
  claim : Fact p

def Sequent.goal {p : Program} (s : Sequent p) : Goal p :=
  ⟨s.names.length,s.facts.map Prod.snd,s.claim⟩

def sequent (families : List String) : Atom → Decode (Sequent p)
  | .expr [.sym "sequent",j,ins,outs,.expr (.sym "context" :: fields)] => do
    let mut names := []
    let mut layout := []
    for field in fields do
      if let .expr [.sym "binding",.sym label,ty] := field then
        names := (label,← typeOf ty) :: names
        layout := some label :: layout
      else layout := none :: layout
    names := names.reverse
    let scope := names.map Prod.fst
    unless scope.Nodup do throw "repeated bound name"
    let mut facts := []
    for (field,i) in fields.zipIdx do
      match field with
      | .expr [.sym "binding",.sym _,_] => pure ()
      | .expr [.sym "hypothesis",family,k,a,b] =>
        let f ← fact p scope k a b
        unless families[← natural family]? = some (p.declarations.get f.1).name do
          throw "wrong assumption family"
        facts := (i+1,f) :: facts
      | _ => throw "unknown scope entry"
    return ⟨layout.reverse,names,facts.reverse,← fact p scope j ins outs⟩
  | _ => throw "expected a sequent"

def supplied (context : List (String × TypeExpr)) (scope : Scope) : Atom → Decode (String × Pattern)
  | .expr [.gnd (.str x),t] => do
    let some ty := context.lookup x | throw "undeclared parameter"
    return (x,(← term p scope (some ty) t).eraseBinderMetadata)
  | _ => throw "invalid substitution field"

def openValue : Nat → Pattern → Decode Pattern
  | 0,v => return v
  | n+1,.lambda _ b => openValue n b
  | _+1,_ => throw "missing formal argument binder"

def assignment (scope : Scope) (r : Judgments.Inference) (node slot : Nat) :
    Atom → Decode (List Pattern)
  | .expr [.sym "instance",i,j,.expr fields] => do
    unless (← natural i) = node && (← natural j) = slot do throw "assignment at a different occurrence"
    let pairs ← fields.mapM (supplied p r.context scope)
    unless (pairs.map Prod.fst).Perm (r.context.map Prod.fst) do throw "different formal parameters"
    r.context.mapM fun (x,t) => do
      let some v := pairs.lookup x | throw "missing assignment"
      openValue (CoreReduction.telescopeDepth t) v
  | _ => throw "expected the substitution of an inference"

structure Row where
  view : Sequent p
  proof : Proposal
  parents : List Nat

def previous (rows : Array (Row p)) (i : Nat) : Decode (Row p) := do
  let n+1 := i | throw "expected a positive citation"
  let some r := rows[n]? | throw "missing or forward citation"
  return r

mutual
def namesAt (first : Nat) (scope : List (Option String)) : Judgments.Premise → Nat × List (List (Option String))
  | .call _ => (first,[scope])
  | .fresh _ _ body => requests (first + 1) (some s!"@{first}" :: scope) body
  | .assuming _ body => requests first (none :: scope) body
  | .proving .. => (first,[])
termination_by structural a => a

def requests (first : Nat) (scope : List (Option String)) : List Judgments.Premise → Nat × List (List (Option String))
  | [] => (first,[])
  | r :: rs =>
    let (n,a) := namesAt first scope r
    let (m,b) := requests n scope rs
    (m,a ++ b)
termination_by structural xs => xs
end

def same (v : Sequent p) (q : Goal p) : Bool :=
  (show Nat from q.vars) == v.names.length && v.claim == q.concl &&
    v.facts.map Prod.snd == q.hyps

def application (o : Order p) (level : Nat) (rows : Array (Row p))
    (v : Sequent p) (slot a b : Atom) (refs : List Atom) (inst : Atom) : Decode (Row p) := do
  let which ← natural slot
  let some i := o.slots[which]? | throw "undeclared inference"
  let r := p.inferences.get i
  let names := v.names.map Prod.fst
  let xs ← assignment p names r (rows.size+1) which inst
  let args := Patterns.Closed.values r xs
  let some u := InferenceSearch.check (tests p .empty) p.declarations r v.claim args level
    | throw "the supplied inference does not have this conclusion"
  let goals : List (Goal p) := Replay.children p.declarations p.inferences v.goal i u
  let first ← natural a
  let count ← natural b
  if (List.range count).any (fun n => names.contains s!"@{first+n}") then
    throw "the opening captures an ambient name"
  let (last,opened) := requests first v.layout r.premises
  unless last == first + count do throw "wrong number of local bindings"
  let keys ← refs.mapM natural
  unless keys.length == goals.length && keys.length == opened.length &&
      keys.length == (slots r).length do throw "wrong number of premises"
  let parents ← keys.mapM (previous p rows)
  for t in parents, q in goals, sc in opened, l in slots r do
    unless t.view.layout == sc &&
        t.view.names.map Prod.snd == entered (v.names.map Prod.snd) l && same p t.view q do
      throw "the cited premise has a different scope or claim"
  return ⟨v,.apply i.val xs (parents.map Row.proof),keys⟩

def row (o : Order p) (level : Nat) (rows : Array (Row p))
    (rest : List Atom) : Atom → Decode (Row p × List Atom)
  | .expr [.sym "inference",j,i,.expr [.sym "fresh",a,b],
      .expr (.sym "parents" :: refs),.expr [.sym "reads"],.expr [.sym "members"]] => do
    let inst :: tail := rest | throw "missing substitution"
    return (← application p o level rows (← sequent p o.families j) i a b refs inst,tail)
  | .expr [.sym "assumption",j,i] => do
    let v ← sequent p o.families j
    let k ← natural i
    let some index := v.facts.findIdx? (·.1 == k) | throw "unknown local hypothesis"
    return (⟨v,.hyp index,[]⟩,rest)
  | _ => throw "expected a judgment inference or local hypothesis"

def graph (o : Order p) (level : Nat) (raw fields : Atom) :
    Decode (Row p) := do
  let .expr (.sym "derivation" :: entries) := raw | throw "expected an inference graph"
  let .expr (.sym "instances" :: values) := fields | throw "expected an assignment table"
  let mut rest := values
  let mut rows := #[]
  for entry in entries do
    let (next,tail) ← row p o level rows rest entry
    rows := rows.push next
    rest := tail
  let some root := rows.back? | throw "empty inference graph"
  unless rest.isEmpty do throw "unused substitution"
  -- Since citations strictly decrease, the last entry is the unique
  -- root exactly when every earlier entry is cited at least once.
  let used := (rows.toList.flatMap Row.parents).eraseDups
  unless used.length + 1 == rows.size do throw "unused inference"
  unless root.view.names.isEmpty && root.view.facts.isEmpty do throw "unexpected root context"
  return root

def certify (S : Stage) (level : Nat) (r : Row S.program)
    (j : Fin S.heads.length) (args : List Pattern) : Decode (Certified S) := do
  let q : S.goal := ⟨(0:Nat),[],(j,args)⟩
  unless same S.program r.view q do throw "a different judgment was proved"
  match built : issue S.program .empty level [] r.proof with
  | none => throw "ill-typed assignment in the proof"
  | some c =>
    if valid : S.replay c q then
      return Certified.ofReceipt [] q c rfl (issue_checked built) valid
    else throw "the ordered premises do not derive this result"

theorem conclusion {S : Stage} {level : Nat} {r : Row S.program}
    {j : Fin S.heads.length} {args : List Pattern} {result : Certified S}
    (ok : certify S level r j args = .ok result) :
    result.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ result.Supported := by
  unfold certify at ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i built valid
  cases ok
  exact ⟨rfl,Certified.supported_of_issue (S := S) built rfl valid⟩

/-- Recheck the requested closed conclusion using only the source
program, the submitted proof and its assignments. -/
def read (S : Stage) (o : Order S.program) (level : Nat) (head : String)
    (args : List Pattern) (proof sub : Atom) : Decode (Certified S) := do
  let some j := declIndex S.heads head | throw "unknown target judgment"
  let root ← graph S.program o level proof sub
  certify S level root j args

theorem read_sound {S : Stage} {o : Order S.program} {level : Nat}
    {head : String} {args : List Pattern} {proof sub : Atom} {result : Certified S}
    (ok : read S o level head args proof sub = .ok result) :
    result.Supported ∧ ∃ j, declIndex S.heads head = some j ∧
      result.goal = ⟨(0:Nat),[],(j,args)⟩ ∧ Answer S.model S.heads S.rules result.goal := by
  unfold read at ok
  split at ok
  · rename_i j known
    obtain ⟨r,_,done⟩ := Except.bind_eq_ok ok
    obtain ⟨n,replayed⟩ := result.replay
    obtain ⟨eq,bounded⟩ := conclusion done
    exact ⟨bounded,j,known,eq,Replay.sound _ _ replayed⟩
  · contradiction

/-- A proof that merely has the right conclusion cannot stand in for
the application of the specified map to the submitted receipt. -/
theorem image_iff {S T : Stage} {f : Transport.Arrow S T}
    {a : Order S.program} {b : Order T.program} {m n : Nat}
    {h j : String} {xs ys} {p q r s : Atom} {x : Certified S} {y : Certified T}
    (given : read S a m h xs p q = .ok x) (found : read T b n j ys r s = .ok y) :
    Certified.imageMatches f x y ↔ x.move f = some y :=
  Certified.imageMatches_iff (read_sound given).1 (read_sound found).1

#print axioms image_iff
#print axioms read_sound
#print axioms conclusion

end Mettapedia.Validation.GSLT.InferenceReceipt
