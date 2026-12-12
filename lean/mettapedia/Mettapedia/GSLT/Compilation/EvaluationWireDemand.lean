module

public import Mettapedia.GSLT.Compilation.EvaluationWireReader
import all Mettapedia.GSLT.Compilation.EvaluationWireReader
public import Batteries.Tactic.OpenPrivate
import all Mettapedia.GSLT.Compilation.EvaluationWirePaths

/-! # Transporting a source port policy through argument cells

At an application, compute the permitted operands from its constructor and
children. Carry the remaining permissions while crossing its argument list.
The cells are administrative states: a guest observation can finish only
on an object. Nothing determines new permission from the identity of a
shared list node. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RulePositions (Policy probe ContextStep context_exact)
open EvaluationMetagraphValues (tag tree trees_eq)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (readText)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (text)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (sym)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (cell)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (form)
open private tag_inj from Mettapedia.GSLT.Compilation.EvaluationWirePaths

/-- Fail at incomplete cell paths and accept the empty path at an object. -/
def parseRoute : Option Nat → Path → Option Path
  | none,[] => some []
  | none,1::tail => parseRoute (some 0) tail
  | some i,0::tail => (parseRoute none tail).map (i::·)
  | some i,1::tail => parseRoute (some (i+1)) tail
  | _,_ => none

private theorem parse_item (i n : Nat) (tail : Path) :
    parseRoute (some n) (itemPort i ++ tail) = (parseRoute none tail).map ((n+i)::·) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    change parseRoute (some (n+1)) (itemPort i ++ tail) = _
    rw [ih,show n + 1 + i = n + (i+1) by omega]

@[simp] theorem parse_route (p : Path) : parseRoute none (route p) = some p := by
  induction p with
  | nil => rfl
  | cons i ps ih => simp [route,parseRoute,parse_item,ih]

private theorem parsed (raw : Path) (cursor : Option Nat) (p : Path) (h : parseRoute cursor raw = some p) :
    match cursor with
    | none => raw = route p
    | some i => ∃ j rest, p = (i+j)::rest ∧ raw = itemPort j ++ route rest := by
  induction raw generalizing cursor p with
  | nil =>
    cases cursor with
    | none => obtain rfl := Option.some.inj h; rfl
    | some i => contradiction
  | cons k raw ih =>
    cases cursor with
    | none =>
      cases k with
      | zero => contradiction
      | succ k =>
        cases k with
        | zero =>
          obtain ⟨j,tail,rfl,rfl⟩ := ih (some 0) p h
          simp [route]
        | succ k => contradiction
    | some i =>
      cases k with
      | zero =>
        obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨0,tail,rfl,congrArg (0::·) (ih none tail rest)⟩
      | succ k =>
        cases k with
        | zero =>
          obtain ⟨j,tail,eq,rest⟩ := ih (some (i+1)) p h
          exact ⟨j+1,tail,by simpa only [show i+1+j = i+(j+1) by omega] using eq,congrArg (1::·) rest⟩
        | succ k => contradiction

theorem parse_route_iff (raw p : Path) : parseRoute none raw = some p ↔ raw = route p :=
  ⟨parsed raw none p,fun h => h ▸ parse_route p⟩

theorem route_injective : Function.Injective route := fun _ _ h => Option.some.inj (by
  simpa only [parse_route] using congrArg (parseRoute none) h)

/-- The list holds one bit per remaining operand and contains no physical
address. A physical port is interpreted by the current traversal state. -/
inductive Traversal where
  | object
  | arguments (allowed : List Bool)

def allow (m : Policy) (c : String) (xs : List Pattern) (offset : Nat) : List Bool :=
  List.ofFn fun i : Fin xs.length => m (tag c) (xs.map tree) (offset+i)

def inspect (m : Policy) : Traversal → Tree → Path → Option Tree
  | .object,t,[] => some t
  | .object,.node h [label,args],1::ps => do
    guard (h = tag "ap")
    let c ← readText label
    let children ← readSpine args
    inspect m (.arguments (allow m c children 0)) args ps
  | .arguments (b::_),.node h [x,_],0::ps =>
    if h = tag "cell" ∧ b = true then inspect m .object x ps else none
  | .arguments (_::bs),.node h [_,xs],1::ps =>
    if h = tag "cell" then inspect m (.arguments bs) xs ps else none
  | _,_,_ => none

private theorem inspect_cell (m : Policy) (xs : List Pattern) (bs : List Bool)
    (len : bs.length = xs.length) (i : Nat) (tail : Path) :
    inspect m (.arguments bs) (spine xs) (itemPort i ++ tail) =
      if bs[i]? = some true then xs[i]?.bind (fun v => inspect m .object (wire v) tail) else none := by
  induction xs generalizing bs i with
  | nil => obtain rfl : bs = [] := List.length_eq_zero_iff.mp len; cases i <;> rfl
  | cons a xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have lengths : bs.length = xs.length := by simpa using len
      cases i with
      | zero => cases b <;> simp [itemPort,spine,cell,form,inspect]
      | succ i => simpa [itemPort,spine,cell,form,inspect] using ih bs lengths i

theorem inspect_route (m : Policy) (s : Pattern) (p : Path) :
    inspect m .object (wire s) (route p) =
      (probe m (tree s) p).bind (fun t => (EvaluationMetagraphValues.term? t).map wire) := by
  induction p generalizing s with
  | nil => simp [route,inspect,probe,EvaluationMetagraphValues.term_tree]
  | cons i ps ih =>
    cases s <;> simp only [wire,form,route,List.cons_append,inspect,tree,probe,tag_inj.eq_iff]
    case apply c xs =>
      simp only [guard,readText,text,EvaluationMetagraphValues.name_tag,spine_roundtrip,
        bind,Option.bind,trees_eq]
      rw [inspect_cell _ _ _ (by simp [allow])]
      by_cases exists_ : i < xs.length
      · cases allowed : m (tag c) (xs.map tree) i <;> simp [allow,List.getElem?_eq_getElem exists_,ih,allowed]
        simp only [exists_,ite_true]
        rfl
      · simp [allow,List.getElem?_eq_none (by omega : xs.length ≤ i)]
    all_goals rfl

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
