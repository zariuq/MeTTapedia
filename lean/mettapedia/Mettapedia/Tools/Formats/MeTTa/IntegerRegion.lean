module

public import Lean.Data.Json
public import Mettapedia.Validation.MeTTa.Relay.IndexLowering
public import Mettapedia.Machines.TIsa.SourceSyntaxCodec
public import Mettapedia.Validation.MeTTa.Relay.IntegerRegion
public import Mettapedia.Validation.MeTTa.Relay.InfiniteOrbit

/-! Reader for scoped integer equations and addressed register regions.
The entry and the formal slots come from the question. Instruction spans
and labels come from the answer. Names beneath a Contextual binder must
be read in binder order. Neither a compiler nor a sampled execution is an
input to the judgment. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.IntegerRegion

open Mettapedia.Languages.MeTTa.Relay.IntegerMethod
open Mettapedia.Validation.MeTTa.Relay.IntegerRegion
open Mettapedia.Machines.RegisterCode

abbrev J := Lean.Json
abbrev Head := Option String
abbrev Row := Head × ℕ × Body Head

def fields : J → Option (List J)
  | .arr a => some a.toList
  | _ => none

def nat (j : J) : Option ℕ := j.getNat?.toOption

def word? (j : J) : Option ℤ := do
  let z ← j.getInt?.toOption
  guard (-2^63 ≤ z ∧ z < 2^63)
  return z

def binary : String → Option Op
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | _ => none

def compareOp : String → Option Op
  | "<" => some .lt
  | ">" => some .gt
  | "<=" => some .le
  | ">=" => some .ge
  | "==" => some .eq
  | _ => none

/-- The entry is unnamed, even if a real equation is called Entry. -/
def source (slots : List (Body Head)) : ℕ → J → Option (Body Head)
  | 0, _ => none
  | fuel+1, j => do
    if let some z := word? j then return .lit z
    match ← fields j with
    | [.str "idx",i] => slots[← nat i]?
    | [.str "if",test,t,e] =>
      let [.str op,x,y] ← fields test | none
      return .ite (.op (← compareOp op) [← source slots fuel x, ← source slots fuel y])
        (← source slots fuel t) (← source slots fuel e)
    | .str h :: xs =>
      let args ← xs.mapM (source slots fuel)
      if let some op := binary h then
        guard (args.length == 2)
        return .op op args
      guard (0 < args.length ∧ compareOp h = none ∧ h ≠ "idx" ∧ h ≠ "if")
      return .call (some h) args
    | _ => none

def openMany (tag : String) : ℕ → J → Option J
  | 0, j => some j
  | n+1, j => do
    let [.str k,b] ← fields j | none
    guard (k == tag)
    openMany tag n b

def root (fuel : ℕ) (j : J) : Option Row := do
  let (captured,fn) ← match fields j with
    | some [.str "Closure",env,term] => do
      let .str "Env" :: xs ← fields env | none
      let zs ← xs.mapM word?
      pure (zs.reverse, ← openMany "Lam" xs.length term)
    | _ => pure ([],j)
  let body ← match ← fields fn with
    | [.str "Lam",body] | [.str "Lam",.str "Number",body] => pure body
    | _ => none
  return (none,1,← source (.slot 0 :: captured.map Node.lit) fuel body)

def equation (fuel : ℕ) (j : J) : Option Row := do
  let [.str "Contextual",width,body] ← fields j | none
  let n ← nat width
  guard (0 < n ∧ n ≤ fuel)
  let [.str "=",lhs,rhs] ← fields (← openMany "lam" n body) | none
  let .str h :: xs ← fields lhs | none
  guard (xs.length == n && (binary h).isNone && (compareOp h).isNone)
  let slots := (List.range n).reverse
  guard (xs == slots.map fun k => .arr #[.str "idx", Lean.toJson k])
  return (some h,n,← source (slots.map Node.slot) fuel rhs)

def operand (j : J) : Option (Operand ℤ) := do
  if let some z := word? j then return .lit z
  let [.str "Slot",i] ← fields j | none
  return .reg (← nat i)

def block (names : List (String × ℕ)) : ℕ → ℕ → List J → Option (Code Head × List String)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, pc, row::rest => do
    match ← fields row with
    | [.str "Return",a] =>
      guard rest.isEmpty
      return ([.ret (← operand a)],[])
    | [.str "Tail",.str h,args] =>
      let xs ← (← fields args).mapM operand
      guard (rest.isEmpty && names.contains (h,xs.length))
      return ([.tailCall (some h) xs],[h])
    | [.str "Call",i,.str h,args] =>
      let xs ← (← fields args).mapM operand
      guard (names.contains (h,xs.length))
      let (tail,deps) ← block names fuel (pc+1) rest
      return (.call (← nat i) (some h) xs :: tail,h::deps)
    | [.str "Set",i,.str op,a,b] =>
      let (tail,deps) ← block names fuel (pc+1) rest
      return (.op (← nat i) (← binary op) [← operand a,← operand b] :: tail,op::deps)
    | [.str "Unless",address,.str op,a,b] =>
      let target ← nat address
      guard (pc+1 < target ∧ target < pc+1+rest.length)
      let k := target - (pc+1)
      let (yes,ys) ← block names fuel (pc+1) (rest.take k)
      let (no,ns) ← block names fuel target (rest.drop k)
      return ([.iteOp (← compareOp op) [← operand a,← operand b] yes no],op :: ys ++ ns)
    | _ => none

def regionQuestion (fuel : ℕ) (j : J) : Option (Source Head × Region Head) := do
  let [.str "IntegerRegion",records,fn,plan] ← fields j | none
  let .str "ScopedRecords" :: rows ← fields records | none
  let entry ← root fuel fn
  let defs ← rows.mapM (equation fuel)
  let names := defs.filterMap fun row => row.1.map fun h => (h,row.2.1)
  guard (names.map Prod.fst).Nodup
  let d : Source Head := fun h =>
    ((entry::defs).find? fun r => r.1 == h).map Prod.snd
  let .str "IntegerMethod" :: heads :: blocks ← fields plan | none
  let reads ← (← fields heads).mapM fun j => j.getStr?.toOption
  guard (!blocks.isEmpty && blocks.length == defs.length+1)
  let mut pc := 0
  let mut region : Region Head := []
  let mut edges : List (Head × List String) := []
  let mut used : List String := []
  for row in blocks do
    let .str h :: a :: base :: code ← fields row | none
    let arity ← nat a
    guard (pc == (← nat base))
    let label := if pc == 0 then none else some h
    if pc == 0 then guard (h == "Entry" && arity == 1)
    else guard (names.contains (h,arity))
    let (cs,seen) ← block names fuel pc code
    region := (label,arity,cs) :: region
    edges := (label,seen) :: edges
    used := seen ++ used
    pc := pc + code.length
  guard (region.map Prod.fst).Nodup
  guard (reads.Nodup ∧ ∀ s ∈ reads, s ∈ used)
  guard (used.all reads.contains)
  let mut reached : List Head := [none]
  for _ in [:defs.length] do
    for (fromHead, targets) in edges do
      if reached.contains fromHead then
        for toHead in targets do
          if !reached.contains (some toHead) then reached := some toHead :: reached
  guard (region.all fun row => reached.contains row.1)
  return (d,region)

def assembly : ℕ → J → Option Algorithms.MeTTa.Simple.Parser.SExpr
  | 0, _ => none
  | _+1, .str sym => some (.atom sym)
  | fuel+1, .arr xs => (xs.toList.mapM (assembly fuel)).map .list
  | _+1, value => (nat value).map fun i => .atom (toString i)

def check (fuel : ℕ) (j : J) : Option Bool := do
  if let some [.str "IndexLowering",question,program] := fields j then
    let (d,q) ← regionQuestion fuel question
    let p ← Mettapedia.Machines.TIsa.SourceSyntax.program? (← assembly fuel program)
    return Mettapedia.Validation.MeTTa.Relay.IndexLowering.accepted d q none p
  if let some [.str "InfiniteProgram",question,initial,witness] := fields j then
    let (d,p) ← regionQuestion fuel question
    let [.str "Orbit",states,a,b,m] ← fields witness | none
    let path ← (← fields states).mapM nat
    return Mettapedia.Validation.MeTTa.Relay.InfiniteOrbit.accepts d p none (← nat initial)
      ⟨path,← nat a,← nat b,← nat m⟩
  let (d,p) ← regionQuestion fuel j
  return accepts d p

end Mettapedia.Tools.Formats.MeTTa.IntegerRegion
