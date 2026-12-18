module

public import Lean.Data.Json
public import Mettapedia.Validation.MeTTa.Relay.EquationMethod

/-!
# Reading a binary equation specialization

The source is the scoped record sequence of an installed Relay module.
The wire names a canonical arithmetic entry and a two-exit scan. Other
programs, unparsed suffixes and alternate branch targets are outside
this format. A well-formed packet alone does not establish a match.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.EquationMethod

open Mettapedia.Languages.MeTTa.Relay EquationRecursion
open Mettapedia.Validation.MeTTa.Relay.EquationMethod
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId.Presentation
open CumulativePiSigmaId.NativeNaturalVectorFamilies

abbrev J := Lean.Json

def fields : J → Option (List J)
  | .arr a => some a.toList
  | _ => none

def nat (x : J) : Option ℕ := x.getNat?.toOption

def form (tag : String) (args : List J) : J := .arr (.str tag :: args).toArray

def idx (i : ℕ) := form "idx" [Lean.toJson i]
def bind (width : ℕ) (body : J) : J := Id.run do
  let mut term := body
  for _ in [:width] do term := form "lam" [term]
  return form "Contextual" [Lean.toJson width,term]

def readBody (step : Bool) (name : String) : ℕ → J → Option (Body step)
  | 0,_ => none
  | fuel+1,input => do
    if input == .str "zero" then return .zero
    if input == idx 0 then return .argument
    match ← fields input with
    | [.str "succ",t] => return .succ (← readBody step name fuel t)
    | _ =>
      match (dependent := true) step with
      | false => none
      | true => do
        if input == idx 1 then return .previous
        let [.str f,k,x] ← fields input | none
        guard (f == name && k == idx 1)
        return .call (← readBody true name fuel x)

def rhs (name : String) (step : Bool) (row : J) : Option J := do
  let [.str "Contextual",width,body] ← fields row | none
  let arity := if step then 2 else 1
  guard (nat width == some arity)
  let mut current := body
  for _ in [:arity] do
    let [.str "lam",x] ← fields current | none
    current := x
  let [.str "=",left,right] ← fields current | none
  let first := if step then form "succ" [idx 1] else .str "zero"
  guard (left == form name [first,idx 0])
  return right

def method : {n : ℕ} → Tower.Tm n → Option J
  | _, .var i => some (idx i.val)
  | _, .const k => if k == zeroName then some (.str "zero") else none
  | _, .lam v => do return form "Lam" [← method v]
  | _, .app (.const k) x => do
    guard (k == succName)
    return form "succ" [← method x]
  | _, .app f x => do return form "App" [← method f, ← method x]
  | _, _ => none

def signature : J := form "Pi" [.str "Nat",form "Pi" [.str "Nat",.str "Nat"]]

def definition (name : String) (z : Body false) (s : Body true) : Option J := do
  let cases := form "Cases" [form "Case" [.str "zero",← method (base z)],
    form "Case" [.str "succ",← method (EquationRecursion.step s)]]
  let recursor := form "IndG" [.str "Nat",form "Params" [],
    form "Lam" [form "Pi" [.str "Nat",.str "Nat"]],cases,form "Indices" [],idx 0]
  return bind 0 (form ":" [.str name,form "Definition" [signature,form "Lam" [recursor]]])

def readSource (fuel : ℕ) (rows : J) : Option (Body false × Body true) := do
  let [.str "ScopedRecords",header,a,b,compiled] ← fields rows | none
  let [.str "Contextual",_,decl] ← fields header | none
  let [.str ":",.str name,_] ← fields decl | none
  guard (name.startsWith "rec." && header == bind 0 (form ":" [.str name,signature]))
  let pair := fun (l r : J) => do
    let z ← readBody false name fuel (← rhs name false l)
    let s ← readBody true name fuel (← rhs name true r)
    return (z,s)
  let (z,s) ← pair a b <|> pair b a
  guard (compiled == (← definition name z s))
  return (z,s)

def operand (j : J) : Option Arg := do
  if let some k := nat j then
    guard (k < 2^63)
    return .lit k
  let [.str "Slot",i] ← fields j | none
  return .reg (← nat i)

def readOp : J → Option IntegerMethod.Op
  | .str "+" => some .add
  | .str "-" => some .sub
  | .str "*" => some .mul
  | _ => none

def write (j : J) : Option Write := do
  let [.str "Set",i,o,a,b] ← fields j | none
  return ⟨← nat i,← readOp o,← operand a,← operand b⟩

def block (body : List J) : Option Block := do
  let last :: prev := body.reverse | none
  let writes ← prev.reverse.mapM write
  match ← fields last with
  | [.str "Return",a] => return ⟨writes,.result (← operand a)⟩
  | [.str "Tail",.str "scan-nat",args] =>
    let operands ← (← fields args).mapM operand
    guard (operands.length == 4)
    return ⟨writes,.again operands⟩
  | _ => none

def readPlan (input : J) : Option Plan := do
  let [.str "IntegerMethod",reads,root,loop] ← fields input | none
  guard (reads == .arr #[.str "scan-nat",.str "<=",.str "+",.str "*",.str "-"])
  let .str "Entry" :: m :: start :: init ← fields root | none
  guard (nat m == some 1 && nat start == some 0)
  let .str "scan-nat" :: arity :: base :: test :: body ← fields loop | none
  guard (nat arity == some 4 && nat base == some init.length)
  let [.str "Unless",address,.str "<=",counter,limit] ← fields test | none
  guard (counter == form "Slot" [Lean.toJson 0] && nat limit == some 0)
  let jump ← nat address
  let begin := init.length + 1
  guard (begin < jump && jump < begin + body.length)
  return ⟨← block init,← block (body.take (jump - begin)),← block (body.drop (jump - begin))⟩

end Mettapedia.Tools.Formats.MeTTa.EquationMethod
