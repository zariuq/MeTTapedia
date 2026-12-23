module

public import Mettapedia.Tools.Formats.MeTTa.MaterialSignature
public import Mettapedia.Tools.Formats.MeTTa.TheoryQuestion

/-!
# Recover a constructor-table question from a named signature

Select the family, methods, word and target at the receiver. Read
their scoped syntax, including the predecessor and the recursive
argument in a natural fold. Positions in a method table refer only
to the earlier declarations. A position alone is not a source name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.FamilyQuestion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.MeTTa.Relay.InductionArticle (Article)
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation (Item Binding)
open Induction SignatureFormation

def slot (k : DeclName) : List DeclName → Option Pattern
  | [] => none
  | x :: xs =>
    if k = x then some (.apply "FirstRow" [])
    else return .apply "AfterRow" [← slot k xs]

def fields : List Pattern → Pattern
  | [] => .apply "NoFields" []
  | x :: xs => .apply "Field" [x,fields xs]

/-- Recover the index program from an intrinsically scoped term,
not from the expressions printed by the Transform reader. -/
def arithmetic (ds : List DeclName) : {n : ℕ} → Tm Nat n → Option Pattern
  | _,.var i => some (.bvar i)
  | _,.const `zero => some (.apply "Zero" [])
  | _,.const `Nat => some (.apply "Nat" [])
  | _,.sigma a b => return .apply "Sigma" [← arithmetic ds a,.lambda none (← arithmetic ds b)]
  | _,.pair a b => return .apply "Pair" [← arithmetic ds a,← arithmetic ds b]
  | _,.fst a => return .apply "Fst" [← arithmetic ds a]
  | _,.snd a => return .apply "Snd" [← arithmetic ds a]
  | _,.app (.const `succ) a => return .apply "Succ" [← arithmetic ds a]
  | _,.app (.lam b) a => return .apply "LetIndex" [← arithmetic ds a,.lambda none (← arithmetic ds b)]
  | _,.app (.const name) a => return .apply "Invoke" [← slot name ds,← arithmetic ds a]
  | _,.app (.app (.app (.app (.const `IndG) (.lam m)) z) (.lam (.lam s))) x =>
    return .apply "IndG" [.apply "Nat" [],.apply "Params" [],.lambda none (← arithmetic ds m),
      .apply "Cases" [.apply "ZeroCase" [← arithmetic ds z],
        .apply "NextCase" [.lambda none (.lambda none (← arithmetic ds s))]],
      .apply "Indices" [],← arithmetic ds x]
  | _,_ => none

def methods : List Binding → Option (List DeclName × Pattern)
  | [] => some ([],.apply "NoMethods" [])
  | b::bs => do
    guard (!b.opaqueBody)
    let .pi (.const `Nat) _ := b.type.erase | none
    let .lam body := b.value.erase | none
    let (keys,prior) ← methods bs
    return (b.name::keys,.apply "MethodBody" [.lambda none (← arithmetic keys body),prior])

def fibre (ds : List DeclName) (key : DeclName) {n : ℕ} (T : Tm Nat n) : Option Pattern := do
  let args ← Paths.spine key T []
  return .apply "Fibre" [fields (← args.mapM (arithmetic ds))]

def telescope (ds : List DeclName) (key : DeclName) : {n : ℕ} → Tm Nat n → Option Pattern
  | _,.pi a b => do
    let A ← if a == .const `Nat then pure (.apply "Nat" []) else fibre ds key a
    return .apply "Pi" [A,.lambda none (← telescope ds key b)]
  | _,t => fibre ds key t

def table (ds : List DeclName) (a : Article) : Option Pattern := do
  guard (a.params == 0)
  let types ← a.constructors.mapM fun c => telescope ds a.name c.body
  return types.foldr (fun t rest => .apply "Row" [t,rest]) (.apply "EndRows" [])

def build {n : ℕ} (tags : List DeclName) : Tm Nat n → List Pattern → Option Pattern
  | .app f x,more => do
    let a ← build tags x []
    build tags f (a :: more)
  | .const `zero,[] => some (.apply "Zero" [])
  | .const `succ,[x] => some (.apply "Succ" [x])
  | .const k,args => return .apply "Build" [← slot k tags,fields args]
  | _,_ => none

def arguments (defs : List Binding) (a : Article) (w T : Tm Nat 0) : Option (List Pattern) := do
  let (keys,prior) ← methods defs.reverse
  let entries ← table keys a
  let term ← build (a.constructors.map (·.label)) w []
  let .apply _ [xs] ← fibre [] a.name T | none
  return [prior,entries,term,xs]

mutual
def syntaxJson : Atom → Option J
  | .sym name => some (.str name)
  | .gnd (.int i) => some (Lean.toJson i)
  | .expr xs => return .arr (← listJson xs).toArray
  | _ => none
termination_by structural x => x

def listJson : List Atom → Option (List J)
  | [] => some []
  | x :: xs => return (← syntaxJson x) :: (← listJson xs)
termination_by structural xs => xs
end

structure Request where
  definitions : List Binding
  family : Article
  word : Tm Nat 0
  target : Tm Nat 0

def Request.arguments (q : Request) :=
  FamilyQuestion.arguments q.definitions q.family q.word q.target

/-- Only reconstruct the question here. Review of the signature,
proof and derivation is separate. -/
def named (source names witness target : Atom) :
    Except String (List Item × ℕ × J × J) := do
  let .expr (.sym "Declarations"::rows) := source | throw "expected a named declaration block"
  let .expr chosen := names | throw "expected names"
  let selected ← rows.mapM fun row => do
    let .expr [.sym ":",.sym name,_] := row | throw "expected one source declaration"
    return Atom.sym name
  unless chosen == selected do throw "different declarations"
  let some js := listJson rows | throw "invalid declaration syntax"
  let some t := syntaxJson witness | throw "invalid witness syntax"
  let some T := syntaxJson target | throw "invalid family application"
  let fuel := (Lean.Json.arr (t::T::js).toArray).compress.utf8ByteSize
  let (s,items) ← (block fuel base js).mapError Verdict.print
  (surface s fuel t).mapError Verdict.print
  (surface s fuel T).mapError Verdict.print
  return (items,fuel,t,T)

def request (source names witness target : Atom) :
    Except String Request := do
  let (items,fuel,t,T) ← named source names witness target
  let Item.family a :: earlier := items.reverse | throw "missing final family"
  let defs ← (earlier.reverse.mapM bindings).mapError Verdict.print
  let some w := telescopeTerm fuel t | throw "unsupported witness"
  let some U := telescopeTerm fuel T | throw "unsupported index"
  return ⟨defs,a,w,U⟩

/-- The host protocol distinguishes symbol names from strings in
printed constructor applications. Expressions retain every position. -/
def wire : ℕ → J → Option Atom
  | 0,_ => none
  | _+1,.str s => some (.gnd (.str s))
  | _+1,.bool b => some (.gnd (.bool b))
  | _+1,.obj o => do
    guard (o.size == 1)
    let some (.str key) := o.get? "symbol" | none
    return .sym key
  | _+1,.num n => do
    let i ← (Lean.Json.num n).getNat?.toOption
    return .gnd (.int i)
  | fuel+1,.arr xs => return .expr (← xs.toList.mapM (wire fuel))
  | _+1,_ => none

end Mettapedia.Tools.Formats.MeTTa.FamilyQuestion
