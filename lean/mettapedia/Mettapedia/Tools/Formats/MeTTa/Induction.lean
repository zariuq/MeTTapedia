module

public import Mettapedia.Languages.MeTTa.Relay.InductionArticle
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
public import Lean.Data.Json

/-! Scoped telescopes and constructor paths used for both path and
signature review. Reading the syntax alone does not establish a type. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.MeTTa.Induction

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths
open Mettapedia.Languages.MeTTa.Relay.InductionArticle

abbrev J := Lean.Json

def items : J → Option (List J)
  | .arr xs => some xs.toList
  | _ => none

/-- A reader can explicitly supply the rule which turns a named
elimination into an application spine. The structural reader and
ordinary signature reader have no user-defined eliminators in scope. -/
abbrev Elimination := List J → Option (DeclName × List J)

/-- Constructor order is not significant. Both cases must occur
once; the bound names are translated before exposing the recursor. -/
def natCases : List J → Option (DeclName × List J)
  | [.str "Nat",ps,motive,cs,ns,major] => do
    let [.str "Params"] ← items ps | none
    let [.str "Indices"] ← items ns | none
    let [.str "Cases",a,b] ← items cs | none
    let [.str "Case",.str k,x] ← items a | none
    let [.str "Case",.str j,y] ← items b | none
    match k,j with
    | "zero","succ" => return (`IndG,[motive,x,y,major])
    | "succ","zero" => return (`IndG,[motive,y,x,major])
    | _,_ => none
  | _ => none

def primitive (more : Elimination) (parts : List J) : Option (DeclName × List J) :=
  natCases parts <|> more parts

/-- Ground values have their own channels. Neither the name of a
Boolean nor a nonnegative integer encodes a Boolean literal. -/
structure Literals where
  unit : DeclName
  boolean : Bool → DeclName

def readUsing (literals : Option Literals) (eliminate : Elimination) (written references : Bool) : ℕ → (n : ℕ) → J → Option (ATm Nat n)
  | 0, _, _ => none
  | _, _, .bool b => literals.map fun g => .const (g.boolean b)
  | _, _, .str s => some (.const (Lean.Name.mkSimple s))
  | size+1, n, node => do
    let recAt := readUsing literals eliminate written references size
    match ← items node with
    | [] => return .const (← literals).unit
    | [.str "idx",i] =>
      let k ← i.getNat?.toOption
      if h : k < n then some (.var ⟨k,h⟩) else none
    | [.str "Sort",l] => return .head (← l.getNat?.toOption)
    | [.str "Pi",a,b] => return .pi (← recAt n a) (← recAt (n+1) b)
    | [.str "Sigma",a,b] => return .sigma (← recAt n a) (← recAt (n+1) b)
    | [.str "Lam",body] => return .lamBare (← recAt (n+1) body)
    | [.str "Lam",A,body] =>
      guard written
      return .lamTyped (← recAt n A) (← recAt (n+1) body)
    | [.str "Ann",A,t] =>
      -- A typed identity checks the claimed domain before returning t.
      -- Neither A nor t moves under the synthetic binder.
      guard written
      return .ascribe (← recAt n A) (← recAt n t)
    | [.str "J",A,x,P,d,y,p] =>
      guard references
      return (← [A,x,P,d,y,p].mapM (recAt n)).foldl ATm.app (.const `J)
    | .str "IndG" :: parts =>
      guard references
      let (key,args) ← primitive eliminate parts
      return (← args.mapM (recAt n)).foldl ATm.app (.const key)
    | .str "Ref" :: .str f :: args =>
      guard references
      return (← args.mapM (recAt n)).foldl ATm.app (.const (Lean.Name.mkSimple f))
    | [.str "Pair",x,y] => return .pair (← recAt n x) (← recAt n y)
    | [.str "Id",t,x,y] => return .id (← recAt n t) (← recAt n x) (← recAt n y)
    | [.str "Fst",p] => return .fst (← recAt n p)
    | [.str "Snd",p] => return .snd (← recAt n p)
    | [.str "Refl",x] => return .refl (← recAt n x)
    | [.str "App",f,x] => return .app (← recAt n f) (← recAt n x)
    | .str f :: x :: args =>
      guard (!["Pi","Sigma","Lam","Pair","Id","Fst","Snd","App","Refl","Sort","idx","Ann",
        "Code","quote","Unquote","CodeApp","IndG","J","Ref"].contains f)
      return (← (x::args).mapM (recAt n)).foldl ATm.app (.const (Lean.Name.mkSimple f))
    | _ => none

def readWith := readUsing none

def readAnnotated := readWith (fun _ => none)

/-- A structural article must not erase a written lambda domain
which could itself mention the family. -/
def readTerm (fuel n : Nat) (j : J) : Option (Term n) :=
  ATm.erase <$> readAnnotated false false fuel n j

def position : ℕ → J → Option Shape
  | 0, _ => none
  | _, .str "Data" => some .data
  | _, .str "Child" => some .child
  | k+1, node => do
    match ← items node with
    | [.str "Each",body] => return .each (← position k body)
    | [.str "Components",a,b] => return .split (← position k a) (← position k b)
    | _ => none

def readEntry (fuel : ℕ) (j : J) : Option Entry := do
  let [.str label,body,printed] ← items j | none
  let .str "Fields" :: qs ← items printed | none
  return ⟨Lean.Name.mkSimple label, ← readTerm fuel 0 body, ← qs.mapM (position fuel)⟩

def article (line : String) : Option Article := do
  let j ← (Lean.Json.parse line).toOption
  let [.str "Induction",.str name,value] ← items j | none
  let [.str "Inductive",k,kind,ctors] ← items value | none
  let .str "Constructors" :: rows ← items ctors | none
  let fuel := line.utf8ByteSize
  return ⟨Lean.Name.mkSimple name, ← k.getNat?.toOption, ← readTerm fuel 0 kind,
    ← rows.mapM (readEntry fuel)⟩

end Mettapedia.Tools.Formats.MeTTa.Induction
