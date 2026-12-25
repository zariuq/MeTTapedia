module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSources
public import Mettapedia.GSLT.Compilation.Correctness.Presentations.ModuleTelescope
public import Mettapedia.GSLT.Compilation.Correctness.DependentGrammar
public import Mettapedia.Validation.GSLT.FamilyRecord

/-!
# Displaying the arguments of dependent declarations

Resolve a constant by its registered name. An index of a family is an
object term and retains its arguments. The ordinary arrow notation is
available exactly when the body of the product is independent of the
newest slot. A variable bound by a member traversal counts only other
member binders. Lambda and hypothetical variables count ordinary binders.

A pure congruence grants a position. It is recorded apart from the rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open FamilyRecord (array tag kind)
open LbnfDecode (Decode)
open ModuleGrammar (Files)
open IndCompiler.Contextual (Program Selection)

open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)
open ConstructorNames (collOf? collTyName collNilName collConsName)

/-- The selected declarations with a replayed formation of their rules
and a checked field for each position. -/
structure Checked where
  program : Program
  certificate : Receipts program.root.declarations
  accepted : program.accepts certificate

namespace Checked

variable (c : Checked)

abbrev theory := c.program.root

theorem registered : replay c.theory.entry c.theory.declarations c.certificate := by
  have both := c.accepted
  simp only [Program.accepts,Bool.and_eq_true] at both
  exact both.2

theorem formed : c.theory.Formed := c.theory.verified.mp ⟨c.certificate,c.registered⟩

end Checked

def issue (raw : Files Atom) (pick : Option String) : Decode Checked := do
  let choice : Selection :=
    {name := pick, advice := Motion.Binders.advise, providers := fun _ => return []}
  let p ← choice.read raw
  let t := p.root
  let some h := propose t.entry (Motion.allowanceFor t.entry t.declarations) t.declarations
    | throw "incomplete dependent formation search"
  if ok : p.accepts h then return ⟨p,h,ok⟩
  else throw "dependent formation did not replay"

def level : LevelExpr Nat → Json
  | .const n => toJson n
  | .param i => tag "param" [toJson i]
  | .succ a => tag "succ" [level a]
  | .max a b => tag "max" [level a,level b]

def sortLevel : Tower.Head → Json
  | .legacyGround => tag "ground" []
  | .sort (.const 0) => .str "Type"
  | .sort u => tag "universe" [level u]

inductive Slot where
  | formal (name : String)
  | bound
  | member
  | unused

abbrev Scope := List Slot

def roles (names : List String) : Scope := names.reverse.map Slot.formal

def index (scope : Scope) (i : Nat) : Decode Json := do
  let some role := scope[i]? | throw "variable outside the displayed telescope"
  let localSlots := (scope.take i).filterMap fun
    | .bound => some false
    | .member => some true
    | _ => none
  match role with
  | .formal x => return tag "var" [.str x]
  | .bound => return tag "bound" [toJson (localSlots.count false)]
  | .member => return tag "member" [toJson (localSlots.count true)]
  | .unused => throw "a nondependent product used its anonymous slot"

def asSort (v : Json) : Json :=
  match v with
  | .arr fields =>
    match fields.toList with
    | [.str "op",name] => name
    | .str "op" :: name :: args => array (name :: args)
    | [.str "var",.str name] => .str ("$" ++ name)
    | _ => v
  | _ => v

def append (field : Bool) (f x : Json) : Json :=
  match f with
  | .arr xs => match xs.toList.head? with
    | some (Json.str "op") => if field then .arr (xs.push x) else tag "apply" [f,x]
    | some (Json.str "apply") => .arr (xs.push x)
    | _ => tag "apply" [f,x]
  | _ => tag "apply" [f,x]

def items (k : CollType) (xs : List Json) (tail : Json) :=
  tag "items" [.str (kind k),array xs,tail]

def cons (k : CollType) (x tail : Json) : Json :=
  match tail with
  | .arr #[.str "items",.str name,.arr xs,rest] =>
    if name == kind k then items k (x :: xs.toList) rest else items k [x] tail
  | _ => items k [x] tail

/-- The selected display name and field count of a declared constant.
Additional universes have a name in the indexed grammar. The proof
ledger retains their parameter indices. -/
structure Symbols where
  lookup : DeclName → Option (String × Nat)
  levels : List String := []

def symbols (entry : Entry) : Symbols where
  lookup c := (entry.view.find? (·.name == c)).map fun row => (row.source.label,row.after.arity)

variable (e : Symbols)

def label (c : DeclName) : String :=
  ((e.lookup c).map Prod.fst).getD c.toString

def universeName : Tower.Head → Json
  | .sort (.param i) => (e.levels[i]?.map Json.str).getD (sortLevel (.sort (.param i)))
  | u => sortLevel u

/-- A function returned by an operation can be applied to further
operands. These are separate from the declared fields of the operation. -/
def nextField {n : Nat} (f : Term n) : Bool :=
  match Objects.rigid f with
  | none => false
  | some (c,k) => (e.lookup c).any (fun row => k < row.2)

/-- Use the elaborated application spine, including the field order
chosen by the interpretation of a replaced constructor. -/
def term : {n : Nat} → Scope → Term n → Decode Json
  | _,scope,.var i => index scope i.val
  | _,_,.const c =>
    let name := label e c
    return match Motion.nominalName? name with
      | some word => tag "literal" [.str word]
      | none => tag "op" [.str name]
  | _,_,.head u => return universeName e u
  | _,scope,.app f x => do
    let value ← term scope x
    match f with
    | .const c =>
      if let some k := collOf? collTyName c then return tag (kind k) [asSort value]
      if let some k := collOf? collNilName c then return items k [] .null
    | .app (.app (.const c) _) first =>
      if let some k := collOf? collConsName c then return cons k (← term scope first) value
    | _ => pure ()
    return append (nextField e f) (← term scope f) value
  | _,scope,.lam b => return tag "lam" [← term (.bound :: scope) b]
  | _,scope,.pi a b => do
    let dependent := !Motion.absent 0 b
    let body ← term ((if dependent then .bound else .unused) :: scope) b
    return tag (if dependent then "pi" else "arrow") [asSort (← term scope a),asSort body]
  | _,scope,.sigma a b =>
    return tag "sigma" [asSort (← term scope a),asSort (← term (.bound :: scope) b)]
  | _,scope,.id a x y =>
    return tag "identity" [asSort (← term scope a),← term scope x,← term scope y]
  | _,scope,.pair a b => return tag "pair" [← term scope a,← term scope b]
  | _,scope,.fst x => return tag "fst" [← term scope x]
  | _,scope,.snd x => return tag "snd" [← term scope x]
  | _,scope,.refl x => return tag "refl" [← term scope x]
termination_by structural _ _ t => t

def sort {n : Nat} (scope : Scope) (t : Term n) : Decode Json :=
  (term e scope t).map asSort

/-- Field order is the declaration order. Lookup weakens each type into
the complete telescope before naming the variables it can mention. -/
def fields {n : Nat} (names : List String) (Γ : Context n) : Decode Json := do
  unless names.length = n do throw "field names and the registered telescope differ in length"
  let ts ← (List.finRange n).mapM fun i => sort e (roles names) (Γ.lookup i.rev)
  return array (names.zipWith (fun x t => array [.str x,t]) ts)

end Mettapedia.Validation.GSLT.TelescopeRecord
