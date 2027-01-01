module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingManifest
public import Mettapedia.Languages.Lean.Spec.NestedChecks
public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservation
public import Mettapedia.Languages.Lean.Spec.AdmissionControls

/-!
# Two occurrences in the parameters of List

The source has a single constructor taking two lists. The supplied
constructor signatures for List are polymorphic. A list nested under
another list is discovered only when List.cons is specialized.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Examples

open _root_.Lean (Name BinderInfo)
open Block

abbrev Raw := _root_.Lean.Expr

def listFamily : InductDecl :=
  let u := Lean4Lean.VLevel.param 0
  let A := Expr.sort (.succ u)
  let tail := Expr.app (.const listName [u]) (.bvar 1)
  let head := Expr.bvar 0
  ⟨1,[A],[⟨listName,.forallE A A,[],.succ u,[
    ⟨listNilName,[A],[],[]⟩,
    ⟨listConsName,[A],[
      ⟨head,head,.succ u,.nonrecursive⟩,
      ⟨tail,tail,.succ u,.recursive [] 0 []⟩],[]⟩],none⟩]⟩

def env : Env :=
  (blockInfos natDecl false ++ blockInfos listFamily false).foldl Check.extendN Env.empty

def laws : List Equation := blockEqns natDecl false ++ blockEqns listFamily false

def installed (n : Name) : Option (List Name × Raw) :=
  let A : Raw := .sort (.succ (.param `u))
  let L : Nat → Raw := fun i => .app (.const listName [.param `u]) (.bvar i)
  if nameEqB n listNilName then some ([`u],.forallE `α A (L 0) .implicit)
  else if nameEqB n listConsName then some ([`u],.forallE `α A
    (.forallE `head (.bvar 0) (.forallE `tail (L 1) (L 2) .default) .default) .implicit)
  else none

inductive Argument where
  | pi (name : Name) (info : BinderInfo)
  | letE (name : Name) (nondep : Bool)
  | beta (name : Name) (info : BinderInfo)
  | tagged (name : Name)
  | bare
  | list (a : Argument)

def listOf (x : Raw) : Raw := .app (.const listName [.zero]) x

def Argument.raw : Argument → Raw
  | .pi n b => .forallE n (.const natName []) (.const `Across []) b
  | .letE n flag => .letE n (.const natName []) (.lit (.natVal 0)) (.const `Across []) flag
  | .beta n b => .app (.lam n (.const natName []) (.const `Across []) b) (.lit (.natVal 0))
  | .tagged n => .mdata ⟨[(n,.ofBool true)]⟩ (.const `Across [])
  | .bare => .const `Across []
  | .list a => listOf a.raw

def Argument.type : Argument → Expr
  | .pi _ _ => .forallE (.const natName []) (.const `Across [])
  | .letE _ _ => .letE (.const natName []) (.lit (.natVal 0)) (.const `Across [])
  | .beta _ _ => .app (.lam (.const natName []) (.const `Across [])) (.lit (.natVal 0))
  | .tagged _ | .bare => .const `Across []
  | .list a => .app (.const listName [.zero]) a.type

def Argument.field (a : Argument) : Field :=
  let domain := Expr.app (.const listName [.zero]) a.type
  ⟨domain,domain,.succ .zero,.nonrecursive⟩

def source (left right : Argument) : InductDecl :=
  ⟨0,[],[⟨`Across,.sort (.succ .zero),[],.succ .zero,
    [⟨`Across.mk,[],[left.field,right.field],[]⟩],none⟩]⟩

def inputs (p : Profile) (left right : Argument) : Input :=
  ⟨p,[],fun n => if nameEqB n `Across.mk then
    some (.forallE `left (listOf left.raw)
      (.forallE `right (listOf right.raw) (.const `Across []) .default) .default)
    else none,installed⟩

def x := Argument.pi `x .default
def y := Argument.pi `y .default

def variants : List (Argument × Argument) :=
  [(x,x),(x,y),(x,.pi `x .implicit),
   (.letE `x false,.letE `y false),(.letE `x false,.letE `x true),
   (.beta `x .default,.beta `y .default),(.beta `x .default,.beta `x .strictImplicit),
   (.tagged `x,.tagged `y),(.tagged `x,.bare),
   (.list x,.list y),(.list x,.list x),(x,.bare)]

def result (p : Profile) (l r : Argument) :=
  Spelling.expand (inputs p l r) env 16 (source l r) true .safe laws

def counts (p : Profile) (l r : Argument) : Option (Nat × Nat × Nat) :=
  match result p l r with
  | .error _ => none
  | .ok d => some (d.copies.length,d.auxiliary.ntypes,d.auxiliary.nminors)

def copies (p : Profile) : Option (List Nat) :=
  variants.mapM fun pair => (counts p pair.1 pair.2).map Prod.fst

def accepted (p : Profile) (l r : Argument) : Bool :=
  match result p l r with
  | .error _ => false
  | .ok d =>
    match checkExpansion env laws [natDecl,listFamily] d 48 with
    | .ok () => true
    | _ => false

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Examples
