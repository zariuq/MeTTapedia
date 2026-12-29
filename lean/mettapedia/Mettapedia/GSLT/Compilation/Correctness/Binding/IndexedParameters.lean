module

public import Mettapedia.GSLT.Compilation.Correctness.DependentModules
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Parameters determined by a dependent judgment

The second input of `least(n, i)` can have type `Fin n`. Reading the
arguments independently would lose the index. Traverse a declaration
from left to right, substituting the preceding actual indices, and keep
the binder telescope on a function-valued field intact.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedParameters

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleSource
open ContextualOperationDeclarations (Argument Operation)
open JudgmentTelescopes (Rule Header Section)
open InductiveSyntax (Term Binder)
open LbnfDecode (Decode)

abbrev Values := List (String × Term)

def names : Term → List String
  | .name x => [x]
  | .app a b | .arrow a b => names a ++ names b
  | .pi x a b => names a ++ (names b).filter (· != x)
  | .project _ _ t => names t

def hide (vs : Values) (x : String) := vs.filter (·.1 != x)

def clear (vs : Values) (x : String) :=
  !vs.any fun p => (names p.2).contains x

def replace (vs : Values) : Term → Option Term
  | .name x => some ((vs.lookup x).getD (.name x))
  | .app f a => return .app (← replace vs f) (← replace vs a)
  | .arrow a b => return .arrow (← replace vs a) (← replace vs b)
  | .project f i t => return .project f i (← replace vs t)
  | .pi x t u => do
    guard (clear (hide vs x) x)
    return .pi x (← replace vs t) (← replace (hide vs x) u)

def parameter (vs : Values) (x : String) (slot : Argument) : Option Argument := do
  let mut env := vs
  let mut bs := #[]
  for b in slot.locals do
    bs := bs.push (Binder.mk b.name (← replace env b.type))
    env := hide env b.name
    guard (clear env b.name)
  return ⟨x,bs.toList,← replace env slot.result⟩

theorem parameter_preserves_index (x i j family : String) :
    parameter [(i,.name j)] x ⟨"",[],.app (.name family) (.name i)⟩ =
      some ⟨x,[],.app (if family = i then .name j else .name family) (.name j)⟩ := by
  by_cases same : family = i
  · subst family; simp [parameter,replace,List.lookup]
  · simp [parameter,replace,List.lookup,same,beq_eq_false_iff_ne.mpr same]

def index : Pattern → Option Term
  | .fvar x => some (.name x)
  | .apply f xs => do
    guard (f != Pattern.evalHead)
    return (← xs.mapM index).foldl Term.app (.name f)
  | _ => none

def operations : Section → List Operation
  | .objects (.inductives fs) => DependentFormation.interfaces fs
  | .objects (.operations ds) => ds
  | _ => []

def found (declared : List String) (fields : List (Argument × Pattern)) : List Argument := Id.run do
  let mut vs := []
  let mut result := #[]
  for (slot,v) in fields do
    if let .fvar x := v then
      if !declared.contains x then
        if let some a := parameter vs x slot then result := result.push a
    if let some value := index v then vs := (slot.name,value) :: vs
  return result.toList

def constructors (known : List String) (ops : List Operation) : Pattern → List Argument
  | .apply f xs =>
    let direct := match ops.find? (·.name == f) with
      | some op => found known (op.arguments.zip xs)
      | none => []
    direct ++ xs.flatMap (constructors known ops)
  | _ => []

def complete (parts : List Section) (r : Rule) : Rule := Id.run do
  let some header := (JudgmentTelescopes.headers parts).find? (·.name == r.conclusion.head) | return r
  let args := r.conclusion.args
  let known := r.arguments.map (·.name)
  let mut inferred := #[]
  let nested := args.flatMap (constructors known (parts.flatMap operations))
  for a in found known (header.fields.zip args) ++ nested do
    if !inferred.any (fun (b : Argument) => b.name == a.name) then inferred := inferred.push a
  return {r with arguments := r.arguments ++ inferred.toList}

#print axioms parameter_preserves_index

end Mettapedia.GSLT.Compilation.Correctness.IndexedParameters
