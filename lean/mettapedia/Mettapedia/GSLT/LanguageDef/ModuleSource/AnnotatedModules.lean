module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.OwnedDeclarations

/-!
# A family of dependent declarations over a module application

The family travels with the value at a theory variable. A shared
value keeps its instance, a fresh application receives a new instance,
and a join uses the ordered union of the two declaration families.
The ordinary evaluator supplies the object actions and validates the
selected application. Selection compares the complete interpreted
value with that independent evaluation before exposing its declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Owned

open LbnfDecode (Decode)

variable {A : Type} [Action A]

structure Source (A : Type) where
  document : Document
  declarations : List (String × List (Placement A))

abbrev Library (A : Type) := List (String × Source A)

def Source.select (d : Source A) (name : Path) (args : List Expr := []) : Source A :=
  {d with document.presentation.entry := some (name,args)}

def Source.plain (lib : Library A) : List (String × ModuleData) :=
  lib.map fun p => (p.1,p.2.document.presentation)

abbrev Evaluation := StateT Nat (Except String)

structure Closure (A : Type) [Action A] where
  owner : String
  run : List (Family A) → Evaluation (Family A)

abbrev Functions (A : Type) [Action A] := List (Path × Closure A)
abbrev Bindings (A : Type) [Action A] := List (String × Family A)

variable [DecidableEq A] (functions : Functions A) (inst : Nat)

mutual
def value (locals : Bindings A) : Expr → Evaluation (Family A)
  | .ref x => do
    let some v := locals.lookup x | throw s!"unbound theory variable {x}"
    return v
  | .apply f args => do
    let some call := functions.lookup f | throw s!"unknown theory {f}"
    call.run (← values locals args)
  | .join l r => do
    let first ← value locals l
    let second ← value locals r
    StateT.lift (first.join second)
  | .letIn x e body => do
    let xVal ← value locals e
    value ((x,xVal)::locals) body
  | .extend base blocks => do
    let start ← match base with
      | some body => value locals body
      | none => pure .empty
    StateT.lift (start.extend inst "" [] blocks)

def values (locals : Bindings A) : List Expr → Evaluation (List (Family A))
  | [] => pure []
  | x :: xs => return (← value locals x) :: (← values locals xs)
end

/-- Only the outer declaration sequence belongs to this theory.
An intervening let expression or applied theory retains its own owner. -/
def body (owner : String) (items : List (Placement A)) (locals : Bindings A) :
    Expr → Evaluation (Family A)
  | .extend base blocks => do
    let start ← match base with
      | some expression => value functions inst locals expression
      | none => pure .empty
    StateT.lift (start.extend inst owner items blocks)
  | expression => do
    let start ← value functions inst locals expression
    StateT.lift (start.extend inst owner items [])

def abstraction (owner : String) (theory : Theory) (extra : List (Placement A)) :
    Decode (Closure A) := do
  let parameters ← theory.params.mapM fun p => do
    let some expected := functions.lookup p.theory | throw s!"unknown parameter interface {p.theory}"
    return (p.name,expected.owner)
  return ⟨owner,fun args => do
    unless parameters.length == args.length do throw s!"wrong arity for {owner}"
    for ((x,needed),arg) in parameters.zip args do
      unless arg.objects.instanceOf.contains needed do throw s!"{x} requires {needed}"
    let i ← get
    set (i+1)
    let selected ← body functions i owner extra ((parameters.map Prod.fst).zip args) theory.body
    return {selected with objects.instanceOf := (owner :: selected.objects.instanceOf).eraseDups}⟩

def environment (lib : Library A) : Nat → Source A → Decode (Functions A)
  | 0,_ => throw "cyclic declaration import"
  | n+1,source => do
    let m := source.document.presentation
    unless (m.imports.map Import.qualifier).Nodup do throw "duplicate import qualifier"
    unless (m.theories.map Theory.name).Nodup do throw "duplicate theory"
    unless (source.declarations.map Prod.fst).Nodup do throw "duplicate declaration owner"
    let mut scope : Functions A := []
    for edge in m.imports do
      let some d := lib.lookup edge.file | throw s!"missing declaration source {edge.file}"
      let imported ← environment lib n d
      scope := scope ++ (imported.filter (·.1.length == 1)).map fun p =>
        (edge.qualifier :: p.1,p.2)
    for t in m.theories do
      let some items := source.declarations.lookup t.name | throw s!"missing owner of {t.name}"
      let f ← abstraction scope (m.name ++ "." ++ t.name) t items
      scope := scope ++ [([t.name],f)]
    return scope

def apply (lib : Library A) (input : Source A) : Decode (Family A) := do
  unless (lib.map Prod.fst).Nodup do throw "duplicate declaration dependency"
  let some (entry,args) := input.document.presentation.entry | throw "no selected theory"
  let env ← environment lib (lib.length+1) input
  (value env 0 [] (.apply entry args)).run' 0

def same (v w : Value) : Bool :=
  v.entries == w.entries && v.exports == w.exports && v.instanceOf == w.instanceOf &&
    v.binaryCollections == w.binaryCollections && v.declaredBare == w.declaredBare &&
      v.operations == w.operations && v.lexical == w.lexical && v.literalScopes == w.literalScopes

theorem same_iff (v w : Value) : same v w ↔ v = w := by
  cases v
  cases w
  simp [same,and_assoc]

def select (lib : Library A) (input : Source A) (original : Value) : Decode (Family A) := do
  let outcome ← apply lib input
  unless same outcome.objects original do throw "the declarations belong to a different application"
  return outcome

theorem selected_iff (lib : Library A) (input : Source A) (v : Value) (result : Family A) :
    select lib input v = .ok result ↔
      apply lib input = .ok result ∧ result.objects = v := by
  unfold select
  cases h : apply lib input with
  | error msg => simp [bind,Except.bind]
  | ok r =>
    by_cases valid : r.objects = v
    · simp [bind,Except.bind,pure,Except.pure,(same_iff _ _).mpr valid]
      rintro rfl
      exact valid
    · have mismatch : same r.objects v = false := Bool.eq_false_iff.mpr (mt (same_iff ..).mp valid)
      simp [bind,Except.bind,mismatch]
      rintro rfl
      exact valid

end Mettapedia.GSLT.LanguageDef.ModuleSource.Owned

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Owned.selected_iff
