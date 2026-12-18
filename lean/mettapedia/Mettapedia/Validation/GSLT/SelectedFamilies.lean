module

public import Mettapedia.Validation.GSLT.GuardedFamilies
public import Mettapedia.GSLT.Compilation.Correctness.SelectedFamilies

/-!
# Free and bound names in a selected family of ordinary rewrites

The declarations and local telescopes come from the module. Each
candidate supplies typed values for precisely the named parameters of
that clause. A local assumption, the ambient name a, a constructor and
a name bound by Lam are four different possible arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.Selected

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open GuardedFamilies
open FamilyFormation (Site AssignmentAt)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations ParameterTerms position)
open PremiseValues (Any Item)
open ModuleGrammar

variable {H : Sorts} (d : Declarations H) {Γ : TyEnv H}

def construct (label : String) (s : Ty H Unit) (bs : TyEnv H) {t : Ty H Unit}
    (arg : Item (world d) (bs ++ Γ) t) : Option (Item (world d) Γ s) := do
  let i ← position (fun c => c.body.label == label) d.constructors
  let op : Constructor.Operator (constructors d) Unit := .declared ⟨.inl i,fun _ => basic⟩
  if valid : op.arity = [(bs,t)] then
    if ok : op.result = s then
      return .op (.inl ⟨op,ok⟩)
        (castArgsArity (T := ParameterTerms (constructors d) (world d)) valid.symm (.cons arg .nil))
    else none
  else none

abbrev Bindings (Γ : TyEnv H) := List (String × Any (world d) Γ)

def instantiate (s : Site d) (Ω : TyEnv H) (inputs : Bindings d Ω) :
    Option (Call d) := do
  let env := FamilyFormation.Scope d s.position s.arguments
  guard (inputs.map Prod.fst == env.context.map Prod.fst)
  let σ : FamilyFormation.ArgumentsAt d (V := Unit) s.position := fun _ => basic
  let decl := (SortInstantiation.change (constructors d) (relations d) σ).frame
    (ParametricSource.frame env)
  let value : (i : Fin env.context.length) →
      Option (Item (world d) ((decl.arity i).1 ++ Ω) (decl.arity i).2) := fun i => do
    let some ⟨a,t⟩ := inputs.lookup (env.context.get i).1 | none
    let arity := decl.arity i
    if scope : Ω = arity.1 ++ Ω then
      if ty : a = arity.2 then
        some (castTermCtx (T := ParameterTerms (constructors d) (world d)) scope (ty ▸ t))
      else none
    else none
  if all : (List.finRange env.context.length).all (fun i => (value i).isSome) then
    let θ : AssignmentAt d (world d) Ω s.position s.arguments σ := fun i =>
      (value i).get (List.all_eq_true.mp all i (List.mem_finRange i))
    let j := GuardedPremises.supply θ (GuardedPremises.unit (world d)) (GuardedPremises.empty (world d))
      (SortInstantiation.atContext σ s.body.2)
    return ⟨⟨Ω,[],j⟩,FamilyFormation.Replay.offer d (world d) (.rule s Ω σ θ)⟩
  else none

variable (e : Entry) (R : TypedOccurrenceReader.Reading e.language) (ids : List R.Selection)

def call (label : String) (scope : TyEnv (ParametricDecode.heads R.source.families))
    (inputs : Bindings (SelectedFamilies.compile R ids) scope) :
    Option (Call (SelectedFamilies.compile R ids)) := do
  let model := SelectedFamilies.compile R ids
  let i ← position (fun r => r.body.label == label) model.rules
  let s ← SelectedFamilies.instanceAt R ids i
  instantiate model s scope inputs

def verify (root : Call (SelectedFamilies.compile R ids)) (n : Nat) : Bool :=
  let model := SelectedFamilies.compile R ids
  letI : DecidableEq (world model).Names := names model
  SelectedFamilies.replay R ids (world model) (guards model) root.request
    (.enter root.citation :: List.replicate n .test ++ [.yield ()])

def observations : Option (List (String × Bool)) := do
  let sig := ParametricDecode.heads R.source.families
  let model := SelectedFamilies.compile R ids
  if hn : sig "Name" = some 0 then
    if ht : sig "Term" = some 0 then
      let name : Ty sig Unit := .con "Name" [] hn
      let term : Ty sig Unit := .con "Term" [] ht
      let a := atom model (Γ := []) name 0
      let b := atom model (Γ := []) name 1
      let const ← nullary model (Γ := []) name "Constant"
      let varA ← construct model "Var" term [] (Γ := []) a
      let varB ← construct model "Var" term [] (Γ := []) b
      let bound ← construct model "Var" term [] (Γ := [name]) (.var .zero : Item (world model) [name] name)
      let shadowed ← construct model "Lam" term [name] (Γ := []) bound
      let openA ← construct model "Var" term [] (Γ := [name]) (weaken a)
      let captured ← construct model "Lam" term [name] (Γ := []) openA
      let apart := fun n t => call e R ids "Apart" [] [("name",⟨name,n⟩),("body",⟨term,t⟩)]
      let literal := fun t => call e R ids "Literal" [] [("body",⟨term,t⟩)]
      let under := fun t => call e R ids "Apart" [name] [("name",⟨name,.var .zero⟩),("body",⟨term,t⟩)]
      let all := fun t => call e R ids "AllApart" [] [("name",⟨name,a⟩),
        ("items",⟨_,PremiseValues.literal .hashBag term [shadowed,t]⟩)]
      let run := verify e R ids
      let input := ids.map (ModuleReplay.record R)
      let head :: tail := input | none
      let fresh ← literal varB
      let wrong ← literal varA
      letI : DecidableEq (world model).Names := names model
      let shifted := ({head with position := e.language.rewrites.length} :: tail)
      let extra := {head with supplied := .con "Name" [] hn :: head.supplied} :: tail
      return [
        ("ordered source declarations",ids.map (·.position) == List.finRange e.language.rewrites.length),
        ("checked source", (SelectedFamilies.read R e input).isSome),
        ("repeated position", (SelectedFamilies.read R e (head :: input)).isSome),
        ("missing position", (SelectedFamilies.read R e shifted).isNone),
        ("invented sort argument", (SelectedFamilies.read R e extra).isNone),
        ("unselected declaration", !FamilyFormation.Replay.verify model (world model) (guards model)
          (fun _ _ => False) fresh.request [.enter fresh.citation,.test,.yield ()]),
        ("wrong citation", !SelectedFamilies.replay R ids (world model) (guards model) wrong.request
          [.enter fresh.citation,.test,.yield ()]),
        ("different",run (← apart a varB) 1),
        ("same",!run (← apart a varA) 1),
        ("constructor",!run (← apart const varB) 1),
        ("shadowed",run (← apart a shadowed) 1),
        ("free under a binder",!run (← apart a captured) 1),
        ("literal",run fresh 1),
        ("literal occurs",!run wrong 1),
        ("literal under a binder",!run (← literal captured) 1),
        ("literal shadowing",run (← literal shadowed) 1),
        ("omitted literal test",!run fresh 0),
        ("each fresh",run (← all varB) 2),
        ("each occurs",!run (← all varA) 2),
        ("opened name",run (← under openA) 1),
        ("opened occurrence",!run (← under bound) 1)]
    else none
  else none

def check (entry : Entry) : Except String (List (String × Bool)) := do
  let r ← TypedOccurrenceReader.read entry.language []
  let ids ← (List.finRange entry.language.rewrites.length).mapM fun i => do
    let s ← r.propose i
    return s.val
  unless SelectedFamilies.forms r ids do throw "unsolved guarded family"
  let some seen := observations entry r ids | throw "could not form the typed examples"
  return seen

end Mettapedia.Validation.GSLT.Selected
