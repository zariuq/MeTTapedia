module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphIngress
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphControls

import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphIngress
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphControls
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph.Controls
open Mettapedia.Languages.OpenTheory

def base : Graph := {types := #[.var (.global "A"),.var (.global "B"),
  .op 0 [0,0],.op 0 [0,1],.op 0 [1,1]]}

def typedLambda : Graph :=
  {base with terms := #[⟨.bound 0 0,0,1⟩,⟨.lam 0 0,2,0⟩]}

theorem correct_closed_and_open_metadata :
    (checkTerms typedLambda).isSome && !(closedB typedLambda 0) && closedB typedLambda 1 = true := by decide +kernel

/-- A raw author can lie to the inexpensive need field. Cold ingress detects
that the loose variable still needs its enclosing slot. -/
theorem forged_closed_bound :
    let fake := {base with terms := #[⟨.bound 0 1,1,0⟩]}
    closedB fake 0 && (checkTerms fake).isNone = true := by decide +kernel

theorem wrong_domain_cannot_close_a_bound_variable :
    let fake := {base with terms := #[⟨.bound 0 1,1,1⟩,⟨.lam 0 0,3,0⟩]}
    closedB fake 1 && (checkTerms fake).isNone = true := by decide +kernel

theorem repeated_keys_and_structural_cycles_are_refused :
    (checkTerms {base with terms := #[⟨.free x 0,0,0⟩,⟨.free x 0,0,0⟩]}).isNone &&
    (checkTerms {base with terms := #[⟨.app 0 0,0,0⟩]}).isNone &&
    (checkTerms {base with types := #[.op 0 [0,0]]}).isNone = true := by decide +kernel

def namedExample : Option (Graph × Id × Id) := do
  let (g,var) ← pushNamed base (.var x 0)
  let (g,other) ← pushNamed g (.var y 0)
  let (g,lam) ← pushNamed g (.abs x 0 var)
  let (g,app) ← pushNamed g (.app lam var)
  return (g,app,other)

def acceptance : Option (Bool × Bool × Bool × Bool) := do
  let (g,app,other) ← namedExample
  let old ← g.named[app]?
  let wrong ← g.named[other]?
  let forged := {g with named := g.named.setIfInBounds app {old with term := wrong.term}}
  return ((checkTerms g).isSome, checkNamed g, (betaNamed? forged app).isSome,checkNamed forged)

theorem forged_named_canonical_handle :
    acceptance = some (true,true,true,false) := by decide +kernel

def scopeFixture : Option (Graph × Id × Id) := do
  let (g,scopeA) ← pushScope base 0 0
  let (g,scopeB) ← pushScope g 0 1
  let (g,_) ← boundUse g scopeA scopeA
  let (g,other) ← boundUse g scopeB scopeB
  let openB ← g.uses[other]?
  return (g,scopeA,openB.term)

theorem retyped_sibling_transplant_refused :
    (do
      let (g,scopeA,b) ← scopeFixture
      let transplanted := {g with uses := g.uses.push ⟨scopeA,b⟩}
      return ((admitSyntax g).isSome,(admitSyntax transplanted).isNone))
      = some (true,true) := by decide +kernel

theorem cyclic_unused_scope_refused :
    (admitSyntax {base with scopes := #[⟨1,0⟩]}).isNone = true := by decide +kernel

/-- Recheck the cold source and resulting abstraction, including all shared
open intermediate nodes created beneath the new lambda. -/
def checkedDiamond (n : Nat) : Option (Nat × Nat × Nat) := do
  let (g,t,root) ← diamondGraph n
  let original ← admitSyntax g
  let body ← closeBody g x t root
  let (result,closed) ← lambdaCode body.graph t body.root
  let bank ← admitSyntax result
  guard (closedB result closed)
  return (original.size,body.visited,bank.size)

theorem checked_diamond_includes_open_intermediates :
    checkedDiamond 5 = some (12,12,24) := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph.Controls

end
