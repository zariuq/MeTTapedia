module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeViews
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeViews
-- Upstream Init/Batteries bodies needed for kernel reduction in decide proofs.
import all Batteries.Data.List.Basic
import all Init.Data.Array.Basic
import all Init.Data.Array.Lex.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Char.Basic
import all Init.Data.List.Sort.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Compare
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.ToSlice
import all Init.Data.UInt.Basic
import all Init.Prelude

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted.Controls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeSignature

-- The equality schema is A → A → bool. The other constant is monomorphic.
protected def world : World := {
  registry := ⟨#[2,0],#[3,1]⟩
  initial := {types := #[.var (Name.global "A"),.op 1 [],.op 0 [0,1],.op 0 [0,2]]}
  grants := #[] }
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted.Controls (world)

private def exampleRun : Option Bool := do
  let s ← start world
  guard (s.build (.typeRow (.op 2 []))).isNone
  guard (s.build (.typeRow (.op 1 [0]))).isNone
  guard (s.build (.namedRow (.const 2 1))).isNone
  guard (s.build (.namedRow (.const 0 1))).isNone
  guard (s.build (.namedRow (.const 1 3))).isNone
  let (s,_) ← s.build (.namedRow (.const 1 1))
  let (s,n) ← s.build (.namedRow (.var (Name.global "x") 1))
  let x := (← s.store.graph.named[n]?).term
  guard (s.dag ⟨.axiom 0,[],("grant",0)⟩).isNone
  let s ← s.dag ⟨.refl x,[],("dag",0)⟩
  let s ← s.flat #[.trans] ⟨0,[0,0],("flat",1)⟩
  let s ← s.frame (.enter .trans ("frames",2))
  let s ← s.frame (.cite 1)
  let s ← s.frame (.cite 0)
  let s ← s.frame .ret
  let a ← HOLNativeInference.view s.store 0
  let b ← HOLNativeInference.view s.store 2
  return s.frames.isEmpty && s.store.proofs.size == 3 && a == b &&
    (← s.store.proofs[1]?).parents == [0,0] && (← s.store.proofs[2]?).parents == [1,0]

#guard exampleRun == some true

private def badBank : Graph := {world.initial with
  terms := #[⟨.const 2 1,1,0⟩]}

#guard (start {world with initial := badBank}).isNone
#guard (start {world with registry := ⟨#[2,0],#[1]⟩}).isNone

-- Both uses of A in the declared equality type must acquire the same type.
private def mismatched : Graph := {world.initial with
  types := world.initial.types ++ #[.op 0 [1,1],.op 0 [0,4],.op 0 [1,4]]}

#guard (matchType mismatched 3 6).isSome
#guard (matchType mismatched 3 5).isNone
-- Build a receiver declaration with 80 distinct parameters and one with an
-- exponentially large tree unfolding. Matching keeps one target per source ID.
private def wide : Option Bool := do
  let mut g := world.initial
  let mut schema : Id := 1
  let mut actual : Id := 1
  for i in [:80] do
    let (a,t) ← mkType g (.var (Name.global s!"v{i}"))
    let (b,p) ← mkArrow a schema t
    let (c,q) ← mkArrow b actual 1
    schema := p
    actual := q
    g := c
  let bindings ← matchType g schema actual
  return bindings.bindings.length == 80

private def diamond : Option Bool := do
  let mut g := world.initial
  let mut schema : Id := 0
  let mut actual : Id := 1
  for _ in [:48] do
    let (s,p) ← mkArrow g schema schema
    let (a,q) ← mkArrow s actual actual
    schema := p
    actual := q
    g := a
  let p ← matchType g schema actual
  let (g',wrong) ← mkArrow g actual 1
  return p.bindings.length == 1 && (matchType g' schema wrong).isNone

#guard wide == some true
#guard diamond == some true
protected def continued : Option Bool := do
  let s ← start world
  let (s,id) ← s.build (.namedRow (.var (.global "p") 1))
  let p := (← s.store.graph.named[id]?).term
  let calls : List (HOLNativeSession.View × HOLNativeInference.Instruction) := [
    (.frames,⟨.refl p,[],("call",0)⟩),
    (.flat,⟨.trans,[0,9],("refused",1)⟩),
    (.dag,⟨.trans,[0,0],("call",2)⟩)]
  let (out,store) := HOLNativeSession.observeCalls s calls
  let last ← store.proofs[1]?
  return out == [some 0,none,some 1] && store.proofs.size == 2 &&
    last.parents == [0,0] && last.origin == ("call",2)
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted.Controls (continued)

theorem continue_after_refusal : continued = some true := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeHosted.Controls
