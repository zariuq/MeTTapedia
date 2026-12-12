module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession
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

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeDeclarations HOLNativeInference

protected def table : DeclTable := ⟨⟨#[2,0],#[3,1]⟩,
  #[.global "fun",.global "bool"],#[.global "=",.global "c"]⟩
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls (table)
protected def initial : Graph := {types := #[.var (.global "A"),.op 1 [],.op 0 [0,1],.op 0 [0,2]]}
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls (initial)

/-- Define d := c and a subtype inhabited by c, using the theorem c = c as
existence witness for (= c). Cite both new laws in the same live store. -/
protected def mixed : Option Bool := do
  let s ← start table initial #[]
  let (s,nc) ← s.build (.namedRow (.const 1 1))
  let c := (← s.store.graph.named[nc]?).term
  guard (s.define (.global "c") nc ("D",0)).isNone
  let (s,v) ← s.build (.namedRow (.var (.global "x") 1))
  guard (s.define (.global "d") v ("D",0)).isNone
  let s ← s.define (.global "d") nc ("D",0)
  guard (s.define (.global "d") nc ("D",0)).isNone
  let s ← s.flat #[.refl c] ⟨0,[],("E",1)⟩
  let (s,unary) ← s.build (.typeRow (.op 0 [1,1]))
  let (s,binary) ← s.build (.typeRow (.op 0 [1,unary]))
  let (s,ne) ← s.build (.namedRow (.const 0 binary))
  let (s,pred) ← s.build (.namedRow (.app ne nc))
  let n := Name.global "D"
  let a := Name.global "absD"
  let b := Name.global "repD"
  guard (s.defineType n a b [] pred 20 ("T",2)).isNone
  guard (s.defineType n a a [] pred 1 ("T",2)).isNone
  guard (s.defineType n a b [] pred 0 ("T",2)).isNone
  let s ← s.defineType n a b [] pred 1 ("T",2)
  guard (s.defineType n a b [] pred 1 ("T",2)).isNone
  let s ← s.frame (.enter .deductAntisym ("use",3))
  let s ← s.frame (.cite 2)
  let s ← s.frame (.cite 3)
  let s ← s.frame .ret
  let left ← s.store.proofs[2]?
  let right ← s.store.proofs[3]?
  let use ← s.store.proofs[4]?
  let .absRep e := left.rule | none
  let .repAbs f := right.rule | none
  return s.frames.isEmpty && s.store.proofs.size == 5 && e == f && left.parents == [1] &&
    right.parents == [1] && use.parents == [2,3] && (← view s.store 4).grants.isEmpty
open Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls (mixed)

theorem definitions_feed_frames : mixed = some true := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls
