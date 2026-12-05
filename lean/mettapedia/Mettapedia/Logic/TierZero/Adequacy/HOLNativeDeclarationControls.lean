import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeDeclarations HOLNativeInference

private def table : DeclTable := ⟨⟨#[2,0],#[3,1]⟩,
  #[.global "fun",.global "bool"],#[.global "=",.global "c"]⟩
private def initial : Graph := {types := #[.var (.global "A"),.op 1 [],.op 0 [0,1],.op 0 [0,2]]}

/-- Define d := c and a subtype inhabited by c, using the theorem c = c as
existence witness for (= c). Cite both new laws in the same live store. -/
private def mixed : Option Bool := do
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

theorem definitions_feed_frames : mixed = some true := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarationSession.Controls
