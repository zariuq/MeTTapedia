module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofListings
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofHistories
public import Mettapedia.GSLT.Compilation.Correctness.TypedOpenSearch
public import Mettapedia.Validation.GSLT.TypedProofDiagram

/-!
# Two proofs from the question alone

The language has two declarations with the same conclusion. Search
receives only a typed request and the two terms. It must return both
proofs, including under a local binder and in a free type context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofSupply

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Roots (Question)
open RuleObservations (positions)
open DependentJudgments (report)
open TypedProofDiagram (subject typ rules)
open InterpretedDiagram (a b)

def inquiry (types : Roots.Context) (localTypes : List TypeExpr) (x y z : Pattern) :
    Question := (types,localTypes,typ,typ,subject 2 x y,z)

def run : Decode Nat := do
  let some A := (rules 2).pick (RuleObservations.File.direct 4096)
    | throw "the wider signature did not elaborate"
  let read := fun request =>
    (Question.proofs A request 2 0).map fun p => positions p.data.proof
  let ask := fun context slots =>
    inquiry context slots (.bvar 0) (.fvar "parameter") (.bvar 0)
  let standard := [("parameter",typ)]
  let shadow := ("parameter",TypeExpr.base "Other") :: standard
  let closed := inquiry [] [] a b a
  let underBinder := ask standard [typ]
  let take := fun (request : Question) => Question.proofs A request 2 0
  let [first,second] := take underBinder | throw "expected both independent open proofs"
  let table : Roots.Table.Object :=
    ⟨A,3,fun i => if i.val = 1 then second else first⟩
  let same := fun i j => Roots.Table.coincides table i j .same
  let ends := fun i j => Roots.Table.coincides table i j (.meet .target .target)
  let last : Roots.Table.Object := ⟨A,1,fun _ => first⟩
  let merge : Roots.Table.Specification := ⟨⟨[],id,fun _ => 0⟩,[0,0,0]⟩
  let some arrow := Roots.Table.read table last merge 0 | throw "the two proofs did not merge"
  let prices := fun (xs : List (Option Nat)) => RuleObservations.Table.positions xs
  let keeps := fun xs ys => Roots.Weights.test (prices xs) (prices ys) arrow.1
  let infinite := fun keys => Question.answers A
    ⟨fun _ => some typ,[typ],typ,typ⟩ (subject 2 (.bvar 0) (.fvar "parameter"))
    (.bvar 0) keys 2 0
  let answered := infinite ["parameter"]
  report "generation of typed proof families" [
    ("unbounded free context",answered.length == 2),
    ("ambient context restored",answered.all fun p =>
      p.question.free "unseen" == some typ && p.verify 0),
    ("unread free parameter",(infinite []).isEmpty),
    ("merge of equally weighted proofs",keeps [some 3,some 3] [some 3]),
    ("changing a used value",!keeps [some 3,some 4] [some 3]),
    ("missing and zero differ",!keeps [some 0,none] [some 0]),
    ("matching absent values",keeps [] []),
    ("changing an unused value",Roots.Weights.test (prices [some 1,some 2])
      (prices [some 1,some 3]) (𝟙 last)),
    ("the first round has no answer",(Question.proofs A closed 0 0).isEmpty),
    ("both ground proofs",read closed == [[0],[1]]),
    ("both open proofs",read underBinder == [[0],[1]]),
    ("same typed target",ends 0 1),
    ("different declarations",!same 0 1),
    ("two occurrences of the same proof",ends 0 2 && !same 0 2),
    ("wrong result",(read (inquiry [] [] a b b)).isEmpty),
    ("missing local binder",(read (ask standard [])).isEmpty),
    ("missing free variable",(read (ask [] [typ])).isEmpty),
    ("shadowed free type",(read (ask shadow [typ])).isEmpty),
    ("innermost free type",read (ask (standard ++ shadow) [typ]) == [[0],[1]])]

end Mettapedia.Validation.GSLT.TypedProofSupply
