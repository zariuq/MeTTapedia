module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptExpansion

/-!
# Exact domain of composition with converted commitments

Each intermediate event can have a different continuation. The
composite receipt test is equivalent to three remaining checks,
namely typing the exterior endpoints, transporting the finite joins,
and connecting the merged recursive commitments. The ordered final
path already follows from the joins, even when merging divergent
copies would fail at an internal child.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

open ContextualReduction (Judgment segment)
open EvaluationScopedValues (scope)
open Route (observation)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)

variable {L K M : LanguageDef.Source} {S : Sites L} {T : Sites K} {U : Sites M}
    {X Y Z : Setoid Pattern} {E F G : RelationEnv} {a : Request S.Site}
    {q : Judgment} {p : Path S.Site T.Site} {k : Continuation S.Site T.Site U.Site}

def Preserves (S : Sites L) (T : Sites K) (U : Sites M) (Z : Setoid Pattern)
    (a : Request S.Site) (p : Path S.Site T.Site) (k : Continuation S.Site T.Site U.Site) :=
  Satisfies Z ((changes (p.term a.start) (p.term a.finish) (p.erase.steps (a.call (index S)))).map
    (Prod.map k.term k.term))

def Endpoints (S : Sites L) (T : Sites K) (U : Sites M)
    (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site)
    (k : Continuation S.Site T.Site U.Site) :=
  HasType M k.free k.ambient (k.term (p.term a.start)) (k.types q.input) ∧
  HasType M k.free k.ambient (k.term (p.term a.finish)) (k.types q.output)

namespace Continues

theorem boundaries (next : Continues F S T G U Y Z a q p k)
    (left : Accepted E S F T X Y a q p) :
    Joins Z ((k.expand p).term a.start) ((k.expand p).term a.finish)
      ((k.expand p).erase.steps (a.call (index S))) ↔ Preserves S T U Z a p k := by
  have nonempty : p.entries ≠ [] := by
    intro no
    apply left.2.2.2.2.1.1
    rw [Interpretation.steps,Path.erase,no]
    rfl
  rw [Continuation.steps]
  have fit (d : Entry S.Site T.Site) (hd : d ∈ p.entries) :
      Joins Z (k.term (d.phase.send (a.call (index S))).start)
        (k.term (d.phase.send (a.call (index S))).finish)
        ((k.path d).erase.steps (d.phase.send (a.call (index S)))) := by
    have read := (next d hd).2.2.2.2.1
    rw [(left.2.2.2.2.2.2 d hd).1.projection] at read
    exact read
  rw [Preserves,Interpretation.steps,Path.erase,List.map_map]
  exact join_iff k.term (fun e => e.phase.send (a.call (index S))) _ p.entries nonempty fit

theorem wires (next : Continues F S T G U Y Z a q p k)
    (left : Accepted E S F T X Y a q p) :
    wired (k.question q).output (k.question q).input (k.expand p).entries :=
  k.wire_all _ _ _ left.2.1 (fun _ m => (next _ m).2.1)

theorem compose_iff (next : Continues F S T G U Y Z a q p k)
    (left : Accepted E S F T X Y a q p) :
    Accepted E S G U X Z a (k.question q) (k.expand p) ↔
      Endpoints S T U a q p k ∧ Preserves S T U Z a p k ∧
      Satisfies Z (inside (index S) (k.expand p).erase a.proof).equalities := by
  constructor
  · rintro ⟨_,_,input,output,join,localChecks,_⟩
    exact ⟨⟨input,output⟩,(next.boundaries left).mp join,localChecks.2⟩
  · rintro ⟨⟨input,output⟩,joins,localChecks⟩
    have fit := (next.boundaries left).mpr joins
    have positive : (k.expand p).erase.phases ≠ [] := by
      intro empty
      apply fit.1
      rw [Interpretation.steps,empty,List.map_nil]
    exact ⟨left.1,next.wires left,input,output,fit,
      ⟨coverage_back positive (next.coverage left),localChecks⟩,next.images left⟩

theorem run (next : Continues F S T G U Y (equivalentSetoid G M) a q p k)
    (left : Accepted E S F T X Y a q p)
    (direct : U.direct)
    (links : Preserves S T U (equivalentSetoid G M) a p k)
    (order : Nat → Bool) (frames : Control.FrameSet) :
    let cs := p.entries.flatMap fun e => (k.path e).erase.steps (e.phase.send (a.call (index S)))
    cs ≠ [] ∧ ContextualReduction.Trace
      (segment .equational order frames (ScopedContexts.compile G M))
      (cs.map observation) (scope (k.term (p.term a.start))) (scope (k.term (p.term a.finish))) := by
  have fit := (next.boundaries left).mpr links
  dsimp only
  rw [← Continuation.steps]
  refine ⟨fit.1,trace fit ?_ order frames⟩
  intro c mem
  obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp part
  obtain ⟨same,ready⟩ := next.images left e he
  let request := e.request (index S) a (k.question q)
  have receipt : Receipts.Run G M (equivalentSetoid G M) request.start
      (request.proof.witness (index U)) request.finish request.proof.ports :=
    TypedConversion.runStep direct _ ready
  rw [← same.projection]
  exact receipt.step

end Continues

#print axioms Continues.boundaries
#print axioms Continues.compose_iff
#print axioms Continues.run

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
