module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptReplay
public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionSupport

/-!
# The emitted typed path and its exact dynamic obligations

After the first successful formation checks, changing a provider or
the available equations requires exactly the retained query tuples,
the conversion pairs, and the same ordered boundary connections.
The typed proof and its occurrences are unchanged. Each commitment
is realized in the compiled program, including its selected reply.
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


variable {E F G H : RelationEnv} {L K : LanguageDef.Source} {S : Sites L} {T : Sites K}
    {X Y U V : Setoid Pattern} {a : Request S.Site} {q : Judgment} {p : Path S.Site T.Site}

theorem Ready.support (h : Ready E S X a) :
    Ready G S U a ↔ a.proof.ports.available G L U :=
  ⟨fun ok => (TypedConversion.supportStep _ ok).1,
    (TypedConversion.supportStep a.proof h).2 G U⟩

theorem Ready.more (h : Ready E S X a) (larger : ∀ x y, X.r x y → U.r x y) :
    Ready E S U a := by
  obtain ⟨given,conv⟩ := (TypedConversion.supportStep a.proof h).1
  exact h.support.mpr ⟨given,fun xy mem => larger _ _ (conv xy mem)⟩

namespace Accepted

theorem support (ok : Accepted E S F T X Y a q p) :
    Accepted G S H T U V a q p ↔
      a.proof.ports.available G L U ∧
      Satisfies V (changes (p.term a.start) (p.term a.finish) (p.erase.steps (a.call (index S)))) ∧
      Satisfies V (inside (index S) p.erase a.proof).equalities ∧
      ∀ e ∈ p.entries,
        (e.phase.image.ports (e.phase.selected (index S) a.proof).ports).available H K V := by
  obtain ⟨original,sorts,start,finish,joints,conditions,each⟩ := ok
  constructor
  · rintro ⟨source,_,_,_,connected,tests,phases⟩
    refine ⟨original.support.mp source,connected.2,tests.2,?_⟩
    intro e mem
    rw [← Phase.ports (site := e.site)]
    exact (each e mem).2.support.mp (phases e mem).2
  · rintro ⟨source,connected,localTests,replies⟩
    refine ⟨original.support.mpr source,sorts,start,finish,⟨joints.1,connected⟩,
      ⟨conditions.1,localTests⟩,?_⟩
    intro e mem
    obtain ⟨eq,h⟩ := each e mem
    refine ⟨eq,h.support.mpr ?_⟩
    rw [Entry.request,Phase.ports]
    exact replies e mem

theorem more (ok : Accepted E S F T X Y a q p)
    (left : ∀ x y, X.r x y → U.r x y) (right : ∀ x y, Y.r x y → V.r x y) :
    Accepted E S F T U V a q p := by
  obtain ⟨original,sorts,start,finish,joints,conditions,each⟩ := ok
  exact ⟨original.more left,sorts,start,finish,joints.more right,Obligations.more conditions right,
    fun e mem => ⟨(each e mem).1,(each e mem).2.more right⟩⟩

theorem runs (ok : Accepted E S F T X Y a q p)
    (direct : S.direct) (target : T.direct) :
    Receipts.Run E L X a.start (a.proof.witness (index S)) a.finish a.proof.ports ∧
    ∀ e ∈ p.entries,
      let c := e.phase.send (a.call (index S))
      Receipts.Run F K Y c.start c.proof c.finish
        (e.phase.image.ports (e.phase.selected (index S) a.proof).ports) := by
  refine ⟨TypedConversion.runStep direct a.proof ok.1,?_⟩
  intro e mem
  obtain ⟨same,valid⟩ := ok.2.2.2.2.2.2 e mem
  let c := e.request (index S) a q
  have observed : Receipts.Run F K Y c.start (c.proof.witness (index T)) c.finish c.proof.ports :=
    TypedConversion.runStep target _ valid
  dsimp only [c] at observed
  rw [same,Entry.request,Phase.ports] at observed
  exact observed

theorem emitted (ok : Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p)
    (direct : S.direct) (target : T.direct) (order : Nat → Bool) (frames : Control.FrameSet) :
    ScopedContexts.fires .equational order (ScopedContexts.compile E L)
      a.start (a.proof.witness (index S)) a.finish ∧
    p.erase.steps (a.call (index S)) ≠ [] ∧
    ContextualReduction.Trace
      (segment .equational order frames (ScopedContexts.compile F K))
      ((p.erase.steps (a.call (index S))).map observation)
      (scope (p.term a.start)) (scope (p.term a.finish)) := by
  obtain ⟨left,right⟩ := ok.runs direct target
  have joined := ok.2.2.2.2.1
  refine ⟨(ScopedContexts.fires_iff ..).mpr left.step,joined.1,trace joined ?_ order frames⟩
  intro c mem
  obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp part
  exact (right e hit).step

end Accepted

theorem execute (hints next : List Pattern) (direct : S.direct) (target : T.direct)
    {n : Nat} (hit : (replay E S F T
      (TypedConversion.conditional E L hints) (TypedConversion.conditional F K next)
      a q p).run n) (order : Nat → Bool) (frames : Control.FrameSet) :
    Receipts.Run E L (equivalentSetoid E L) a.start (a.proof.witness (index S)) a.finish a.proof.ports ∧
    (∀ e ∈ p.entries,
      let c := e.phase.send (a.call (index S))
      Receipts.Run F K (equivalentSetoid F K) c.start c.proof c.finish
        (e.phase.image.ports (e.phase.selected (index S) a.proof).ports)) ∧
    p.erase.steps (a.call (index S)) ≠ [] ∧
    ContextualReduction.Trace
      (segment .equational order frames (ScopedContexts.compile F K))
      ((p.erase.steps (a.call (index S))).map observation)
      (scope (p.term a.start)) (scope (p.term a.finish)) := by
  have ok := (replay E S F T (TypedConversion.conditional E L hints)
    (TypedConversion.conditional F K next) a q p).sound n hit
  obtain ⟨input,images⟩ := ok.runs direct target
  exact ⟨input,images,(ok.emitted direct target order frames).2⟩

#print axioms Accepted.support
#print axioms Accepted.runs
#print axioms Accepted.emitted
#print axioms execute

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
