module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortReconstruction

/-!
# Generating a typed record in the receiving query interface

The machine computes the receiving extension from the installed
declaration. It verifies all source and target fields, including every
submitted equality. The next image uses the actual intermediate
record. Both direct and successive replay compute the same final
record, despite intermediate reconstruction of matcher extensions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

open ContextualReduction (Judgment)
open Converting (Ledger)

variable {I J R : Type} {L K M : LanguageDef.Source} {S : Sites L} {T : Sites K} {U : Sites M}
    {E F G : RelationEnv} {f g : Action}
    {site : S.Site → T.Site} {next : T.Site → U.Site}
    {a : Request S.Site} {b : Request T.Site} {c : Request U.Site} {q h : Judgment}

def rebuild (T : Sites K) (f : Action) (site : I → T.Site) (a : Request I)
    (q : Judgment) : Option (Request T.Site) := do
  let w ← rematch K (index T) (f.tree site a.proof)
  return ⟨q,f.syntaxMap.plan.term a.start,w,f.syntaxMap.plan.term a.finish⟩

theorem rematched (hit : rebuild T f site a q = some b) :
    rematch K (index T) (f.tree site a.proof) = some b.proof ∧
    b.question = q ∧ b.start = f.syntaxMap.plan.term a.start ∧
    b.finish = f.syntaxMap.plan.term a.finish := by
  simp only [rebuild,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨w,ok,rfl⟩ := hit
  exact ⟨ok,rfl,rfl,rfl⟩

theorem rebuilt (hit : rebuild T f site a q = some b) :
    b.call (index T) = (f.send site a q).call (index T) ∧
    b.proof.ports = (f.tree site a.proof).ports ∧
    ∀ g, Action.approved g b.proof = g.approved (f.tree site a.proof) := by
  obtain ⟨ok,_,left,right⟩ := rematched hit
  have observed := retains _ ok
  have same (g : Action) := (fixed (idx := index T) g b.proof)
  have again (g : Action) := (fixed (idx := index T) g (f.tree site a.proof))
  refine ⟨?_,?_,?_⟩
  · rw [Request.call,left,right,← (same f).1,observed,(again f).1]
    rfl
  · rw [← (same f).2.1,observed,(again f).2.1]
  · intro g
    rw [← (same g).2.2,observed,(again g).2.2]

theorem rebuild_comp (hit : rebuild T f site a q = some b) :
    rebuild U (f.comp g) (next ∘ site) a h = rebuild U g next b h := by
  obtain ⟨ok,_,left,right⟩ := rematched hit
  rw [rebuild,rebuild,Action.tree_comp,reuse g ok,left,right]
  rfl

def Carried (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (f : Action) (site : S.Site → T.Site) (a : Request S.Site) (q : Judgment) (b : Request T.Site) :=
  rebuild T f site a q = some b ∧ f.approved a.proof ∧
  b.call (index T) = f.syntaxMap.plan.send (a.call (index S)) ∧
  Ready E S (equivalentSetoid E L) a ∧ Ready F T (equivalentSetoid F K) b

def receive (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (f : Action) (site : S.Site → T.Site) (a : Request S.Site) (q : Judgment)
    (source target : Ledger) (n : Nat) : Option (Request T.Site) := do
  let b ← rebuild T f site a q
  guard (f.approved a.proof)
  guard (b.call (index T) = f.syntaxMap.plan.send (a.call (index S)))
  guard (replay E S a source n && replay F T b target n)
  return b

theorem sound {source target : Ledger} {n : Nat}
    (ok : receive E S F T f site a q source target n = some b) : Carried E S F T f site a q b := by
  simp only [receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,built,_,approved,_,equal,_,checked,rfl⟩ := ok
  have yes := passed checked
  rw [Bool.and_eq_true] at yes
  exact ⟨built,passed approved,passed equal,replay_sound yes.1,replay_sound yes.2⟩

theorem receive_iff :
    (∃ source target n, receive E S F T f site a q source target n = some b) ↔
      Carried E S F T f site a q b := by
  refine ⟨fun ⟨_,_,_,ok⟩ => sound ok,?_⟩
  rintro ⟨built,approved,eq,src,dst⟩
  obtain ⟨s,k,left⟩ := eventually src
  obtain ⟨t,m,right⟩ := eventually dst
  exact ⟨s,t,max k m,by
    simp [receive,built,approved,eq,left _ (le_max_left k m),right _ (le_max_right k m),guard]⟩

namespace Carried

theorem compose (left : Carried E S F T f site a q b)
    (right : Carried F T G U g next b h c) :
    Carried E S G U (f.comp g) (next ∘ site) a h c := by
  have eq := (rebuilt left.1).2.2 g
  refine ⟨(rebuild_comp left.1).trans right.1,
    (f.approved_comp g site a.proof).mpr ⟨left.2.1,eq ▸ right.2.1⟩,?_,left.2.2.2.1,right.2.2.2.2⟩
  rw [right.2.2.1,left.2.2.1]
  exact (Plan.send_comp _ _ _).symm

theorem factor (left : Carried E S F T f site a q b) :
    Carried F T G U g next b h c ↔ Carried E S G U (f.comp g) (next ∘ site) a h c := by
  refine ⟨left.compose,?_⟩
  rintro ⟨hit,both,eq,_,ready⟩
  rw [rebuild_comp left.1] at hit
  refine ⟨hit,?_,?_,left.2.2.2.2,ready⟩
  · rw [(rebuilt left.1).2.2]
    exact ((f.approved_comp g site a.proof).mp both).2
  · rw [eq,left.2.2.1]
    exact Plan.send_comp _ _ _

theorem rows (ok : Carried E S F T f site a q b) :
    b.proof.ports.queries = a.proof.ports.queries.map f.use := by
  rw [(rebuilt ok.1).2.1,Action.calls]

theorem emitted (ok : Carried E S F T f site a q b) (direct : S.direct) (target : T.direct)
    (order : Nat → Bool) :
    ScopedContexts.fires .equational order (ScopedContexts.compile E L)
      a.start (a.proof.witness (index S)) a.finish ∧
    ScopedContexts.fires .equational order (ScopedContexts.compile F K)
      b.start (b.proof.witness (index T)) b.finish ∧
    Receipts.Run F K (equivalentSetoid F K) b.start (b.proof.witness (index T)) b.finish
      (f.tree site a.proof).ports := by
  have input : Receipts.Run E L (equivalentSetoid E L) a.start
      (a.proof.witness (index S)) a.finish a.proof.ports :=
    TypedConversion.runStep direct _ ok.2.2.2.1
  have output : Receipts.Run F K (equivalentSetoid F K) b.start
      (b.proof.witness (index T)) b.finish b.proof.ports :=
    TypedConversion.runStep target _ ok.2.2.2.2
  rw [← (rebuilt ok.1).2.1]
  exact ⟨(ScopedContexts.fires_iff ..).mpr input.step,
    (ScopedContexts.fires_iff ..).mpr output.step,output⟩

end Carried

#print axioms rebuilt
#print axioms receive_iff
#print axioms Carried.factor
#print axioms Carried.emitted

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
