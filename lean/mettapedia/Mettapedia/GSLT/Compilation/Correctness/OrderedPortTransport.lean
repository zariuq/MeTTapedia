module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortReceipts

/-!
# Typed admission and composition for relation templates

A successful transport supplies the concrete source and target
conversion derivations as well as an accepted typing of every column.
The receiving query record is computed from the source occurrence.
The comparison of two successive maps retains the complete final
query and its positions.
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
open Converting (Ledger check check_iff check_sound ready deferComparisons)
local instance : DecidableEq Witness := witnessEq

variable {I J R : Type} {L K M : LanguageDef.Source} {S : Sites L} {T : Sites K} {U : Sites M}
    {E F G : RelationEnv} {X Y : Setoid Pattern} {f g : Action}
    {site : S.Site → T.Site} {next : T.Site → U.Site}
    {a : Request S.Site} {q h : Judgment}

def Action.send (f : Action) (site : I → J) (a : Request I) (q : Judgment) : Request J :=
  ⟨q,f.syntaxMap.plan.term a.start,f.tree site a.proof,f.syntaxMap.plan.term a.finish⟩

theorem Action.send_comp (f g : Action) (s : I → J) (t : J → R)
    (a : Request I) (q h : Judgment) :
    (f.comp g).send (t ∘ s) a h = g.send t (f.send s a q) h := by
  simp only [send,tree_comp]
  rfl

def Linked (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (f : Action) (site : S.Site → T.Site) (a : Request S.Site) (q : Judgment) :=
  f.approved a.proof ∧
  (f.send site a q).call (index T) = f.syntaxMap.plan.send (a.call (index S)) ∧
  Ready E S (equivalentSetoid E L) a ∧
  Ready F T (equivalentSetoid F K) (f.send site a q)

def replay (E : RelationEnv) (S : Sites L) (a : Request S.Site) (log : Ledger) (n : Nat) :=
  (ready E S deferComparisons a).run n && check E L 0 a.proof.ports.equalities log

theorem replay_sound {log : Ledger} {n : Nat} (yes : replay E S a log n) :
    Ready E S (equivalentSetoid E L) a := by
  rw [replay,Bool.and_eq_true] at yes
  have pre := (ready E S deferComparisons a).sound _ yes.1
  exact pre.support.mpr ⟨(pre.support.mp pre).1,check_sound yes.2⟩

theorem eventually (ok : Ready E S (equivalentSetoid E L) a) :
    ∃ log k, ∀ n ≥ k, replay E S a log n := by
  obtain ⟨log,checked⟩ := (check_iff E L 0 _).mpr (ok.support.mp ok).2
  obtain ⟨k,go⟩ := (ready E S deferComparisons a).complete (ok.more (fun _ _ _ => trivial))
  exact ⟨log,k,fun n le => by rw [replay,go n le,checked];rfl⟩

def submit (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (f : Action) (site : S.Site → T.Site) (a : Request S.Site) (q : Judgment)
    (source target : Ledger) (n : Nat) :=
  f.approved a.proof &&
  decide ((f.send site a q).call (index T) = f.syntaxMap.plan.send (a.call (index S))) &&
  replay E S a source n && replay F T (f.send site a q) target n

theorem submit_sound {source target : Ledger} {n : Nat}
    (ok : submit E S F T f site a q source target n) : Linked E S F T f site a q := by
  simp only [submit,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,replay_sound ok.1.2,replay_sound ok.2⟩

theorem submit_iff :
    (∃ source target n, submit E S F T f site a q source target n) ↔
      Linked E S F T f site a q := by
  refine ⟨fun ⟨_,_,_,ok⟩ => submit_sound ok,?_⟩
  rintro ⟨approved,eq,old,new⟩
  obtain ⟨s,k,left⟩ := eventually old
  obtain ⟨t,m,right⟩ := eventually new
  exact ⟨s,t,max k m,by simp [submit,approved,eq,left _ (le_max_left k m),right _ (le_max_right k m)]⟩

namespace Linked

theorem compose (left : Linked E S F T f site a q)
    (right : Linked F T G U g next (f.send site a q) h) :
    Linked E S G U (f.comp g) (next ∘ site) a h := by
  refine ⟨(f.approved_comp g site a.proof).mpr ⟨left.1,right.1⟩,?_,left.2.2.1,?_⟩
  · rw [Action.send_comp _ _ _ _ _ q,right.2.1,left.2.1]
    exact (Plan.send_comp _ _ _).symm
  · rw [Action.send_comp _ _ _ _ _ q]
    exact right.2.2.2

theorem factor (left : Linked E S F T f site a q) :
    Linked F T G U g next (f.send site a q) h ↔
      Linked E S G U (f.comp g) (next ∘ site) a h := by
  refine ⟨left.compose,?_⟩
  rintro ⟨both,eq,_,ready⟩
  rw [Action.send_comp _ _ _ _ _ q] at eq ready
  refine ⟨((f.approved_comp g site a.proof).mp both).2,?_,left.2.2.2,ready⟩
  rw [eq,left.2.1]
  exact Plan.send_comp _ _ _

theorem runs (ok : Linked E S F T f site a q) (direct : S.direct) (target : T.direct) :
    let b := f.syntaxMap.plan.send (a.call (index S))
    Receipts.Run E L (equivalentSetoid E L) a.start (a.proof.witness (index S)) a.finish
      a.proof.ports ∧
    Receipts.Run F K (equivalentSetoid F K) b.start b.proof b.finish
      (f.tree site a.proof).ports := by
  refine ⟨TypedConversion.runStep direct _ ok.2.2.1,?_⟩
  rw [← ok.2.1]
  exact TypedConversion.runStep target _ ok.2.2.2

theorem emitted (ok : Linked E S F T f site a q)
    (direct : S.direct) (target : T.direct) (order : Nat → Bool) :
    let b := f.syntaxMap.plan.send (a.call (index S))
    ScopedContexts.fires .equational order (ScopedContexts.compile E L)
      a.start (a.proof.witness (index S)) a.finish ∧
    ScopedContexts.fires .equational order (ScopedContexts.compile F K)
      b.start b.proof b.finish ∧
    (f.send site a q).proof.ports.queries = a.proof.ports.queries.map f.use := by
  obtain ⟨src,dst⟩ := ok.runs direct target
  exact ⟨(ScopedContexts.fires_iff ..).mpr src.step,(ScopedContexts.fires_iff ..).mpr dst.step,
    f.calls _ _⟩

end Linked

#print axioms submit_iff
#print axioms Linked.factor
#print axioms Linked.emitted

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
