module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleOccurrenceBuckets

/-! # Reuse a prepared index for an entire ground-rule search
Input choices, predicate queries, counts and collected occurrence sets use
the same prepared buckets. The result equality is of bags of labelled
firings and concrete successor states. A different store or redex policy
needs its own evidence; no mandatory reader or index is prescribed. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePreparedSearch
open Publication RulePositions RuleDomains RuleData LiveRuleDispatch RuleSearch GroundLiveDispatcher RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
variable {C O : Type} [DecidableEq O] [DecidableEq C] {width : Nat}

structure Index (O : Type) {n : Nat} (key : Tree → Fin n) where
  table : RuleOccurrenceBuckets.Table O
  unique : ∀ p, (RuleOccurrenceBuckets.answer key table p).Nodup

def Index.probe {key : Tree → Fin width} (idx : Index O key) (p : Tree) : Finset (Slot O) :=
  ⟨Multiset.ofList (RuleOccurrenceBuckets.answer key idx.table p),Multiset.coe_nodup.mpr (idx.unique p)⟩

def prepare (key : Tree → Fin width) (m : Policy) (s : State T O) (ids : List (Slot O))
    (valid : Multiset.ofList ids = (expose m s).present.val) : Index O key where
  table := RuleOccurrenceBuckets.prepare key (expose m s).label ids
  unique p := Multiset.coe_nodup.mp (by
    rw [RuleOccurrenceBuckets.prepared_exact key m s ids valid p]
    exact Finset.nodup _)

theorem index_exact (key : Tree → Fin width) (m : Policy) (s : State T O) (ids : List (Slot O))
    (valid : Multiset.ofList ids = (expose m s).present.val) :
    (prepare key m s ids valid).probe = GroundRuleAdmission.hits (expose m s).present (expose m s).label := by
  funext p; apply Finset.val_inj.mp; exact RuleOccurrenceBuckets.prepared_exact key m s ids valid p

def contracted (probe : Tree → Finset (Slot O)) (m : Policy) (sy : Option SymbolCodec) (can : Write O → Bool)
    (s : State T O) (c : Clause Unit) (r : Request O) :=
  let f := RuleDispatch.detached c (proposal s c r)
  if RuleRouteAdmission.checked m sy s r.selection c r.captures &&
     GroundRuleAdmission.acceptsWith probe (expose m s) f then
    RuleDispatch.issue? ground m can s c (proposal s c r)
  else none

def search (probe : Tree → Finset (Slot O)) (fresh : Finset O) (bank : Store C) (access : Address C → Bool)
    (sites : List (Address C)) (m : Policy) (sym : Option SymbolCodec) (can : Write O → Bool) (s : State T O) :=
  (Multiset.ofList (entries unit bank access sites)).bind fun (a,c) =>
    ((plansWith probe fresh m sym s c).filterMap fun r => (contracted probe m sym can s c r).map (fun t => (r,t))).map
      (fun result => (a,result))

/-- The bucket key doesn't need to be injective: the prepared table's
value comparison discharges that obligation, including on an empty hit. -/
theorem search_exact (key : Tree → Fin width) (ids : List (Slot O)) (fresh : Finset O) (bank : Store C)
    (access : Address C → Bool) (sites : List (Address C)) (m : Policy) (sym : Option SymbolCodec)
    (can : Write O → Bool) (s : State T O) (valid : Multiset.ofList ids = (expose m s).present.val) :
    search (prepare key m s ids valid).probe fresh bank access sites m sym can s =
      enumerate fresh bank access sites m sym can s := by
  rw [index_exact]; rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePreparedSearch
