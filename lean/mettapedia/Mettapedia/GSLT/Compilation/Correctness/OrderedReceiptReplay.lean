module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionGeometry

/-!
# Typed replay of a path with selected conversion receipts

A receiving phase names its formation choices and endpoint sorts.
The ordinal check is local to the selected proof. The actual replay
then checks all query columns, local binders, assigned terms, child
proofs and conversions at those sites. Adjacent commitments can have
different sorts, provided the shared boundary agrees.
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

open ContextualReduction (Judgment)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open TypedConversion (Step)
local instance : DecidableEq Witness := witnessEq

structure Request (I : Type) where
  question : Judgment
  start : Pattern
  proof : Receipt I
  finish : Pattern

structure Entry (I J : Type) where
  phase : Phase
  site : I → J
  input : TypeExpr
  output : TypeExpr

structure Path (I J : Type) where
  term : Pattern → Pattern
  natural : Control.SyntaxAction term
  entries : List (Entry I J)

variable {I J R : Type} {L K : LanguageDef.Source} {S : Sites L} {T : Sites K}
    {X Y : Setoid Pattern} {E F : RelationEnv}

def Request.call (before : I → Nat) (a : Request I) : Call :=
  ⟨0,a.start,a.proof.witness before,a.finish⟩

def Entry.request (before : I → Nat) (a : Request I) (q : Judgment) (e : Entry I J) : Request J :=
  ⟨⟨q.free,q.ambient,e.input,e.output⟩,e.phase.image.plan.term a.start,
    e.phase.receipt before e.site a.proof,e.phase.image.plan.term a.finish⟩

def Path.erase (p : Path I J) : Interpretation :=
  ⟨p.term,p.natural,p.entries.map Entry.phase⟩

def wired (final : TypeExpr) : TypeExpr → List (Entry I J) → Bool
  | start,[] => decide (start = final)
  | start,e :: es => decide (e.input = start) && wired final e.output es

def Ready (E : RelationEnv) (S : Sites L) (X : Setoid Pattern) (a : Request S.Site) :=
  TypedConversion.Step (TypedConversion.source E S) .all (HasType L a.question.free) X
    a.question.ambient a.question.input a.question.output a.start a.finish a.proof

def ready (E : RelationEnv) (S : Sites L) (conv : Conversion X) (a : Request S.Site) :
    Test (Ready E S X a) :=
  Receipts.branch E S .all a.question.free conv a.question.ambient a.question.input a.question.output
    a.start a.finish a.proof

def Consistent (S : Sites L) (T : Sites K) (a : Request S.Site) (q : Judgment)
    (e : Entry S.Site T.Site) :=
  (e.request (index S) a q).proof.witness (index T) = e.phase.tree (a.proof.witness (index S))

instance (S : Sites L) (T : Sites K) (a : Request S.Site) (q : Judgment)
    (e : Entry S.Site T.Site) : Decidable (Consistent S T a q e) := by
  unfold Consistent
  infer_instance

theorem Consistent.aligned (a : Request S.Site) (q : Judgment)
    (e : Entry S.Site T.Site) (same : ∀ i, index T (e.site i) = e.phase.image.plan.site (index S i)) :
    Consistent S T a q e := e.phase.witness _ _ _ same _

theorem Consistent.projection {a : Request S.Site} {q : Judgment} {e : Entry S.Site T.Site}
    (ok : Consistent S T a q e) :
    (e.request (index S) a q).call (index T) = e.phase.send (a.call (index S)) := by
  rw [Request.call,ok]
  rfl

def checkAll {α : Type} {P : α → Prop} (test : ∀ x, Test (P x)) :
    ∀ xs : List α, Test (∀ x ∈ xs, P x)
  | [] => known (fun _ m => nomatch m)
  | x :: xs => ((test x).both (checkAll test xs)).via List.forall_mem_cons.symm

def Accepted (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (X Y : Setoid Pattern) (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site) :=
  Ready E S X a ∧
  wired q.output q.input p.entries ∧
  HasType K q.free q.ambient (p.term a.start) q.input ∧
  HasType K q.free q.ambient (p.term a.finish) q.output ∧
  Joins Y (p.term a.start) (p.term a.finish) (p.erase.steps (a.call (index S))) ∧
  (inside (index S) p.erase a.proof).valid Y ∧
  ∀ e ∈ p.entries, Consistent S T a q e ∧ Ready F T Y (e.request (index S) a q)

def replay (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (left : Conversion X) (right : Conversion Y)
    (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site) :
    Test (Accepted E S F T X Y a q p) :=
  (ready E S left a).both ((exactTest _).both
    ((OpenTypingSearch.typed K q.free q.ambient _ q.input).both
    ((OpenTypingSearch.typed K q.free q.ambient _ q.output).both
    ((joins right _ _ _).both (((inside (index S) p.erase a.proof).check right).both
      (checkAll (P := fun e => Consistent S T a q e ∧ Ready F T Y (e.request (index S) a q))
        (fun _ => (exactTest _).both (ready F T right _)) p.entries))))))

theorem accepted_iff (left : Conversion X) (right : Conversion Y)
    (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site) :
    (∃ n, (replay E S F T left right a q p).run n) ↔ Accepted E S F T X Y a q p := by
  let test := replay E S F T left right a q p
  constructor
  · rintro ⟨n,h⟩
    exact test.sound n h
  · intro yes
    obtain ⟨n,ready⟩ := test.complete yes
    exact ⟨n,ready n le_rfl⟩

#print axioms Consistent.projection
#print axioms accepted_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
