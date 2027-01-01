module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptEquality

/-!
# Comparing a proposed path with the selected transport

For a fixed source receipt and target context retain all target
sorts, endpoints, typed sites, query records, ordered source ordinals
and the actual equality derivations. Equality is checked separately
from admission. In particular a different valid proof of one join
does not certify the requested record.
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
open EvaluationScopedValues (scope)
open Route (observation)

variable {I J : Type} {L K : LanguageDef.Source} {S : Sites L} {T : Sites K}
    {E F : RelationEnv} {a : Request S.Site} {q : Judgment} {p : Path S.Site T.Site}

abbrev Ordinals := List (Nat × List Nat)

mutual
def origins (d : Phase) (before : I → Nat) : Receipt I → Ordinals
  | .rule i _ ws => (before i,d.positions (before i) ws.length) ::
      branches d before (d.copies (before i)) 0 ws
  | .call _ w .. => origins d before w
  | .each ws => branches d before Order.once 0 ws
  | _ => []

def branches (d : Phase) (before : I → Nat) (k : Order.Counts) :
    Nat → List (Receipt I) → Ordinals
  | _,[] => []
  | n,w :: ws => (List.replicate (k n) (origins d before w)).flatten ++
      branches d before k (n+1) ws
end

local instance [DecidableEq I] : DecidableEq (Receipt I) := receiptEq

structure Record (J : Type) where
  input : TypeExpr
  output : TypeExpr
  start : Pattern
  proof : Receipt J
  finish : Pattern
  origins : Ordinals
  deriving DecidableEq

structure Packet (J : Type) where
  records : List (Record J)
  conversions : Submission
  deriving DecidableEq

def record (before : I → Nat) (a : Request I) (e : Entry I J) : Record J :=
  ⟨e.input,e.output,e.phase.image.plan.term a.start,e.phase.receipt before e.site a.proof,
    e.phase.image.plan.term a.finish,origins e.phase before a.proof⟩

def issue (before : I → Nat) (a : Request I) (p : Path I J) (data : Submission) : Packet J :=
  ⟨p.entries.map (record before a),data⟩

def confirm (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    [DecidableEq T.Site] (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site)
    (data : Submission) (actual : Packet T.Site) (n : Nat) :=
  decide (actual = issue (index S) a p data) && submit E S F T a q p data n

def Record.call (idx : J → Nat) (r : Record J) : Call :=
  ⟨0,r.start,r.proof.witness idx,r.finish⟩

theorem issued_calls {data : Submission}
    (ok : Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p) :
    (issue (index S) a p data).records.map (Record.call (index T)) =
      p.erase.steps (a.call (index S)) := by
  rw [issue,List.map_map,Interpretation.steps,Path.erase,List.map_map]
  apply List.map_congr_left
  intro e mem
  exact (ok.2.2.2.2.2.2 _ mem).1.projection

theorem confirm_iff [DecidableEq T.Site] {actual : Packet T.Site} {data : Submission}
    {n : Nat} :
    confirm E S F T a q p data actual n ↔
      actual = issue (index S) a p data ∧ submit E S F T a q p data n := by
  simp [confirm]

theorem confirmed [DecidableEq T.Site] {actual : Packet T.Site} {data : Submission}
    {n : Nat} (ok : confirm E S F T a q p data actual n)
    (direct : S.direct) (target : T.direct) (order : Nat → Bool) (frames : Control.FrameSet) :
    actual.conversions = data ∧
    ContextualReduction.Trace
      (ContextualReduction.segment .equational order frames (ScopedContexts.compile F K))
      ((actual.records.map (Record.call (index T))).map observation)
      (scope (p.term a.start)) (scope (p.term a.finish)) := by
  obtain ⟨rfl,hit⟩ := confirm_iff.mp ok
  rw [issued_calls (submit_sound hit)]
  exact ⟨rfl,(submitted hit direct target order frames).2⟩

def atReader (E : RelationEnv) (S : Sites L) (F : RelationEnv)
    (R : TypedOccurrenceReader.Reading K)
    (a : Request S.Site) (q : Judgment) (p : Path S.Site R.sites.Site)
    (data : Submission) (actual : Packet R.sites.Site) (n : Nat) :=
  letI : DecidableEq R.sites.Site := selectionEq R
  confirm E S F R.sites a q p data actual n

#print axioms issued_calls
#print axioms confirm_iff
#print axioms confirmed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
