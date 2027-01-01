module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionCertificates

/-!
# A replay with explicit equality derivations

The structural pass defers the comparison pairs and checks everything
else, including the actual supplied provider tuples and all types.
The positional checker then verifies every deferred pair in the real
equational calculus. Soundness only follows from both passes together.
Completeness supplies one finite certificate for each necessary pair.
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

structure Submission where
  source : Ledger
  joins : Ledger
  nested : Ledger
  targets : Ledger

variable {E F : RelationEnv} {L K : LanguageDef.Source} {S : Sites L} {T : Sites K}
    {a : Request S.Site} {q : Judgment} {p : Path S.Site T.Site} {data : Submission}

/-- Deferred comparisons are discharged by the explicit certificates
in submit. This pass alone is not evidence of any equality. -/
def deferComparisons : Conversion ⊤ := fun _ _ => known trivial

def cuts (S : Sites L) (T : Sites K) (a : Request S.Site) (p : Path S.Site T.Site) :=
  changes (p.term a.start) (p.term a.finish) (p.erase.steps (a.call (index S)))

def targets (S : Sites L) (T : Sites K) (a : Request S.Site) (p : Path S.Site T.Site) :=
  p.entries.flatMap fun e =>
    (e.phase.image.ports (e.phase.selected (index S) a.proof).ports).equalities

def certify (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (a : Request S.Site) (p : Path S.Site T.Site) (data : Submission) :=
  check E L 0 a.proof.ports.equalities data.source &&
  check F K 0 (cuts S T a p) data.joins &&
  check F K 0 (inside (index S) p.erase a.proof).equalities data.nested &&
  check F K 0 (targets S T a p) data.targets

def submit (E : RelationEnv) (S : Sites L) (F : RelationEnv) (T : Sites K)
    (a : Request S.Site) (q : Judgment) (p : Path S.Site T.Site) (data : Submission) (n : Nat) :=
  (replay E S F T deferComparisons deferComparisons a q p).run n && certify E S F T a p data

theorem submit_sound {n : Nat} (ok : submit E S F T a q p data n) :
    Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p := by
  rw [submit,Bool.and_eq_true] at ok
  have pre := (replay E S F T deferComparisons deferComparisons a q p).sound n ok.1
  obtain ⟨_,proofs⟩ := ok
  simp only [certify,Bool.and_eq_true] at proofs
  obtain ⟨⟨⟨first,join⟩,nested⟩,last⟩ := proofs
  obtain ⟨source,_,_,queries⟩ := pre.support.mp pre
  refine pre.support.mpr ⟨⟨source.1,check_sound first⟩,check_sound join,check_sound nested,?_⟩
  intro e mem
  exact ⟨(queries e mem).1,fun xy h => check_sound last xy (List.mem_flatMap.mpr ⟨_,mem,h⟩)⟩

theorem certify_complete
    (valid : Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p) :
    ∃ data, certify E S F T a p data := by
  obtain ⟨source,boundaries,inner,phases⟩ := valid.support.mp valid
  have final : Satisfies (equivalentSetoid F K) (targets S T a p) := by
    intro xy mem
    obtain ⟨e,part,hit⟩ := List.mem_flatMap.mp mem
    exact (phases e part).2 _ hit
  obtain ⟨left,hleft⟩ := (check_iff E L 0 _).mpr source.2
  obtain ⟨middle,hmiddle⟩ := (check_iff F K 0 _).mpr boundaries
  obtain ⟨children,hchildren⟩ := (check_iff F K 0 _).mpr inner
  obtain ⟨right,hright⟩ := (check_iff F K 0 _).mpr final
  exact ⟨⟨left,middle,children,right⟩,by simp [certify,cuts,hleft,hmiddle,hchildren,hright]⟩

theorem submit_iff :
    (∃ data n, submit E S F T a q p data n) ↔
      Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p := by
  refine ⟨fun ⟨_,_,ok⟩ => submit_sound ok,?_⟩
  intro valid
  obtain ⟨data,checked⟩ := certify_complete valid
  have pre : Accepted E S F T ⊤ ⊤ a q p :=
    valid.more (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  obtain ⟨n,seen⟩ := (accepted_iff deferComparisons deferComparisons a q p).mpr pre
  exact ⟨data,n,by rw [submit,seen,checked];rfl⟩

theorem submitted {n : Nat} (ok : submit E S F T a q p data n)
    (direct : S.direct) (target : T.direct) (order : Nat → Bool) (frames : Control.FrameSet) :
    check F K 0 (cuts S T a p) data.joins ∧
    ContextualReduction.Trace
      (ContextualReduction.segment .equational order frames (ScopedContexts.compile F K))
      ((p.erase.steps (a.call (index S))).map observation)
      (scope (p.term a.start)) (scope (p.term a.finish)) := by
  refine ⟨?_,((submit_sound ok).emitted direct target order frames).2.2⟩
  simp only [submit,certify,Bool.and_eq_true] at ok
  exact ok.2.1.1.2

#print axioms submit_sound
#print axioms submit_iff
#print axioms submitted

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
