module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramReceipts
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSubmittedConversions

/-!
# Checked paths and the calls of a running program

The source command and all receiving commands run as one queue. Each
returns its exact witness, ordered tuple reads and comparison ports.
The remaining duties of an interpretation are checked independently.
They comprise the structural pass and the equalities connecting
successive commands at the root and inside copied children.

The proof compares existence of certificates. A particular choice of a
conversion derivation remains visible in the submitted ledger even
when the same comparisons can be justified by another proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open TypedOccurrences (Sites)
open Receipts (index)
open ContextualReduction (Judgment)
open Live (Requirement)

def pair (E : RelationEnv) (L : LanguageDef.Source) (F : RelationEnv) (K : LanguageDef.Source) :
    Bool → FilteredExecution.Stage
  | false => ⟨L,E,.equational⟩
  | true => ⟨K,F,.equational⟩

def command (i : Bool) (x : Call) (p : ConversionReads.Ports) : Requirement Bool :=
  ⟨i,x.start,x.proof,x.finish,p⟩

def jobs {I J : Type} (number : I → Nat) (a : Request I) (p : Path I J) : List (Requirement Bool) :=
  command false (a.call number) a.proof.ports ::
    p.entries.map fun e =>
      command true (e.phase.send (a.call number))
        (e.phase.image.ports (e.phase.selected number a.proof).ports)

variable {E F : RelationEnv} {L K : LanguageDef.Source} {S : Sites L} {T : Sites K}
    {a : Request S.Site} {q : Judgment} {p : Path S.Site T.Site}

theorem reads (h : Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p)
    (source : S.direct) (target : T.direct) :
    ∀ r ∈ jobs (index S) a p, Live.Ready (pair E L F K) r := by
  obtain ⟨first,rest⟩ := h.runs source target
  rw [jobs,List.forall_mem_cons,List.forall_mem_map]
  exact ⟨first,rest⟩

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (frame : Obj) (prior : G)

theorem one_run (h : Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p)
    (source : S.direct) (target : T.direct) :
    ∃ n, ∀ m ≥ n, Live.serves (pair E L F K) X frame prior (jobs (index S) a p) m :=
  (Live.eventual ..).mpr (reads h source target)

/-- The structural checker makes no decisions about the deferred
equalities. A log for the selected commands and two lists of joins
suffice to discharge all those decisions. -/
theorem recover (pre : Accepted E S F T ⊤ ⊤ a q p)
    (joined : Satisfies (equivalentSetoid F K) (cuts S T a p))
    (nested : Satisfies (equivalentSetoid F K) (inside (index S) p.erase a.proof).equalities)
    {m : ℕ} (served : Live.serves (pair E L F K) X frame prior (jobs (index S) a p) m) :
    Accepted E S F T (equivalentSetoid E L) (equivalentSetoid F K) a q p := by
  have all := (Live.serves_iff ..).mp served
  have records : ∀ r ∈ jobs (index S) a p, Live.Ready (pair E L F K) r :=
    fun r mem => Live.up _ r m (all _ mem)
  rw [jobs,List.forall_mem_cons,List.forall_mem_map] at records
  refine pre.support.mpr ⟨?_,joined,nested,?_⟩
  · exact (TypedConversion.Recorded.trace_iff.mp records.1).2
  · intro e he
    exact (TypedConversion.Recorded.trace_iff.mp (records.2 e he)).2

/-- The same criterion using submitted proof ledgers for the joins.
The run need not use the budget of the structural pass. -/
theorem live_iff (source : S.direct) (target : T.direct) :
    (∃ data n, submit E S F T a q p data n) ↔
      (∃ k, (replay E S F T deferComparisons deferComparisons a q p).run k) ∧
      (∃ outer, check F K 0 (cuts S T a p) outer) ∧
      (∃ inner, check F K 0 (inside (index S) p.erase a.proof).equalities inner) ∧
      ∃ m, Live.serves (pair E L F K) X frame prior (jobs (index S) a p) m := by
  constructor
  · rintro ⟨data,n,ok⟩
    obtain ⟨m,run⟩ := one_run X frame prior (submit_sound ok) source target
    simp only [submit,certify,Bool.and_eq_true] at ok
    exact ⟨⟨n,ok.1⟩,⟨_,ok.2.1.1.2⟩,⟨_,ok.2.1.2⟩,m,run m le_rfl⟩
  · rintro ⟨⟨k,ready⟩,⟨_,gaps⟩,⟨_,children⟩,m,done⟩
    have pre := (replay E S F T deferComparisons deferComparisons a q p).sound k ready
    exact submit_iff.mpr (recover X frame prior pre (check_sound gaps) (check_sound children) done)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
