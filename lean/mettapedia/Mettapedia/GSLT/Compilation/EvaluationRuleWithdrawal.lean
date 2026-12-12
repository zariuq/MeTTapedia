module

public import Mettapedia.GSLT.Compilation.EvaluationWireCommit

/-! # Withdrawing live declarations from an encoded rule store

Removing some occurrences leaves shared heap nodes available to the roots
that still point to them. For a surviving data occurrence the complete
ordered receipt word loses precisely the entries citing a withdrawn rule.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open EvaluationStoredEquation (Snapshot Receipt issue issueOne designated record)
variable {O : Type} [DecidableEq O] {m : Machine}

def withdraw (w : World O) (gone : Finset O) : World O where
  heap := w.heap
  values := w.values
  layout := w.layout
  roots := {w.roots with live := w.roots.live \ gone}
  valid := fun q h => w.valid q (Finset.mem_sdiff.mp h).1

@[simp] theorem withdraw_reads (w : World O) (gone : Finset O) (q : O) :
    (withdraw w gone).sees q = if q ∈ gone then none else w.sees q := by
  by_cases cut : q ∈ gone <;> simp [withdraw,World.sees,Roots.read,cut]

private theorem label_kept (snap : Snapshot O m.language) (w : World O) (gone : Finset O) {q : O}
    (keep : q ∉ gone) : (sourceStore snap (withdraw w gone)).label q = (sourceStore snap w).label q := by
  simp [sourceStore,keep]

private theorem read_rule (snap : Snapshot O m.language) (w : World O) (gone : Finset O)
    (i : Fin m.language.rewrites.length) :
    designated snap (sourceStore snap (withdraw w gone)) i =
      if snap.occurrence i ∈ gone then none else designated snap (sourceStore snap w) i := by
  by_cases cut : snap.occurrence i ∈ gone
  · have off : snap.occurrence i ∉ (sourceStore snap (withdraw w gone)).live := by simp [sourceStore,withdraw,cut]
    simp [cut,designated,off]
  · have live : snap.occurrence i ∈ (sourceStore snap (withdraw w gone)).live ↔
        snap.occurrence i ∈ (sourceStore snap w).live := by simp [sourceStore,withdraw,cut]
    rw [ite_eq_right cut]
    apply Option.ext
    rintro ⟨a,b⟩
    rw [EvaluationStoredEquation.designated_iff,EvaluationStoredEquation.designated_iff,live,label_kept snap w gone cut]

private theorem receipt_id (snap : Snapshot O m.language) (w : World O) (o : O) (s : Pattern)
    (i : Fin m.language.rewrites.length) (r : Receipt O) (h : r ∈ issueOne m snap (sourceStore snap w) o s i) :
    r.declaration = snap.occurrence i := by
  unfold issueOne at h
  split at h
  · split at h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    · contradiction
  · contradiction

private theorem local_word (snap : Snapshot O m.language) (w : World O) (gone : Finset O) {o : O}
    (keep : o ∉ gone) (s : Pattern) (i : Fin m.language.rewrites.length) :
    issueOne m snap (sourceStore snap (withdraw w gone)) o s i =
      (issueOne m snap (sourceStore snap w) o s i).filter (fun r => decide (r.declaration ∉ gone)) := by
  have data : o ∈ (sourceStore snap (withdraw w gone)).live ↔ o ∈ (sourceStore snap w).live := by
    simp [sourceStore,withdraw,keep]
  by_cases cut : snap.occurrence i ∈ gone
  · have apart := List.filter_eq_nil_iff.mpr (fun r h => by simp [receipt_id snap w o s i r h,cut] :
        ∀ r ∈ issueOne m snap (sourceStore snap w) o s i, ¬decide (r.declaration ∉ gone) = true)
    rw [apart]
    unfold issueOne
    rw [read_rule,ite_eq_left cut]
    split <;> try rfl
    cases m.spec.declaration.decompose () s <;> rfl
  · have retain := List.filter_eq_self.mpr (fun r h => by simp [receipt_id snap w o s i r h,cut] :
        ∀ r ∈ issueOne m snap (sourceStore snap w) o s i, decide (r.declaration ∉ gone) = true)
    rw [retain]
    simp only [issueOne,data,label_kept snap w gone keep,read_rule,cut,ite_false]

/-- Every surviving proof keeps its ordinal, its bindings, its selected
occurrence and its place in the output order, even with duplicate rules. -/
theorem withdrawal_word (snap : Snapshot O m.language) (w : World O) (gone : Finset O) (o : O) (keep : o ∉ gone) :
    issueAt m snap (withdraw w gone) o = (issueAt m snap w o).filter (fun r => decide (r.declaration ∉ gone)) := by
  simp only [issueAt,withdraw_reads,keep,ite_false]
  cases found : (w.sees o).bind readWire with
  | none => rfl
  | some s =>
    simp only [issue,List.filter_flatMap]
    apply List.flatMap_congr
    intro i _
    exact local_word snap w gone keep s i

/-- A surviving receipt still produces its original result. A withdrawn
read disables that very receipt even when a remaining declaration has
identical content and the same output. -/
theorem withdrawal_commit (snap : Snapshot O m.language) (w : World O) (gone : Finset O) (o : O)
    (keep : o ∉ gone) (r : Receipt O) (can : Publication.Write O → Bool) :
    publishAt? m snap (withdraw w gone) o r can =
      if r.declaration ∈ gone then none else publishAt? m snap w o r can := by
  by_cases cut : r.declaration ∈ gone <;>
    simp [publishAt?,withdrawal_word snap w gone o keep,keep,cut,guard]

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
