module

public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationHistory

/-!
# Relocating the addressed use of a stored equation

A relocation changes storage coordinates, not source ordinals.
The installed table and its receipts use the same explicit map.
The reached writer still checks the exact new destination.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Store Write Batch)
open AddressRelabeling

variable {O P : Type}

def Snapshot.relabel {l : LanguageDef.Source} (snap : Snapshot O l) (e : O ≃ P) : Snapshot P l :=
  ⟨e ∘ snap.occurrence,e.injective.comp snap.unique⟩

def Receipt.relabel (r : Receipt O) (e : O ≃ P) : Receipt P :=
  ⟨r.ordinal,e r.declaration,e r.subject,r.path,r.lhs,r.rhs,r.redex,r.bindings,r.answer,r.result⟩

theorem Snapshot.relabel_trans {l : LanguageDef.Source} {Q : Type} (snap : Snapshot O l)
    (e : O ≃ P) (f : P ≃ Q) :
    (snap.relabel e).relabel f = snap.relabel (e.trans f) := rfl

theorem Receipt.relabel_trans {Q : Type} (r : Receipt O) (e : O ≃ P) (f : P ≃ Q) :
    (r.relabel e).relabel f = r.relabel (e.trans f) := rfl

@[simp] theorem Receipt.relabel_inverse (r : Receipt O) (e : O ≃ P) :
    (r.relabel e).relabel e.symm = r := by
  cases r
  simp [Receipt.relabel]

theorem Receipt.relabel_injective (e : O ≃ P) :
    Function.Injective (fun r : Receipt O => r.relabel e) := by
  intro r s same
  simpa using congrArg (·.relabel e.symm) same

theorem Receipt.relabel_addresses (r : Receipt O) (e : O ≃ P) :
    (r.relabel e).source = address e r.source ∧
      (r.relabel e).destination = address e r.destination := ⟨rfl,rfl⟩

@[simp] theorem Receipt.relabel_write (r : Receipt O) (e : O ≃ P) :
    (r.relabel e).write = AddressRelabeling.write e r.write := rfl

variable [DecidableEq O] [DecidableEq P]

@[simp] theorem Snapshot.held_relabel {l : LanguageDef.Source} (snap : Snapshot O l)
    (e : O ≃ P) (s : Store O) : (snap.relabel e).Held (store e s) ↔ snap.Held s := by
  simp [Snapshot.Held,Snapshot.relabel]

private theorem designated_relabel {l : LanguageDef.Source} (snap : Snapshot O l)
    (e : O ≃ P) (s : Store O) (i : Fin l.rewrites.length) :
    designated (snap.relabel e) (store e s) i = designated snap s i := by
  apply Option.ext
  rintro ⟨a,b⟩
  simp only [designated_iff,Snapshot.relabel,Function.comp_apply,at_live,at_label]

private theorem issue_one_relabel (e : O ≃ P) (m : Machine)
    (snap : Snapshot O m.language) (s : Store O) (subject : O)
    (whole : Pattern) (i : Fin m.language.rewrites.length) :
    issueOne m (snap.relabel e) (store e s) (e subject) whole i =
      (issueOne m snap s subject whole i).map (·.relabel e) := by
  have compare (j : Fin m.language.rewrites.length) :
      ((snap.relabel e).occurrence j != e subject) = (snap.occurrence j != subject) := by
    change (e (snap.occurrence j) != e subject) = (snap.occurrence j != subject)
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [issueOne,at_live,at_label,compare,designated_relabel]
  split
  · cases m.spec.declaration.decompose () whole with
    | value _ | blocked _ => rfl
    | redex ctx red =>
      cases v : designated snap s i with
      | none => rfl
      | some ab =>
        rcases ab with ⟨a,b⟩
        rw [List.map_map]
        rfl
  · rfl

/-- Every origin, branch and source ordinal is transported in order,
including multiple occurrences with equal bodies. -/
theorem issue_relabel (e : O ≃ P) (m : Machine) (snap : Snapshot O m.language)
    (s : Store O) (subject : O) (whole : Pattern) :
    issue m (snap.relabel e) (store e s) (e subject) whole =
      (issue m snap s subject whole).map (·.relabel e) := by
  simp only [issue,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact issue_one_relabel e m snap s subject whole i

theorem issued_relabel_iff (e : O ≃ P) (m : Machine) (snap : Snapshot O m.language)
    (s : Store O) (subject : O) (whole : Pattern) (r : Receipt O) :
    r.relabel e ∈ issue m (snap.relabel e) (store e s) (e subject) whole ↔
      r ∈ issue m snap s subject whole := by
  rw [issue_relabel,List.mem_map]
  constructor
  · rintro ⟨earlier,seen,eq⟩
    exact (Receipt.relabel_injective e eq) ▸ seen
  · intro seen
    exact ⟨r,seen,rfl⟩

/-- Compare with a fresh check of the reached writer, not a saved grant
from before the move. Refusals and successful outputs both correspond. -/
theorem commit_relabel (e : O ≃ P) (m : Machine) (snap : Snapshot O m.language)
    (s : Store O) (subject : O) (whole : Pattern) (r : Receipt O) (writer : Write P → Bool) :
    commit? m (snap.relabel e) (store e s) (e subject) whole (r.relabel e) writer =
      (commit? m snap s subject whole r (writer ∘ write e)).map (store e) := by
  simp only [commit?,issued_relabel_iff,Receipt.relabel_write]
  split
  · exact stage_relabel e s [r.write] (writer ∘ write e) writer (fun _ _ => rfl)
  · rfl

/-- Relabeling the actual edit history preserves the provenance check.
Neither the map nor agreement of the final values supplies a batch or
authority to publish. -/
theorem commit_retained_relabel (e : O ≃ P) (m : Machine) (snap : Snapshot O m.language)
    {origin current : Store O} (subject : O) (whole : Pattern) (r : Receipt O)
    (issued : r ∈ issue m snap origin subject whole)
    {edits : List (Write O)} {earlier : Write O → Bool} {later : Write P → Bool}
    (history : Batch earlier origin edits current)
    (mapped : Batch later (store e origin) (edits.map (write e)) (store e current))
    (writer : Write P → Bool) :
    commitRetained? m (snap.relabel e) (e subject) whole (r.relabel e)
        ((issued_relabel_iff e m snap origin subject whole r).mpr issued) mapped writer =
      (commitRetained? m snap subject whole r issued history (writer ∘ write e)).map (store e) := by
  simp only [commitRetained?,(r.relabel_addresses e).1,OccurrenceRetention.retained_relabel]
  split
  · exact commit_relabel e m snap current subject whole r writer
  · rfl

end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
