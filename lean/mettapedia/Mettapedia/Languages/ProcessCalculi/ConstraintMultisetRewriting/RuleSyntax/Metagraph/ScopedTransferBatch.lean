module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOccurrenceEdits
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ContextualTransferFamily
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits

/-!
# A finite family of scoped edits at the same firing cut

An occurrence is a key of the existing typed root view, not a term value.
A root can be taken or made, or a family of selected paths can be replaced
below it without changing its occurrence identity. All captures come from
the entry view, even when another edit takes that source. Projection onto
root presence is the calculus's existing occurrence commit.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Batch

open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
open ScopedMultiPosition (Cut Site)
open ScopedMultiPosition.Cut (ScopedValue)
open ScopedAddress (At)
open Interface.ContextualTransferFamily (Move moves? moves_exact)
open MeTTaCalculus.OccurrenceCommits (Commit Enabled fire mem_fire)

variable {S : Signature} {O : Type} {outer : O → Scope S}

def entryView (entry : ScopedOccurrences.Roots outer) (o : O) : Option (ScopedValue S) :=
  (entry o).map (fun atom => ⟨outer o, atom⟩)

inductive Edit (outer : O → Scope S) (entry : ScopedOccurrences.Roots outer) (o : O) where
  | take (old : At (outer o)) (found : entry o = some old)
  | make (value : At (outer o)) (fresh : entry o = none)
  | replace (old : At (outer o)) (found : entry o = some old)
      (cut : Cut S old) (requests : (p : Site S cut) → Move S O (p.contextAt (outer o).1))

structure Plan (outer : O → Scope S) (entry : ScopedOccurrences.Roots outer) where
  touched : Finset O
  edit : (o : {o // o ∈ touched}) → Edit outer entry o.val

namespace Edit
variable {entry : ScopedOccurrences.Roots (S := S) outer} {o : O}

def takes : Edit outer entry o → Bool
  | .take .. => true
  | _ => false

def makes : Edit outer entry o → Bool
  | .make .. => true
  | _ => false

theorem taken_present (edit : Edit outer entry o) (taking : edit.takes = true) :
    (entry o).isSome := by
  cases edit <;> simp_all [takes]

theorem made_absent (edit : Edit outer entry o) (making : edit.makes = true) :
    entry o = none := by
  cases edit <;> simp_all [makes]

/-- Option twice: an absent root after a take is an output, not failure. -/
def evaluate [DecidableEq S.Srt] : Edit outer entry o → Option (Option (At (outer o)))
  | .take .. => some none
  | .make atom _ => some (some atom)
  | .replace _ _ cut requests => (moves? (entryView (outer := outer) entry) cut requests).map some

def Valid [DecidableEq S.Srt] (edit : Edit outer entry o) (replacement : Option (At (outer o))) :
    Prop :=
  match edit with
  | .take .. => replacement = none
  | .make atom _ => replacement = some atom
  | .replace _ _ cut requests =>
      ∃ replacements : cut.Values (outer o).1,
        (∀ p, (requests p).Valid (entryView (outer := outer) entry) (replacements p)) ∧
        replacement = some (cut.fill replacements)

theorem evaluation_exact [DecidableEq S.Srt] (edit : Edit outer entry o) (a : Option (At (outer o))) :
    edit.evaluate = some a ↔ edit.Valid a := by
  cases edit with
  | take _ _ => simp [evaluate, Valid, eq_comm]
  | make _ _ => simp [evaluate, Valid, eq_comm]
  | replace _ _ cut requests =>
    simp only [evaluate, Valid, Option.map_eq_some_iff, moves_exact]
    constructor
    · rintro ⟨_, ⟨replacements, found, rfl⟩, rfl⟩
      exact ⟨replacements, found, rfl⟩
    · rintro ⟨replacements, found, rfl⟩
      exact ⟨_, ⟨replacements, found, rfl⟩, rfl⟩

theorem presence [DecidableEq S.Srt] {edit : Edit outer entry o} {a : Option (At (outer o))}
    (valid : edit.Valid a) :
    a.isSome ↔ ((entry o).isSome ∧ !edit.takes = true) ∨ edit.makes = true := by
  cases edit with
  | take old found =>
    change a = none at valid
    simp [valid, takes, makes]
  | make atom fresh =>
    change a = some atom at valid
    simp [valid, makes]
  | replace old found cut requests =>
    obtain ⟨_, _, rfl⟩ := valid
    simp [found, takes, makes]

end Edit

namespace Plan
variable [DecidableEq O] [DecidableEq S.Srt] {entry : ScopedOccurrences.Roots (S := S) outer}

/-- The writer is asked about each actual product after it is computed.
It sees absence for a take, a value for a make or replacement.
Neither it nor a denied edit mutates the immutable entry view. -/
def propose (batch : Plan outer entry) (allow : (o : O) → Option (At (outer o)) → Bool)
    (o : {o // o ∈ batch.touched}) : Option (Option (At (outer o.val))) :=
  (batch.edit o).evaluate.filter (allow o.val)

def publish? (batch : Plan outer entry) (allow : (o : O) → Option (At (outer o)) → Bool) :
    Option (ScopedOccurrences.Roots outer) :=
  if all : ∀ o : {o // o ∈ batch.touched}, (batch.propose allow o).isSome then
    some (fun o => if picked : o ∈ batch.touched then
      (batch.propose allow ⟨o, picked⟩).get (all ⟨o, picked⟩) else entry o)
  else none

/-- This is both directions of the joint publication law. The destination
values are independently specified by abstraction and substitution at the
entry cut, and never by a read from an intermediate edited state. -/
theorem publish_exact (batch : Plan outer entry) (allow : (o : O) → Option (At (outer o)) → Bool)
    (out : ScopedOccurrences.Roots outer) :
    batch.publish? allow = some out ↔
      (∀ o : {o // o ∈ batch.touched}, (batch.edit o).Valid (out o.val) ∧ allow o.val (out o.val) = true) ∧
      (∀ o ∉ batch.touched, out o = entry o) := by
  have local_ (o : {o // o ∈ batch.touched}) (atom : Option (At (outer o.val))) :
      batch.propose allow o = some atom ↔
        (batch.edit o).Valid atom ∧ allow o.val atom = true := by
    simp [propose, Option.filter_eq_some_iff, Edit.evaluation_exact, and_comm]
  unfold publish?
  split <;> rename_i all
  · constructor
    · intro checked
      have eq := Option.some.inj checked
      constructor
      · intro o
        apply (local_ o _).mp
        rw [← eq]
        change batch.propose allow o = some (if picked : o.val ∈ batch.touched then
          (batch.propose allow ⟨o.val, picked⟩).get (all ⟨o.val, picked⟩) else entry o.val)
        rw [dite_eq_left o.2]
        exact (Option.some_get (all o)).symm
      · intro o away
        rw [← eq]
        change (if picked : o ∈ batch.touched then
          (batch.propose allow ⟨o, picked⟩).get (all ⟨o, picked⟩) else entry o) = entry o
        rw [dite_eq_right away]
    · rintro ⟨each, frame⟩
      apply congrArg some
      funext o
      by_cases picked : o ∈ batch.touched
      · rw [dite_eq_left picked]
        exact Option.some.inj ((Option.some_get (all ⟨o, picked⟩)).trans
          ((local_ ⟨o, picked⟩ _).mpr (each ⟨o, picked⟩)))
      · simpa only [dite_eq_right picked] using (frame o picked).symm
  · constructor
    · intro impossible
      cases impossible
    · rintro ⟨each, _⟩
      exact False.elim (all fun o => Option.isSome_iff_exists.mpr
        ⟨out o.val, (local_ o _).mpr (each o)⟩)

omit [DecidableEq S.Srt] in
def commit (batch : Plan outer entry) : Commit O Unit :=
  ⟨batch.touched.filter (fun o => if h : o ∈ batch.touched then (batch.edit ⟨o, h⟩).takes else false),
   ∅,
   batch.touched.filter (fun o => if h : o ∈ batch.touched then (batch.edit ⟨o, h⟩).makes else false),
   []⟩

omit [DecidableEq S.Srt] in
theorem enabled (batch : Plan outer entry) (present : Finset O)
    (view : ∀ o, o ∈ present ↔ (entry o).isSome) :
    Enabled (fun _ => ()) present batch.commit := by
  constructor
  · intro o mem
    obtain ⟨picked, takes⟩ := Finset.mem_filter.mp mem
    exact (view o).mpr ((batch.edit ⟨o, picked⟩).taken_present (by simpa [picked] using takes))
  · exact Finset.empty_subset _
  · exact Finset.disjoint_empty_right _
  · apply Finset.disjoint_left.mpr
    intro o mem live
    obtain ⟨picked, makes⟩ := Finset.mem_filter.mp mem
    have vacant := (batch.edit ⟨o, picked⟩).made_absent (by simpa [picked] using makes)
    simpa [vacant] using (view o).mp live
  · intro read h
    cases h

/-- Forgetting proper-part payloads leaves exactly the standard take/make
effect on occurrence identities. The premise and authority reads can be
observed separately; a replacement below a root does not kill that root. -/
theorem present_result {batch : Plan outer entry} {allow : (o : O) → Option (At (outer o)) → Bool}
    {out : ScopedOccurrences.Roots outer} (published : batch.publish? allow = some out)
    (present : Finset O) (view : ∀ o, o ∈ present ↔ (entry o).isSome) (o : O) :
    o ∈ fire present batch.commit ↔ (out o).isSome := by
  obtain ⟨each, untouched⟩ := (batch.publish_exact allow out).mp published
  by_cases hit : o ∈ batch.touched
  · have local_ := Edit.presence ((each ⟨o, hit⟩).1)
    simp only [mem_fire, commit, Finset.mem_filter, hit, true_and, view]
    simpa [Bool.not_eq_true'] using local_.symm
  · rw [untouched o hit]
    simp [mem_fire, commit, hit, view]

end Plan
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Batch
