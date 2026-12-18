module

public import Mettapedia.Machines.VersionedValidation.DeferredStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedTransferControls

/-!
# MeTTa Relay: a delegated higher-order publication

The writer of a scoped transfer must obtain both its original permission
and an approval route for its actual assignment. A delegated operation
additionally requires a current, independently revocable authority. The
executor may separate selection from the write using whole-store versions.

This comparison concerns the scoped transfer relation. In particular it
does not identify the C parser or the Space implementation with that relation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Publication

open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open Mettapedia.GSLT.Dynamics.LiveRoutes
open Mettapedia.Machines.VersionedValidation.DeferredStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open ScopedTransfers Reviewed

variable {S : Signature} {V O P : Type} {d : V → MetaArity S}
  {outer : O → Scope (ScopedRuleUse.Ext S d)}
  {I : Type} {View : I → Type} {N : Network View P}
  {a b : Sigma View} [LinearOrder P] [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]
  (policy : Review d O N a b) (rule : Live.Rule S d O)

local notation "R" => ScopedOccurrences.Roots (S := ScopedRuleUse.Ext S d) outer

/-- The selected entry includes the actual observed paths. No second
search and no reconstruction of proofs from conclusions. -/
def select (r : R) := Live.attempt r (compile policy rule)

/-- Immediate handoff is possible precisely for an independently admissible
scoped edit, an approved route, and available authority. In particular,
neither route choice nor a successful grant check can invent a substitution. -/
theorem realizes (s : State R) (g k : ℕ) (x : Assignment d d) (next : R) :
    (∃ e p t, prepare (select policy rule) s g k = some p ∧
      publish s g p = some (e,t) ∧ t.data = next ∧ e.answer = x) ↔
      g ∉ s.revoked ∧ k ∉ s.spent ∧ Approved policy rule s.data next x := by
  rw [← attempt_iff]
  constructor
  · rintro ⟨e, p, t, issued, ok, rfl, rfl⟩
    obtain ⟨auth, fresh, step⟩ := (at_cut (select policy rule) s g k e t.data).mp
      ⟨p,t,issued,ok,rfl⟩
    exact ⟨auth,fresh,e,step,rfl⟩
  · rintro ⟨auth, fresh, e, step, rfl⟩
    obtain ⟨p, t, issued, ok, out⟩ := (at_cut (select policy rule) s g k e next).mpr
      ⟨auth, fresh, step⟩
    exact ⟨e,p,t,issued,ok,out,rfl⟩

theorem delayed {s t u : State R} {g k supplied : ℕ} {p : Offer R (Live.Entry S d O)}
    {e : Live.Entry S d O} (h : prepare (select policy rule) s g k = some p)
    (trace : Later s t) (ok : publish t supplied p = some (e,u)) :
    supplied = g ∧ g ∉ t.revoked ∧ Approved policy rule t.data u.data e.answer ∧
    ∀ v, Later u v → publish v supplied p = none := by
  obtain ⟨same, auth, _, step, _⟩ := Mettapedia.Machines.VersionedValidation.DeferredStep.current h trace ok
  exact ⟨same, auth, (attempt_iff ..).mp ⟨e,step,rfl⟩, fun _ later =>
    cannot_replay ok later supplied⟩

namespace Controls

open ScopedOpening.Controls
open ReviewCases
open Mettapedia.Machines.VersionedValidation

local instance : DecidableEq ScopedOpening.Controls.S.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)

def start : State (ScopedOccurrences.Roots (S := E) ScopedOpening.Controls.outer) :=
  ⟨atVersion 1, 0, ∅, ∅⟩

/-- Changing only the authority leaves the binder-opening result intact
yet prevents the old offer from being used by either grant. -/
theorem separation :
    ∃ p out, prepare (select (reviews 1) sourceRule) start 1 4 = some p ∧
      publish start 1 p = some (p.observed,out) ∧
      out.data 0 = some (pack input input blank) ∧
      publish {start with revoked := {1}} 1 p = none ∧
      publish {start with revoked := {1}} 2 p = none := by
  obtain ⟨⟨e,r⟩,chosen⟩ := Option.isSome_iff_exists.mp new_review_only.1
  have result := scoped_answer.1
  unfold emitted at result
  rw [chosen] at result
  obtain ⟨p,t,h,ok,eq⟩ := (at_cut (select (reviews 1) sourceRule) start 1 4 e r).mpr
    ⟨by decide, by decide, chosen⟩
  have hg := (prepared h).1
  have obs := ((publish_iff ..).mp ok).2.2.2.2.1
  have blocked (j : ℕ) :
      publish {start with revoked := {1}} j p = none := by
    cases z : publish {start with revoked := {1}} j p with
    | none => rfl
    | some pair =>
      obtain ⟨x,u⟩ := pair
      obtain ⟨_,id,allowed,_⟩ := (publish_iff ..).mp z
      exact False.elim (allowed (by rw [← id,hg]; exact Finset.mem_singleton_self _))
  exact ⟨p,t,h,by rw [obs,ok],by rw [eq]; exact result,blocked 1,blocked 2⟩

end Controls
end Mettapedia.Languages.MeTTa.Relay.Publication
