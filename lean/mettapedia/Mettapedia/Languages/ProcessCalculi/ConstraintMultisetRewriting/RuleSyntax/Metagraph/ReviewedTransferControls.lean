module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewedMenu
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewPrograms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeControls
import all Init.Data.List.Sort.Basic

/-!
# An approval is not a permanent property of a captured body

The captured body uses an outer variable twice below a further binder.
The approval lives at a different occurrence. A new review can be
required even when the complete source term stays unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewCases

open Mettapedia.OSLF.Binding
open ScopedOpening.Controls
open ScopedOpening.Activation (ticketRule)
open ScopedTransfers Reviewed
open Mettapedia.GSLT.Dynamics.LiveRoutes.Controls (net point receipt)

local instance : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)

def reviews (version : Nat) : Review D Nat net (point false) (point true) where
  route _ := receipt version
  test _ i := .read ((i,[]),([],())) fun answer => .pure answer.isSome

abbrev sourceRule := ticketRule program (0,99)
def checked (v : Nat) := compile (reviews v) sourceRule

def atVersion (v : Nat) : ScopedOccurrences.Roots (S := E) outer :=
  fun i => if i = v then some (marker .left) else roots i

def publishes (version observed : Nat) :=
  (Live.attempt (atVersion observed) (checked version)).isSome

theorem new_review_only :
    publishes 1 1 = true ∧ publishes 1 2 = false ∧ publishes 2 2 = true := by
  decide +kernel

theorem retained_match :
    capture (atVersion 1) sourceRule.request = capture (atVersion 2) sourceRule.request ∧
    (Live.attempt (atVersion 2) sourceRule).isSome = true := by
  exact ⟨rfl,by decide +kernel⟩

def emitted (version observed : Nat) : Option (Term E [] ()) := do
  let (_,out) ← Live.attempt (atVersion observed) (checked version)
  out 0

theorem scoped_answer :
    emitted 1 1 = some (pack input input blank) ∧ emitted 1 2 = none := by
  constructor
  · have yes : (Live.attempt (atVersion 1) (checked 1)).isSome = true := new_review_only.1
    obtain ⟨⟨e,updated⟩,ok⟩ := Option.isSome_iff_exists.mp yes
    have h := ((Live.attempt_exact ..).mp ok).original
    have eq : (fire (atVersion 1) sourceRule.request).bind (fun r => r.2 0) =
        some (pack input input blank) := by rfl
    change fire (atVersion 1) sourceRule.request = some (e.answer,updated) at h
    rw [h] at eq
    unfold emitted
    rw [ok]
    exact eq
  · have no : (Live.attempt (atVersion 2) (checked 1)).isSome = false := new_review_only.2.1
    unfold emitted
    cases h : Live.attempt (atVersion 2) (checked 1) with
    | none => rfl
    | some pair => rw [h] at no; contradiction

/-- Change a decision in place, keeping even the review slot present.
This policy reads a positive marker rather than mere presence. -/
def endorses (x : Live.Reply E) : Bool :=
  match x with
  | some ⟨_, .op (.inl .constant) .nil⟩ => true
  | _ => false

def marked : Review D Nat net (point false) (point true) :=
  { reviews 1 with
    test := fun _ i => .read ((i,[]),([],())) fun x => .pure (endorses x) }

def denied := Function.update (atVersion 1) 1 (some (marker .right (Γ := [])))

theorem review_replaced :
    Reuse.Edits (atVersion 1) [(1,[])] denied :=
  .cons (mid := denied) (hole := ([],())) (v := marker .right) rfl (.nil _)

theorem revision :
    (Live.attempt (atVersion 1) (compile marked sourceRule)).isSome = true ∧
    (Live.attempt denied (compile marked sourceRule)).isSome = false ∧
    (Live.attempt denied sourceRule).isSome = true := by
  decide +kernel

theorem reuse_not_permission :
    ∃ saved : Reuse.Saved (atVersion 1) sourceRule.request,
      (Reuse.validation sourceRule.request.source [(1,[])]).1 = true ∧
      (Reuse.use? denied (compile marked sourceRule) saved (.known _ review_replaced)).isSome =
        false := by
  obtain ⟨⟨e,updated⟩,ok⟩ := Option.isSome_iff_exists.mp revision.1
  obtain ⟨entry,p,_⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨Reuse.fromPermission (g := compile marked sourceRule) p,by decide +kernel,?_⟩
  rw [Reuse.exact_reuse]
  exact revision.2.1

open LiveKnowledge
open LiveKnowledge.Specimen (clauses Atom)

local instance baseHeadEq (s : S.Srt) : DecidableEq (S.Op s) :=
  inferInstanceAs (DecidableEq ContextualFrame.Controls.Operator)

def runGuard (mode : Mode) (q : Atom) (fuel : Nat) : Option LiveKnowledge.Publication.Stop :=
  let check : Cut.Request D :=
    ⟨clauses [] [], clauses [] [], .beforeTells, [(mode,q.query)]⟩
  match LiveKnowledge.Publication.attempt (atVersion 1) (.nil : History.Book D [])
      (compile marked sourceRule) (fun _ => .pure (some check)) ⟨12,12,fuel⟩ with
  | .error reason => some reason
  | .ok _ => none

/-- Two occurrences of one route survive together. Only the other
route survives the change of version. -/
def choices := [receipt 1, receipt 2, receipt 1]

def selected (v : Nat) :=
  once (reviews 1).test sourceRule (atVersion v) choices

theorem repeated_choice :
    selected 1 = [receipt 1,receipt 1] ∧ selected 2 = [receipt 2] := by
  have off : publishes 2 1 = false := by decide +kernel
  unfold selected
  rw [once_exact, once_exact]
  have first := new_review_only
  unfold publishes checked at first off
  have each (n : Nat) : policyFor (reviews 1).test (receipt n) = reviews n := rfl
  simp [proposals, choices, each, first.1, first.2.1, first.2.2, off]

namespace Adaptive

open Mettapedia.GSLT.Memo PositiveReads
open Mettapedia.Machines.ReadOnlyQuery

/-- Review 2 has priority over review 1. Does the receiver need to
know specifically that review 1 was used? -/
def policy (specific : Bool) : Calls Nat Bool Bool :=
  .call 2 fun preferred => if preferred then .pure (!specific) else .call 1 .pure

def combined := Function.update (atVersion 1) 2 (some (marker .left (Γ := [])))

def accepts (specific : Bool) (r : ScopedOccurrences.Roots (S := E) outer) :=
  let check := Programs.revised (reviews 1).route (reviews 1).test (fun _ _ => policy specific)
  (Live.attempt r (compile check sourceRule)).isSome

theorem compiler_choice :
    conflicts id (policy false) = [] ∧
    conflicts id (policy true) = [({1},∅)] := by decide

theorem checked_transfer :
    accepts false (atVersion 1) = true ∧ accepts false combined = true ∧
    accepts true (atVersion 1) = true ∧ accepts true combined = false := by
  decide +kernel

/-- Read counts of the additional policy only, not instruction counts. -/
def questions (v : Nat) :=
  let observe (i : Nat) : Live.Q E Nat Bool :=
    .read ((i,[]),([],())) fun answer => .pure answer.isSome
  let store := Live.observed (atVersion v)
  ((run store (Programs.direct observe (policy false))).reads.length,
   (run store (Programs.plan observe (policy false))).reads.length)

theorem order_matters : questions 1 = (2,1) ∧ questions 2 = (1,2) := by
  decide +kernel

end Adaptive

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReviewCases
