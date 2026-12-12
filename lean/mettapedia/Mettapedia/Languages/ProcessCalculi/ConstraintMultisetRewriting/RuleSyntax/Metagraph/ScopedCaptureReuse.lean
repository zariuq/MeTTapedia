module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferPermissions

/-! # Reuse a checked capture, not a zipper or an old permission
Only path replacements with known occurrence and scope provenance are
covered by the inexpensive separation test. Other updates fall back.
Changed demand, writer and destination are read at the new call, and a
hit never installs an output into an obsolete enclosing term. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reuse
open Mettapedia.OSLF.Binding
open ContextualFamily (Assignment)
open ScopedEncoding (Scope)
open Publication (Address separated)
variable {S : Signature} {O V : Type} {d : V → MetaArity S} {outer : O → Scope (ScopedRuleUse.Ext S d)}
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O]
local instance : DecidableEq (ScopedRuleUse.Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)
local notation "R" => ScopedOccurrences.Roots (S:=ScopedRuleUse.Ext S d) outer

/-- Only the positions need be retained in the certificate. The witnesses
that they were genuine typed updates are not data stored in the matcher. -/
inductive Edits : R → List (Address O) → R → Prop where
  | nil (r : R) : Edits r [] r
  | cons {r mid last : R} {loc : Address O} {rest : List (Address O)}
      {hole : Scope (ScopedRuleUse.Ext S d)} {v : ScopedAddress.At hole} :
      ScopedOccurrences.write r loc hole v = some mid → Edits mid rest last → Edits r (loc::rest) last

omit [DecidableEq V] in
theorem read_after_edits {r s : R} {xs : List (Address O)} {a : Address O} {h : Scope (ScopedRuleUse.Ext S d)}
    (moves : Edits r xs s) (away : xs.all (fun e => separated e a) = true) :
    ScopedOccurrences.read s a h = ScopedOccurrences.read r a h := by
  induction moves with
  | nil => rfl
  | cons one _ ih =>
    have both := Bool.and_eq_true_iff.mp away
    exact (ih both.2).trans (ScopedOccurrences.read_after both.1 one)

structure Saved (r : R) (q : Request S d O) where
  answer : Assignment d d
  original : capture r q = some answer

def fromPermission {r : R} {g : Live.Rule S d O} {e : Live.Entry S d O}
    (ok : Live.prepare r g = some e) : Saved r g.request :=
  ⟨e.answer,((Live.prepare_exact ..).mp ok).capture⟩

inductive Trail (r s : R) where
  | unavailable
  | known (addresses : List (Address O)) (actual : Edits r addresses s)

/-- A missing edit history never authorizes reuse; nor does an overlapping
edit by itself forbid the new firing. A known history refers to the same
entry and reached roots as the saved match and the new decision. -/
def use? {r : R} (s : R) (rule : Live.Rule S d O) (saved : Saved r rule.request) :
    Trail r s → Option (Live.Entry S d O × R)
  | .unavailable => Live.attempt s rule
  | .known es _ =>
    if es.all (fun e => separated e rule.request.source) then
      (Live.prepareWith s rule (fun _ => some saved.answer)).bind (Live.publish s rule)
    else Live.attempt s rule

theorem exact_reuse {r s : R} (rule : Live.Rule S d O) (saved : Saved r rule.request)
    (log : Trail r s) : use? s rule saved log = Live.attempt s rule := by
  cases log with
  | unavailable => rfl
  | known es evidence =>
    by_cases apart : es.all (fun e => separated e rule.request.source) = true
    · have unchanged : capture s rule.request = capture r rule.request := by
        unfold capture; rw [read_after_edits evidence apart]
      have hit := unchanged.trans saved.original
      simp [use?,apart,Live.attempt,Live.prepare,hit]
    · simp [use?,apart]

/-- Number of address comparisons before validation accepts or finds
the first overlapping edit. It does not price the individual path comparison
or the retention of a live binding frame. -/
def validation (a : Address O) : List (Address O) → Bool × Nat
  | [] => (true,0)
  | e::es => if separated e a then
      let tail := validation a es
      (tail.1,tail.2+1)
    else (false,1)

theorem validation_answer (a : Address O) (xs : List (Address O)) :
    (validation a xs).1 = xs.all (fun e => separated e a) := by
  induction xs with
  | nil => rfl
  | cons e es ih => cases h : separated e a <;> simp [validation,h,ih]

theorem validation_work (a : Address O) (xs : List (Address O)) :
    (validation a xs).2 = min xs.length ((xs.takeWhile (fun e => separated e a)).length+1) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases h : separated e a <;> simp [validation,h,ih]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransfers.Reuse
