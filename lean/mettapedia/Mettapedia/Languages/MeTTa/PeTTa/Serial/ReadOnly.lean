module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.FrameEntry
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Inspection

/-!
# Read-only calls preserve the full state

A checked set of mutually calling equations has no writing operations.
Use the serial frame rule to strengthen agreement of named rows to
equality of states, including the allocation counter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial.ReadOnly

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Program matchValue matchBinding)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

variable {p : Program} {s t : State} {b : Subst} {i : Nat} {xs : List Atom} {out : Atom}

open Serial (Plan eval plan expressionPlan Invokes Finishes)
open Serial.FrameRule (Permission Preserved Within Rule Law Authorized Certified demand allows)
open EagerDFS (Control)
open SpaceSemantics (Program)

def only (p : Program) (heads : List String) : Permission where
  spaces := []
  removable := []
  cells := []
  forbidden := (p.equations.map (·.head)).filter (fun h => !heads.contains h)
  dispatchers := []
  reserved := "Add"

def Same (s t : State) := t = s
theorem lawOf : Law Same := ⟨fun _ => rfl,fun one two => Eq.trans two one⟩

variable {heads : List String} {c : Control} {input output : List Atom}
  {tag : String}

def Local (p : Program) (s : State) (c : Control) : Plan p s c → Prop
  | .result t _ _ => t = s
  | .stop _ | .jump .. | .choose .. | .collect .. | .push .. => True

private theorem fromFrame (action : Plan p s c)
    (framed : Rule p (Preserved (only p heads)) (Within p (only p heads)) action)
    (localResult : Local p s c action) :
    Rule p Same (Within p (only p heads)) action := by
  cases action with
  | result => exact localResult
  | _ => exact framed

private theorem expressions (e : Atom) :
    Local p s (.evaluate b e) (expressionPlan p s b e) := by
  unfold expressionPlan
  split <;> try first | exact rfl | exact True.intro
  all_goals first | (split <;> exact True.intro) | (unfold Serial.headed;split <;>
      first | exact True.intro | split <;> exact True.intro)

private theorem unchanged
    (ok : allows (only p heads) (demand (only p heads) tag) input = true)
    (run : StdLib.apply s tag input = .ok (t,output)) : t = s := by
  have noSpace : tag ≠ "new-space" := by
    intro eq
    simp [eq,demand,allows] at ok
  have noAdd : tag ≠ "add-atom" := by
    intro eq
    subst tag
    unfold demand at ok
    split at ok
    · contradiction
    simp [allows,only] at ok
    split at ok <;> simp_all
  have noRemove : tag ≠ "remove-atom" := by
    intro eq
    subst tag
    unfold demand at ok
    split at ok
    · contradiction
    simp [allows,only] at ok
    split at ok <;> simp_all
  have noChange : tag ≠ "change-state!" := by
    intro eq
    subst tag
    unfold demand at ok
    split at ok
    · contradiction
    simp [allows,only] at ok
    split at ok <;> simp_all
  exact StdLib.successful_apply_state noSpace noAdd noRemove noChange run

private theorem complete
    (ok : allows (only p heads) (demand (only p heads) tag) input = true) :
    Local p s (.arguments b (.function tag) [] input i) (Serial.application p s b tag input i) := by
  unfold Serial.application
  split
  · split
    · split
      · exact True.intro
      · exact unchanged ok (by assumption)
    · split <;> exact True.intro
  · exact True.intro

theorem pure (cert : Certified p (only p heads)) :
    FrameRule.Safe p Same (Within p (only p heads)) := by
  intro c permitted s
  apply fromFrame _ (cert.safe c permitted s)
  cases permitted with
  | data => rfl
  | expr => exact expressions _
  | @args b target rest values i allowed covered =>
    cases rest with
    | cons => rw [plan]; unfold Serial.nextArgument;split <;> exact True.intro
    | nil =>
      cases target with
      | data => rfl
      | function => exact complete allowed.full

theorem state (cert : Certified p (only p heads)) (member : tag ∈ heads)
    (primitive : tag ≠ "new-space" ∧ tag ≠ "add-atom" ∧ tag ≠ "remove-atom" ∧ tag ≠ "change-state!")
    (call : Invokes p s tag input t output) : t = s := by
  have ordinary : demand (only p heads) tag = .free := by
    obtain ⟨a,b,c,d⟩ := primitive
    simp [demand,only,a,b,c,d,member]
  obtain ⟨env,i,run⟩ := call
  have ok : Authorized p (only p heads) env (.function tag) [] input := by
    cases input <;> simp [Authorized,ordinary,allows]
  exact Serial.FrameRule.through (R := Same) lawOf (pure cert) (.args ok (by simp)) run

end Mettapedia.Languages.MeTTa.PeTTa.Serial.ReadOnly
