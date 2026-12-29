module

public import Mettapedia.OSLF.Syntax.ProcTelescope

/-!
# Intrinsic evaluation of the named root rules

Pattern tests and consistent merging use the named model's common
matcher. Each matched continuation is evaluated by ordinary bind
on its previously determined input context. This includes persistent
joins, empty joins, both receive orders and unquoting. Closure under
evaluation contexts and equations is a separate relation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


abbrev NamedStep := Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Step

/-- Only the retained receiver is needed if the input is persistent. -/
def retain (r : Option Proc) (t : P []) : Option (P []) :=
  match r with
  | none => some t
  | some p => (closed.process p).map (fun u => parallel [u,t])

def intrinsic (a : RootAction) : Option (P []) :=
  match a with
  | .blocked => none
  | .unquote p => closed.process p
  | .deliver body keep found => do
    let s ← found
    let t ← (compileBody body).deliver s
    retain keep t

theorem retain_exact (p q : Proc) :
    (closed.process q).bind (retain (some p)) = closed.process (.par [p,q]) := by
  simp only [Scope.process,Scope.processes]
  cases h : closed.process p <;> cases closed.process q <;> simp [retain,h]

theorem intrinsic_exact (a : RootAction) :
    intrinsic a = a.perform.bind closed.process := by
  cases a with
  | blocked | unquote => rfl
  | deliver p keep found =>
    cases found with
    | none => cases keep <;> rfl
    | some s =>
      simp only [intrinsic,Option.bind_eq_bind,Option.bind_some,deliver_exact]
      cases keep with
      | none =>
        simp only [RootAction.perform,Option.bind_some]
        cases checkedSubstProc s p <;> simp [retain]
      | some r =>
        simp only [RootAction.perform,Option.bind_some]
        cases checkedSubstProc s p with
        | none => rfl
        | some q => exact retain_exact r q

def next (p : Proc) : Option (P []) := intrinsic (rootMatch p)

theorem next_exact (p : Proc) :
    next p = (firstStep p).bind closed.process := intrinsic_exact _

theorem next_iff {p : Proc} {t : P []} :
    next p = some t ↔ ∃ q, NamedStep p q ∧ closed.process q = some t := by
  rw [next_exact,Option.bind_eq_some_iff]
  simp only [firstStep_iff,NamedStep]

theorem next_available {p : Proc} (h : procWF [] p) :
    (next p).isSome ↔ ∃ q, NamedStep p q := by
  constructor
  · intro yes
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨q,step,_⟩ := next_iff.mp hit
    exact ⟨q,step⟩
  · rintro ⟨q,step⟩
    rw [next_exact,firstStep_complete step,Option.bind_some,process_ok closed_defines]
    exact Step_preserves_wf step h

theorem no_next {p : Proc} (h : procWF [] p) :
    next p = none ↔ ∀ q, ¬ NamedStep p q := by
  simpa using not_congr (next_available h)

end Mettapedia.OSLF.Binding.ProcMigration
