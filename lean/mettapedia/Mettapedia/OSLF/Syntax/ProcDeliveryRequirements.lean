module

public import Mettapedia.OSLF.Syntax.ProcReaction

/-!
# Which deliveries can close an open continuation?

The check looks only at the free uses in the compiled interface and
the matched substitution. A request for a channel requires a name and
a quoted free occurrence cannot be satisfied by delivery. Two uses of
the same spelling are projections of the same received value.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


def provided (s : Subst) : Request → Bool
  | (.datum,x) => (lookup x s).any (dataWF [])
  | (.channel,x) =>
    match lookup x s with
    | some (.name n) => nameWF [] n
    | _ => false
  | (.quotedDatum,_) | (.quotedChannel,_) => false

theorem provided_iff (s : Subst) (i : Request) :
    ((closed.after s).get i).isSome = provided s i := by
  obtain ⟨k,x⟩ := i
  cases k with
  | quotedDatum | quotedChannel => rfl
  | datum =>
    change (closed.active.value (substData s (.var x))).isSome = _
    rw [value_ok closed_defines.active,substData,provided]
    cases lookup x s <;> rfl
  | channel =>
    change (closed.active.name (substName s (.var x))).isSome = _
    rw [name_ok closed_defines.active,substName,provided]
    cases lookup x s with
    | none => rfl
    | some d => cases d <;> rfl

theorem channel_determines_value {s : Subst} {x : ℕ} {n : N []}
    (h : (closed.after s).active.channel x = some n) :
    (closed.after s).active.data x = some (nameD n) := by
  change closed.active.name (substName s (.var x)) = _ at h
  change closed.active.value (substData s (.var x)) = _
  rw [substName] at h
  rw [substData]
  cases e : lookup x s with
  | none => rw [e] at h; contradiction
  | some d =>
    rw [e] at h
    cases d with
    | name m => exact congrArg (Option.map nameD) h
    | _ => contradiction

theorem accepts_iff (p : Proc) (s : Subst) :
    (checkedSubstProc s p).isSome ↔
      (∃ xs, procWF xs p) ∧ ∀ i ∈ requests p, provided s i := by
  rw [← deliver_domain,OpenProcess.deliver,OpenProcess.domain,template_domain]
  exact and_congr_right (fun _ => forall_congr' (fun i =>
    forall_congr' (fun _ => iff_of_eq (congrArg (· = true) (provided_iff s i)))))

def OpenProcess.missing (b : OpenProcess) (s : Subst) : Option Request :=
  b.inputs.find? (fun i => !(provided s i))

theorem missing_iff (p : Proc) (s : Subst) :
    (compileBody p).missing s = none ↔ ∀ i ∈ requests p, provided s i := by
  simp [OpenProcess.missing,compileBody,List.find?_eq_none]

theorem failure_at {p : Proc} {s : Subst} {i : Request}
    (missing : (compileBody p).missing s = some i) :
    i ∈ requests p ∧ provided s i = false ∧ checkedSubstProc s p = none := by
  have required : i ∈ requests p := List.mem_of_find?_eq_some missing
  have no : provided s i = false := by simpa using List.find?_some missing
  refine ⟨required,no,?_⟩
  cases result : checkedSubstProc s p with
  | none => rfl
  | some q =>
    have ok := ((accepts_iff p s).mp (by rw [result]; rfl)).2 i required
    simp [no] at ok

end Mettapedia.OSLF.Binding.ProcMigration
