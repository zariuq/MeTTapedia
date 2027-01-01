module

public import Mettapedia.Languages.Lean.Spec.Versions.DeferredConstants
public import Mettapedia.Languages.Lean.Spec.Versions.ObservedHead
public import Mettapedia.Machines.ReadOnlyQueryLoad

/-!
# Loading definitions when head evaluation demands them

The static environment determines whether an entry needs a body. A
failed signature inspection is final without loading anything. An
accessible but unmaterialized definition is not an opaque constant.
The supplier answers for the exact revision and original caller. One
load suffices across universe instantiations of that name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Deferred

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean
open Mettapedia.Machines ReadOnlyQuery ReadOnlyQueryDemand
open Head

local instance : DecidableEq Name := fun _ _ => decidable_of_iff _ nameEqB_iff

/-- This flag is determined by declaration kind, independently of
the expression in a deferred field. -/
def needsBody : ConstInfo → Bool
  | .defnInfo _ _ _ _ .safe | .defnInfo _ _ _ _ .unsafe | .thmInfo .. => true
  | _ => false

def request (ready : Name → Bool) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (k : Key) : Option (Delayed.Reply Expr) :=
  match Check.constJ (stage ready t).visible U s k.1 k.2 k.2 with
  | none => some .absent
  | some _ =>
    if !ready k.1 && (t.visible.lookup k.1).any needsBody then none
    else some (symbol (stage ready t) U s k)

variable {ready : Name → Bool} {t : Theory} {U : Nat} {s : DefinitionSafety}
  {q : Residual} {n : Nat} {k : Key}

theorem present (no : (t.visible.lookup k.1).any needsBody = false) :
    (stage ready t).visible.lookup k.1 = t.visible.lookup k.1 := by
  rw [visible]
  simp only [restrict]
  cases entry : t.visible.lookup k.1 with
  | none => rfl
  | some ci =>
    rw [entry] at no
    cases ready k.1
    · cases ci <;> try rfl
      · rename_i mode
        cases mode <;> first | rfl | contradiction
      · contradiction
    · rfl

theorem truthful : Truthful (symbol t U s) (request ready t U s) := by
  intro k v h
  rw [request, type_unchanged] at h
  split at h
  · rename_i bad
    rw [symbol, bad]
    exact (Option.some.inj h).symm
  · split at h
    · contradiction
    · rename_i no
      have same : (stage ready t).visible.lookup k.1 = t.visible.lookup k.1 := by
        cases b : ready k.1 with
        | true =>
          rw [visible]
          simp only [restrict, b]
          cases t.visible.lookup k.1 <;> rfl
        | false =>
          apply present
          simpa [b] using no
      rw [← Option.some.inj h]
      simp only [symbol, Check.constJ, Check.deltaJ, same]

/-- A fixed number of machine steps. More loads cannot turn exhaustion
of this separate step budget into a result. -/
def question (steps : Nat) (q : Residual) :
    Program Key (Delayed.Reply Expr) (Check.Res Expr) :=
  ReadOnlyQuery.map (status steps) (service.machine.slice steps q)

def required (ready : Name → Bool) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (steps : Nat) (q : Residual) :=
  Load.missing Prod.fst (symbol t U s) (request ready t U s) (question steps q)

def query (ready : Name → Bool) (t : Theory) (U : Nat) (s : DefinitionSafety)
    (steps : Nat) (q : Residual) (loads : Nat) :=
  Load.retry Prod.fst (symbol t U s) (question steps q) loads (request ready t U s)

theorem exact_result {a : Check.Res Expr} {loads : Nat} :
    (query ready t U s n q loads).2 = .ok a ↔
      (required ready t U s n q).card ≤ loads ∧ answer t U s n q = a := by
  unfold query required
  rw [Load.result_iff Prod.fst truthful]
  simp only [question, run_map, answer, observe, AdaptiveSlice.Machine.observe]

theorem exact_loads {loads : Nat} (enough : (required ready t U s n q).card ≤ loads) :
    let done := query ready t U s n q loads
    done.2 = .ok (answer t U s n q) ∧ done.1.Nodup ∧ done.1.toFinset = required ready t U s n q :=
  ⟨exact_result.mpr ⟨enough, rfl⟩,
    (Load.sufficient Prod.fst truthful (question n q) enough).2⟩

theorem charged {loads : Nat} (few : loads < (required ready t U s n q).card) :
    ∃ k, (query ready t U s n q loads).2 = .error k ∧
      k.1 ∈ required ready t U s n q ∧ k.1 ∉ (query ready t U s n q loads).1 := by
  obtain ⟨k, miss, _, once, sub⟩ := Load.short Prod.fst truthful (question n q) few
  exact ⟨k, miss, sub (List.mem_toFinset.mpr List.mem_cons_self), (List.nodup_cons.mp once).1⟩

/-- No charge for a declaration absent from the actual path, for an
inaccessible constant, or for a theorem already sealed by the revision. -/
theorem required_iff {name : Name} :
    name ∈ required ready t U s n q ↔
    ∃ r ∈ (observe t U s n q).reads, r.1.1 = name ∧ ready name = false ∧
      (t.visible.lookup name).any needsBody = true ∧
      Check.constJ t.visible U s name r.1.2 r.1.2 ≠ none := by
  unfold required
  rw [Load.mem_missing]
  simp only [question, run_map, observe, AdaptiveSlice.Machine.observe]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  rw [request, type_unchanged]
  by_cases same : r.1.1 = name
  · rw [same]
    cases Check.constJ t.visible U s name r.1.2 r.1.2 <;> simp
  · simp [same]

end Mettapedia.Languages.Lean.Spec.Revision.Deferred
