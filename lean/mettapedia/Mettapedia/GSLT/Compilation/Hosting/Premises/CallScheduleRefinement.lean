module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
import Mettapedia.Data.List.NatSums

/-! # Closing a table using its last activations

A completed body scan is local to the requests it reached. Once those
replies are current, the observed result of the scan justifies closure
even when unrelated entries have changed in the meantime.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

open CallReturn
open Mettapedia.Data.List (sum_map_le_of_mem sum_map_le_of_subset)

variable {Request Value Test RuleId : Type} {P : Program Request Value Test RuleId}

/-- Each reply examined by a premise consumes one unit, including a
reply that the continuation rejects. -/
def bodyWork (test : Test → Bool) (read : Request → List Value) : Body Request Value Test → Nat
  | .refuse | .yield _ | .fresh _ _ => 0
  | .check guard rest => if test guard then bodyWork test read rest else 0
  | .invoke request resume =>
    (read request).length + ((read request).map fun reply => bodyWork test read (resume reply)).sum

private theorem sum_flatMap_map {A B : Type} (rows : List A) (visit : A → List B) (weight : B → Nat) :
    ((rows.flatMap visit).map weight).sum = (rows.map fun row => ((visit row).map weight).sum).sum := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [List.sum_append,ih]

theorem bodyWork_eq_reads (test : Test → Bool) (read : Request → List Value) (body : Body Request Value Test) :
    bodyWork test read body = ((scanBody test read body).requests.map fun q => (read q).length).sum := by
  induction body with
  | refuse | fresh | yield => rfl
  | check guard rest ih => cases holds : test guard <;> simp [bodyWork, scanBody_check, holds, ih]
  | invoke req resume ih => simp [bodyWork, scanBody_invoke, sum_flatMap_map, Function.comp_def, ih]

/-- An activation charges the poll and the premise candidates. -/
def scanWork (plan : SharedCalls.Effective P) (read : Request → List Value) (request : Request) : Nat :=
  1 + ((plan.entries request).map fun (_,body) => bodyWork plan.test read body).sum

theorem scanWork_eq_reads (plan : SharedCalls.Effective P) (read : Request → List Value) (request : Request) :
    scanWork plan read request = 1 + ((scan plan read request).requests.map fun q => (read q).length).sum := by
  simp [scanWork,scan,sum_flatMap_map,Function.comp_def,bodyWork_eq_reads]

/-- Enlarging the table can add candidate work. Reordering the enlarged
reply lists preserves the bound. -/
theorem bodyWork_mono (test : Test → Bool) {before after : Request → List Value}
    (unique : ∀ request, (before request).Nodup)
    (more : ∀ request, before request ⊆ after request) (body : Body Request Value Test) :
    bodyWork test before body ≤ bodyWork test after body := by
  induction body with
  | refuse | fresh | yield => exact Nat.le_refl _
  | check guard rest ih => cases allowed : test guard <;> simp [bodyWork,allowed,ih]
  | invoke req resume ih =>
    let remaining := fun reply => bodyWork test after (resume reply)
    have sameReplies := sum_map_le_of_mem (before req) (fun reply _ => ih reply)
    have length := (unique req).length_le_of_subset (more req)
    have moreReplies := sum_map_le_of_subset remaining (unique req) (more req)
    exact Nat.add_le_add length (sameReplies.trans moreReplies)

theorem scanWork_mono (plan : SharedCalls.Effective P) {before after : Request → List Value}
    (unique : ∀ request, (before request).Nodup)
    (more : ∀ request, before request ⊆ after request) (request : Request) :
    scanWork plan before request ≤ scanWork plan after request := by
  unfold scanWork
  exact Nat.add_le_add_left (sum_map_le_of_mem _ (fun entry _ => bodyWork_mono plan.test unique more entry.2)) _

variable [DecidableEq Request] [DecidableEq Value]

structure LastScan (plan : SharedCalls.Effective P) (table : Snapshot Request Value) (request : Request) where
  read : Request → List Value
  covered : ∀ sub ∈ (scan plan read request).requests, sub ∈ table.requests
  grows : ∀ sub ∈ (scan plan read request).requests, read sub <+: table.read sub
  currentSize : ∀ sub ∈ (scan plan read request).requests, (table.read sub).length = (read sub).length
  published : ∀ value ∈ (scan plan read request).replies, value ∈ table.read request

/-- Last activations that used current replies establish closure without
rerunning their bodies against the complete table. -/
theorem checkClosed_of_scans (plan : SharedCalls.Effective P) (table : Snapshot Request Value)
    (last : ∀ request ∈ table.requests, LastScan plan table request) : checkClosed plan table = true := by
  apply List.all_eq_true.mpr
  intro request present
  let visit := last request present
  have current (sub : Request) (seen : sub ∈ (scan plan visit.read request).requests) : table.read sub = visit.read sub := by
    have size := visit.currentSize sub seen
    obtain ⟨suffix,same⟩ := visit.grows sub seen
    rw [← same, List.length_append] at size
    have empty : suffix.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp empty, List.append_nil] at same
    exact same.symm
  change ((scan plan table.read request).requests.all (table.requests.contains ·) &&
    (scan plan table.read request).replies.all ((table.read request).contains ·)) = true
  rw [request_frame plan visit.read table.read request current, Bool.and_eq_true]
  exact ⟨List.all_eq_true.mpr fun sub seen => by simpa using visit.covered sub seen,
    List.all_eq_true.mpr fun value seen => by simpa using visit.published value seen⟩

theorem exact_supported_at_last_scans (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    (supported : Supported P table)
    (last : ∀ request ∈ table.requests, LastScan plan table request)
    {request : Request} (present : request ∈ table.requests) (value : Value) :
    value ∈ table.read request ↔ ∃ trace, Walk P ⟨.call request, []⟩ trace ⟨.returned value, []⟩ :=
  exact_at_supported plan supported (checkClosed_of_scans plan table last) present value

theorem exact_at_last_scans (plan : SharedCalls.Effective P) {table : Snapshot Request Value}
    {journal : List (Entry Request Value)} (recorded : replay plan journal = some table)
    (last : ∀ request ∈ table.requests, LastScan plan table request)
    {request : Request} (present : request ∈ table.requests) (value : Value) :
    value ∈ table.read request ↔ ∃ trace, Walk P ⟨.call request, []⟩ trace ⟨.returned value, []⟩ :=
  exact_supported_at_last_scans plan (replay_supported plan recorded) last present value

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
