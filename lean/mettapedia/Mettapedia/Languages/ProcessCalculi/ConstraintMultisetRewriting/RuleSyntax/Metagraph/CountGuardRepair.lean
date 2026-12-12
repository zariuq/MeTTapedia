module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardUpdates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardAdmissions

/-! # Repair a derived rule-admission mask after one accepted edit
The footprint comes from the declaration, including absent keys. A zero
input bound contributes no read. Rule order and duplicate declarations
are preserved. The old mask must belong to this same fixed program and
entry bag; no answers or permissions are stored in it. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardRepair
open StableCountGuards (eligible watched)
open CountGuardAdmissions (mask)
open StableCountRuns (Law Bag)
variable {A : Type} [DecidableEq A]

def depends (rs : List (Law A)) (r : Law A) : List A :=
  r.guard.keys ++ (PositiveBagOverlaps.lower r.body).1.filter (fun a => decide (a ∈ watched rs))

def affected (rs : List (Law A)) (r : Law A) (removed added : List A) :=
  (depends rs r).any (fun a => decide (a ∈ removed ∨ a ∈ added))

theorem footprint (rs : List (Law A)) (r : Law A) {x y : A → Nat} (agree : ∀ a ∈ depends rs r, x a = y a) :
    eligible (watched rs) x r = eligible (watched rs) y r := by
  unfold eligible
  rw [r.guard.eval_congr (fun a ha => agree a (List.mem_append_left _ ha))]
  congr 1; apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  apply forall₂_congr; intro a watched_
  by_cases in_ : a ∈ (PositiveBagOverlaps.lower r.body).1
  · rw [agree a (List.mem_append_right _ (List.mem_filter.mpr ⟨in_,by simpa using watched_⟩))]
  · simp [List.count_eq_zero.mpr in_]

theorem untouched (rs : List (Law A)) (r : Law A) {s t : Bag A} {removed added : List A}
    (valid : CountGuardUpdates.edit s removed added = some t) (no : affected rs r removed added = false) :
    eligible (watched rs) s.count r = eligible (watched rs) t.count r := by
  apply footprint; intro a ha
  have n : a ∉ removed ∧ a ∉ added := by
    have non := List.any_eq_false.mp no a ha; simpa using non
  rw [CountGuardUpdates.counts valid a]; simp [CountGuardUpdates.afterCount,List.count_eq_zero.mpr n.1,List.count_eq_zero.mpr n.2]

/-- Zip against the original rule order, declining a malformed mask. -/
def patchMask (rs : List (Law A)) (newCount : A → Nat) (removed added : List A) : List (Law A) → List Bool → Option (List Bool)
  | [],[] => some []
  | r::rules,b::bits => (patchMask rs newCount removed added rules bits).map
      ((if affected rs r removed added then eligible (watched rs) newCount r else b)::·)
  | _,_ => none

theorem patch_exact (rs : List (Law A)) {s t : Bag A} {removed added : List A}
    (valid : CountGuardUpdates.edit s removed added = some t) :
    patchMask rs t.count removed added rs (mask rs s.count) = some (mask rs t.count) := by
  suffices ∀ rules : List (Law A), patchMask rs t.count removed added rules (rules.map (eligible (watched rs) s.count)) =
      some (rules.map (eligible (watched rs) t.count)) from this rs
  intro rules; induction rules with
  | nil => rfl
  | cons r rules ih =>
    cases h : affected rs r removed added with
    | true => simp [patchMask,h,ih]
    | false => simp [patchMask,h,ih,untouched rs r valid h]

theorem shape (rs rules : List (Law A)) (env : A → Nat) (removed added : List A) (bits : List Bool) :
    (patchMask rs env removed added rules bits).isSome = true ↔ rules.length = bits.length := by
  induction rules generalizing bits with
  | nil => cases bits <;> simp [patchMask]
  | cons r rules ih => cases bits <;> simp [patchMask,ih]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CountGuardRepair
