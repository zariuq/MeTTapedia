module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.SwapRevisions
public import Mettapedia.Machines.CallabilityTranslation

/-!
# An empty head and an empty bucket differ

A data expression may become a call when the first equation of its
head appears. The changed equation need not be a candidate for this
particular argument. Count support for the head separately from the
postings used for a particular call. This is the live occurrence
translation of `Machines.CallabilityTranslation`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Callability

open Mettapedia.Machines.CallabilityTranslation
open Analysis

variable {R : Type*} {H V : Type} (offers : R → H → Bool) (fixed : H → Bool)

def grade (name : H) (r : R) : Nat := if offers r name then 1 else 0

def number (rs : Book R) (name : H) := counts (grade offers name) rs 0

def visible (amount : H → Nat) (name : H) := fixed name || decide (0 < amount name)

def live (rs : Book R) := visible fixed (number offers rs)

theorem present (rs : Book R) (name : H) :
    live offers fixed rs name = true ↔ fixed name = true ∨ ∃ e ∈ rs, offers e.2 name = true := by
  simp only [live,visible,number,counts,Bool.or_eq_true,decide_eq_true_eq,List.countP_pos_iff]
  apply or_congr_right
  apply exists_congr
  intro e
  cases h : offers e.2 name <;> simp [grade,h]

theorem put_count (rs : Book R) (e : Row R) (name : H) :
    number offers (e::rs) name = number offers rs name + (offers e.2 name).toNat := by
  unfold number
  rw [put]
  cases h : offers e.2 name <;> simp [contribution,grade,h]

theorem inserted (rs : Book R) (e : Row R) (src : Source H V) :
    (capture (live offers fixed rs) src).plan = compile (live offers fixed (e::rs)) src ↔
      ∀ h ∈ observedNames src, offers e.2 h = true → live offers fixed rs h = true := by
  rw [capture_compiles,compile_eq_iff_names]
  apply forall_congr'
  intro name
  apply forall_congr'
  intro _
  unfold live visible
  rw [put_count]
  cases fixed name <;> cases offers e.2 name <;> simp

/-- Only the last supporting deletion can change an ordinary head
to data. The fixed vocabulary overrides an empty row set. -/
theorem removed {rs : Book R} {e : Row R} (ord : Ordered rs) (hit : e ∈ rs)
    (src : Source H V) :
    (capture (live offers fixed rs) src).plan = compile (live offers fixed (dropAt e.1 rs)) src ↔
      ∀ h ∈ observedNames src, offers e.2 h = true →
        fixed h = true ∨ number offers rs h ≠ 1 := by
  rw [capture_compiles,compile_eq_iff_names]
  apply forall_congr'
  intro name
  apply forall_congr'
  intro _
  have amount : number offers rs name =
      number offers (dropAt e.1 rs) name + (offers e.2 name).toNat := by
    unfold number
    rw [Analysis.take _ ord hit]
    cases h : offers e.2 name <;> simp [contribution,grade,h]
  unfold live visible
  rw [amount]
  cases fixed name <;> cases offers e.2 name <;> simp
  omega

/-- Compute the count from the old analysis and the edits without
consulting the new store. -/
def revised (rs : Book R) (changes : List (Edit R)) (name : H) : Nat :=
  let v := grade offers name
  changes.foldl (adjust v) (counts v rs) 0

theorem current {rs : Book R} {changes : List (Edit R)}
    (ord : Ordered rs) (h : History rs changes) :
    revised offers rs changes = number offers (applyAll rs changes) := by
  funext name
  simp only [revised,number,after_edits _ ord h]

theorem checked {rs : Book R} {changes : List (Edit R)}
    (ord : Ordered rs) (h : History rs changes) (src : Source H V) :
    refresh (visible fixed (revised offers rs changes)) (capture (live offers fixed rs) src) =
      compile (live offers fixed (applyAll rs changes)) src := by
  rw [current offers ord h,refresh_capture]
  rfl

theorem moved (a b : Book R) (e m : Row R) (name : H) :
    number offers (m::(a ++ e::b)) name =
      number offers (a ++ (e.1,m.2)::b) name + (offers e.2 name).toNat := by
  unfold number
  rw [Swap.one_lost]
  cases h : offers e.2 name <;> simp [contribution,grade,h]

end Callability

end Mettapedia.GSLT.Compilation.BottomUp.Growing
