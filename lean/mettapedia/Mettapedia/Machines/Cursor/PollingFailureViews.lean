module

public import Mettapedia.Machines.Cursor.Polling

/-!
# When a consumer may forget a storage failure code

The terminal channel is visible to some clients and hidden by others.
A projection of the failure reason preserves the exact poll count,
partial results, residual and distinction between failure and exhaustion.
A retry policy or diagnostic can use the projected channel precisely if
its observations are constant on the identified reasons.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling.FailureViews

variable {S A B : Type} (f : Failure → Failure)

def coarsen : Stop → Stop
  | .failed e => .failed (f e)
  | .cut => .cut
  | .exhausted => .exhausted

def forget (p : Pull S A) : Pull S A := fun s =>
  match p s with
  | (.failed e,t) => (.failed (f e),t)
  | other => other

variable {p : Pull S A} {d : Demand} {s u : S} {n : Nat} {xs : List A} {r : Stop}

theorem forward (h : Reads p d s n xs r u) :
    Reads (forget f p) d s n xs (coarsen f r) u := by
  induction h with
  | empty step => exact .empty (by simp [forget,step])
  | first step => exact .first (by simp [forget,step])
  | fault step => exact .fault (by simp [forget,step])
  | progress step _ ih => exact .progress (by simp [forget,step]) ih
  | item step _ ih => exact .item (by simp [forget,step]) ih

private theorem reply {t : S} {v : Reply A}
    (h : forget f p s = (v,t)) :
    match v with
    | .failed e => ∃ reason, p s = (.failed reason,t) ∧ f reason = e
    | _ => p s = (v,t) := by
  obtain ⟨step,next,spec⟩ : ∃ a b, p s = (a,b) := ⟨_,_,rfl⟩
  cases step <;> simp only [forget,spec,Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl,rfl⟩ <;> simp [spec]

theorem reads_iff :
    Reads (forget f p) d s n xs r u ↔
      ∃ reason, Reads p d s n xs reason u ∧ coarsen f reason = r := by
  constructor
  · intro h
    induction h with
    | empty step => exact ⟨_,.empty (reply f step),rfl⟩
    | first step => exact ⟨_,.first (reply f step),rfl⟩
    | @fault _ _ _ e step =>
      obtain ⟨a,pull,hit⟩ := reply f step
      exact ⟨_,.fault pull,congrArg Stop.failed hit⟩
    | progress step _ ih =>
      obtain ⟨reason,old,rfl⟩ := ih
      exact ⟨_,.progress (reply f step) old,rfl⟩
    | item step _ ih =>
      obtain ⟨reason,old,rfl⟩ := ih
      exact ⟨_,.item (reply f step) old,rfl⟩
  · rintro ⟨reason,old,rfl⟩
    exact forward f old

theorem exhaustion :
    Reads (forget f p) d s n xs .exhausted u ↔ Reads p d s n xs .exhausted u := by
  rw [reads_iff]
  constructor
  · rintro ⟨r,h,e⟩
    cases r <;> first | exact h | cases e
  · exact fun h => ⟨_,h,rfl⟩

theorem cut :
    Reads (forget f p) d s n xs .cut u ↔ Reads p d s n xs .cut u := by
  rw [reads_iff]
  constructor
  · rintro ⟨r,h,e⟩
    cases r <;> first | exact h | cases e
  · exact fun h => ⟨_,h,rfl⟩

/-- Characterization for a scan with one undifferentiated invalidation
reply. Includes readers that report "incomplete" for every failure. -/
theorem one_code_iff (obs : Stop → B) :
    (∀ stop, obs (coarsen (fun _ => .invalidated) stop) = obs stop) ↔
      (∀ a b, obs (.failed a) = obs (.failed b)) := by
  constructor
  · intro keep a b
    exact (keep (.failed a)).symm.trans (keep (.failed b))
  · intro same stop
    cases stop with
    | failed e => exact same .invalidated e
    | _ => rfl

theorem distinguish :
    let retry := fun r : Stop => decide (r = .failed .invalidated)
    retry (.failed .capacity) ≠ retry (coarsen (fun _ => .invalidated) (.failed .capacity)) ∧
    retry (.failed .incomplete) ≠ retry (coarsen (fun _ => .invalidated) (.failed .incomplete)) := by
  decide

end Mettapedia.Machines.Cursor.Polling.FailureViews
