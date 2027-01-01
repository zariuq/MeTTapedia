module

public import Mettapedia.Machines.Cursor.PollingProductBounds

/-!
# A pure Boolean guard on a resumable cursor

A rejected item is one progress step. Filtering preserves the source's
final state, fault channel and exhaustive poll count. It can change the
first answer. The potential accounts for every rejection even when the
underlying provider replenishes its own budget on an item.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S A : Type} {p : Pull S A} {rows : S → List A}
    {φ : S → Nat} {credit : Nat}

def select (keep : A → Bool) (p : Pull S A) : Pull S A := fun s =>
  match p s with
  | (.item a,t) => (if keep a then .item a else .progress,t)
  | other => other

theorem Reads.selected (keep : A → Bool) {s n xs reason u}
    (read : Reads p .all s n xs reason u) :
    Reads (select keep p) .all s n (xs.filter keep) reason u := by
  induction n generalizing s xs with
  | zero => cases read
  | succ n ih =>
    cases read with
    | empty e => exact .empty (by simp [select,e])
    | fault e => exact .fault (by simp [select,e])
    | progress e more => exact .progress (by simp [select,e]) (ih more)
    | @item _ _ _ _ _ a _ e more =>
      cases h : keep a with
      | false =>
        rw [List.filter_cons_of_neg (by simp [h])]
        exact .progress (by simp [select,e,h]) (ih more)
      | true =>
        rw [List.filter_cons_of_pos h]
        exact .item (by simp [select,e,h]) (ih more)

theorem Live.selected (keep : A → Bool) (h : Live p rows φ credit) :
    Live (select keep p) (fun s => (rows s).filter keep) (budget rows φ credit) 0 where
  progress := by
    intro s t e
    obtain ⟨step,u,seen⟩ : ∃ v u, p s = (v,u) := ⟨_,_,rfl⟩
    cases step with
    | progress =>
      simp only [select,seen,Prod.mk.injEq,true_and] at e
      subst t
      rw [h.progress seen]
    | item x =>
      cases k : keep x <;> simp [select,seen,k] at e
      subst t
      rw [h.item seen,List.filter_cons_of_neg (by simp [k])]
    | _ => simp [select,seen] at e
  item := by
    intro s t a e
    obtain ⟨step,u,seen⟩ : ∃ v u, p s = (v,u) := ⟨_,_,rfl⟩
    cases step with
    | item x =>
      cases k : keep x <;> simp [select,seen,k] at e
      obtain ⟨rfl,rfl⟩ := e
      rw [h.item seen,List.filter_cons_of_pos k]
    | _ => simp [select,seen] at e
  exhausted := by
    intro s t e
    obtain ⟨step,u,seen⟩ : ∃ v u, p s = (v,u) := ⟨_,_,rfl⟩
    cases step with
    | exhausted => rw [h.exhausted seen,List.filter_nil]
    | item x => cases k : keep x <;> simp [select,seen,k] at e
    | _ => simp [select,seen] at e
  pay := by
    intro s t e
    obtain ⟨step,u,seen⟩ : ∃ v u, p s = (v,u) := ⟨_,_,rfl⟩
    cases step with
    | progress =>
      simp [select,seen] at e
      subst t
      exact h.progress_budget seen
    | item x =>
      cases k : keep x <;> simp [select,seen,k] at e
      subst t
      exact h.item_budget seen
    | _ => simp [select,seen] at e
  release := by
    intro s t a e
    obtain ⟨step,u,seen⟩ : ∃ v u, p s = (v,u) := ⟨_,_,rfl⟩
    cases step with
    | item x =>
      cases k : keep x <;> simp [select,seen,k] at e
      obtain ⟨rfl,rfl⟩ := e
      exact (h.item_budget seen).le
    | _ => simp [select,seen] at e
  reliable := by
    intro s t r e
    obtain ⟨step,u,seen⟩ : ∃ v u, p s = (v,u) := ⟨_,_,rfl⟩
    cases step with
    | failed => exact h.reliable seen
    | item x => cases k : keep x <;> simp [select,seen,k] at e
    | _ => simp [select,seen] at e

end Mettapedia.Machines.Cursor.Polling
