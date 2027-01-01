module

public import Mettapedia.Machines.Cursor.PollingBounds

/-!
# Filtering a snapshot one candidate at a time

A bounded poll can skip a candidate. The visible residual is the filter
of the unread suffix. Pushing down a coarser filter is exact for every
snapshot precisely if it keeps each possible hit. The number of polls
to the first item is the length of its gap plus one. Occurrences retain
their identities when a candidate is skipped.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling.Snapshot

variable {A : Type} (accept : A → Bool)

def scan : Pull (List A) A
  | [] => (.exhausted, [])
  | a :: xs => (if accept a then .item a else .progress, xs)

theorem sound : Sound (scan accept) (List.filter accept) where
  progress := by
    rintro (_|⟨a,xs⟩) t h
    · cases h
    · cases e : accept a <;> simp [scan,e] at h
      simp [e,h]
  item := by
    rintro (_|⟨a,xs⟩) t b h
    · cases h
    · cases e : accept a <;> simp [scan,e] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [e]
  exhausted := by
    rintro (_|⟨a,xs⟩) t h
    · rfl
    · cases e : accept a <;> simp [scan,e] at h

def skips (xs : List A) := (xs.filter fun x => !accept x).length

theorem live : Live (scan accept) (List.filter accept) (skips accept) 0 where
  toSound := sound accept
  pay := by
    rintro (_|⟨a,xs⟩) t h
    · cases h
    · cases e : accept a <;> simp [scan,e] at h
      simp [skips,e,h]
  release := by
    rintro (_|⟨a,xs⟩) t b h
    · cases h
    · cases e : accept a <;> simp [scan,e] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [skips,e]
  reliable := by
    rintro (_|⟨a,xs⟩) t why h
    · cases h
    · cases e : accept a <;> simp [scan,e] at h

theorem budget_eq (xs : List A) :
    budget (List.filter accept) (skips accept) 0 xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : accept a <;> simp [budget,skips,h] at ih ⊢ <;> omega

theorem all (xs : List A) :
    Reads (scan accept) .all xs (xs.length+1) (xs.filter accept) .exhausted [] := by
  induction xs with
  | nil => exact .empty rfl
  | cons a xs ih =>
    cases h : accept a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [h])]
      exact .progress (by simp [scan,h]) ih
    | true =>
      rw [List.filter_cons_of_pos h]
      exact .item (by simp [scan,h]) ih

/-- An empty reply needs the last probe even after all the keys failed. -/
theorem finish_iff (xs ys : List A) (fuel n : Nat) :
    start (scan accept) .all fuel xs = result (scan accept) .all n ys .exhausted [] ↔
      xs.length + 2 ≤ fuel ∧ n = xs.length+1 ∧ ys = xs.filter accept := by
  rw [finishes_iff]
  constructor
  · rintro ⟨le,obs⟩
    obtain ⟨rfl,rfl,_,_⟩ := obs.unique (all accept xs)
    exact ⟨le,rfl,rfl⟩
  · rintro ⟨le,rfl,rfl⟩
    exact ⟨le,all ..⟩

theorem gap (before : List A) (a : A) (tail : List A)
    (miss : ∀ b ∈ before, accept b = false) (hit : accept a = true) :
    Reads (scan accept) .first (before ++ a::tail) (before.length+1) [a] .cut tail := by
  induction before with
  | nil => exact .first (by simp [scan,hit])
  | cons x xs ih =>
    have e := miss x (.head _)
    exact .progress (by simp [scan,e]) (ih fun b hb => miss b (.tail _ hb))

theorem earliest (before : List A) (a : A) (tail : List A)
    (miss : ∀ b ∈ before, accept b = false) (hit : accept a = true)
    (fuel n : Nat) (ys rest : List A) :
    start (scan accept) .first fuel (before ++ a::tail) =
      result (scan accept) .first n ys .cut rest ↔
      before.length + 2 ≤ fuel ∧ n = before.length+1 ∧ ys = [a] ∧ rest = tail := by
  rw [finishes_iff]
  constructor
  · rintro ⟨le,obs⟩
    obtain ⟨rfl,rfl,_,rfl⟩ := obs.unique (gap accept before a tail miss hit)
    exact ⟨le,rfl,rfl,rfl⟩
  · rintro ⟨le,rfl,rfl,rfl⟩
    exact ⟨le,gap accept before a _ miss hit⟩

/-- The selected list is still ordered by the original snapshot. A
storage engine is free to skip only occurrences that cannot match. -/
theorem select_iff (candidate : A → Bool) :
    (∀ xs : List A, (xs.filter candidate).filter accept = xs.filter accept) ↔
    ∀ x, accept x = true → candidate x = true := by
  constructor
  · intro preserve x yes
    have same := preserve [x]
    cases e : candidate x <;> simp [e,yes] at same ⊢
  · intro covers xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : accept x with
      | false => cases e : candidate x <;> simp [h,e,ih]
      | true => simp [h,covers x h,ih]

theorem selected (candidate : A → Bool) (covers : ∀ x, accept x = true → candidate x = true)
    (xs : List A) :
    let ys := xs.filter candidate
    Reads (scan accept) .all ys (ys.length+1) (xs.filter accept) .exhausted [] ∧
      ys.length + 1 ≤ xs.length + 1 := by
  intro ys
  have obs := all accept (xs.filter candidate)
  rw [(select_iff accept candidate).mpr covers] at obs
  exact ⟨obs,Nat.succ_le_succ (List.length_filter_le ..)⟩

end Mettapedia.Machines.Cursor.Polling.Snapshot
