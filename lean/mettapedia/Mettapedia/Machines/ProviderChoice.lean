module

public import Std

/-!
# Recovering the owner of the selected declaration

A directory may retain the first position even when a later row supplies
the actual declaration. A reduction keeps the last full entry, or the
last entry when there is no full one. This combination is associative, so
a tree index may group the candidates without changing the owner.

A shortcut may identify rows by any key. Its exact condition is relative
to what the consumer can observe. It includes a body when the consumer
may read a body, and a validation outcome when the consumer must check
the provider. A key need not identify other parts of the row.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProviderChoice

variable {A R K : Type} {strong : A → Bool} {x y z : A} {xs ys : List A}

/-- Prefer an available body to a signature. Break ties in favor
of the later declaration. -/
def prefer (strong : A → Bool) (x y : A) :=
  if strong y || !strong x then y else x

theorem associative (strong : A → Bool) (x y z : A) :
    prefer strong (prefer strong x y) z = prefer strong x (prefer strong y z) := by
  cases a : strong x <;> cases b : strong y <;> cases c : strong z <;> simp [prefer,a,b,c]

theorem idempotent (strong : A → Bool) (x : A) : prefer strong x x = x := by
  simp [prefer]

def winner (strong : A → Bool) (x : A) (xs : List A) :=
  xs.foldl (prefer strong) x

theorem chosen : winner strong x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => exact List.mem_singleton_self _
  | cons y ys ih =>
    have h := ih (x := prefer strong x y)
    change winner strong (prefer strong x y) ys ∈ x :: y :: ys
    cases a : strong x <;> cases b : strong y <;> simp [prefer,a,b] at h ⊢ <;> grind only

theorem regroup (strong : A → Bool) (x y : A) (xs ys : List A) :
    winner strong x (xs ++ y :: ys) = prefer strong (winner strong x xs) (winner strong y ys) := by
  unfold winner
  rw [List.foldl_append,List.foldl_cons]
  generalize xs.foldl (prefer strong) x = a
  induction ys generalizing y with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons,List.foldl_cons,associative,ih]

theorem full_iff :
    strong (winner strong x xs) = true ↔ ∃ a ∈ x :: xs, strong a = true := by
  induction xs generalizing x with
  | nil => simp [winner]
  | cons y ys ih =>
    change strong (winner strong (prefer strong x y) ys) = true ↔ _
    rw [ih]
    simp only [List.mem_cons,exists_eq_or_imp]
    cases a : strong x <;> cases b : strong y <;> simp [prefer,a,b]

/-- A later full occurrence, or any later occurrence after a signature,
would contradict selection. This specifies position even when values repeat. -/
theorem rightmost :
    ∃ before after : List A, x :: xs = before ++ winner strong x xs :: after ∧
      ∀ a ∈ after, strong (winner strong x xs) = true ∧ strong a = false := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = rev
  induction rev with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons z rest ih =>
    rw [List.reverse_cons,regroup,show winner strong z [] = z from rfl]
    generalize rest.reverse = ys at *
    change ∃ left right, x :: (ys ++ [z]) = left ++ prefer strong (winner strong x ys) z :: right ∧ _
    by_cases h : (strong z || !strong (winner strong x ys)) = true
    · refine ⟨x :: ys,[],by simp [prefer,h],by simp⟩
    · obtain ⟨before,after,eq,tail⟩ := ih
      simp only [Bool.or_eq_true,Bool.not_eq_true',not_or] at h
      have bad : strong z = false := Bool.eq_false_iff.mpr h.1
      have good : strong (winner strong x ys) = true := by
        cases e : strong (winner strong x ys)
        · exact (h.2 e).elim
        · rfl
      refine ⟨before,after ++ [z],?_,?_⟩
      · change (x :: ys) ++ [z] = _
        rw [eq]
        simp [prefer,bad,good]
      · intro a mem
        simp only [List.mem_append,List.mem_singleton] at mem
        rcases mem with m | rfl
        · simpa [prefer,bad,good] using tail _ m
        · simp [prefer,bad,good]

variable [DecidableEq K] {key : A → K} {see : A → R}

/-- The first comparison is with the cached directory entry. The rest
of the search is necessary only if its key differs. -/
def recover (key : A → K) (see : A → R) (rows : List A) (wanted : A) : Option R :=
  (rows.find? fun b => decide (key b = key wanted)).map see

theorem fast (same : key x = key y) :
    recover key see (x :: xs) y = some (see x) := by
  simp [recover,same]

theorem complete (found : y ∈ xs) :
    ∃ a ∈ xs, key a = key y ∧ recover key see xs y = some (see a) := by
  unfold recover
  cases h : xs.find? (fun b => decide (key b = key y)) with
  | none => exact (List.find?_eq_none.mp h y found (by simp)).elim
  | some a =>
    exact ⟨a,List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun b => decide (key b = key y)) h),rfl⟩

/-- A key is exactly as fine as it needs to be when equal keys imply
equal observations. Necessity follows already from lists of length two. -/
theorem recover_iff :
    (∀ rows : List A, ∀ wanted ∈ rows, recover key see rows wanted = some (see wanted)) ↔
      ∀ a b, key a = key b → see a = see b := by
  constructor
  · intro all a b same
    have answer := all [a,b] b (by simp)
    rw [fast same] at answer
    exact Option.some.inj answer
  · intro observes rows wanted member
    obtain ⟨a,_,same,hit⟩ := complete (key := key) (see := see) member
    rw [hit,observes a wanted same]

theorem selected (available : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, key a = key b → see a = see b) :
    recover key see (x :: xs) (winner strong x xs) = some (see (winner strong x xs)) := by
  obtain ⟨a,mem,same,hit⟩ := complete (key := key) (see := see)
    (chosen (strong := strong) (x := x) (xs := xs))
  rw [hit,available a mem _ chosen same]

end Mettapedia.Machines.ProviderChoice
