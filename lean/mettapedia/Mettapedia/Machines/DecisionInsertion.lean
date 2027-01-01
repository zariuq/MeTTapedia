module

public import Mettapedia.Machines.DecisionRounds

/-!
# Inserting decisive attempts without changing the order of the old ones

The old searches need not agree among themselves. A new success
must agree only with the first result it can displace. In particular
a new diagnosis can be safe even in a context that supports both
a proof and a disproof of the statement.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DecisionOrder

variable {Q A B : Type} {old new later : List Q} {ask : Q → Option A} {read : A → B}

theorem preserves.refl : preserves old old ask read :=
  fun ⦃_⦄ seen => ⟨_,seen,rfl⟩

theorem preserves.trans (first : preserves old new ask read) (second : preserves new later ask read) :
    preserves old later ask read := by
  intro _ early
  obtain ⟨_,mid,same⟩ := first early
  obtain ⟨_,last,agree⟩ := second mid
  exact ⟨_,last,same.trans agree⟩

theorem preserves.front (h : preserves old new ask read) (xs : List Q) :
    preserves (xs ++ old) (xs ++ new) ask read := by
  intro a answer
  cases eq : xs.findSome? ask with
  | none =>
    simp only [List.findSome?_append,eq,Option.none_or] at answer ⊢
    exact h answer
  | some b =>
    simp only [List.findSome?_append,eq,Option.some_or] at answer ⊢
    exact ⟨a,answer,rfl⟩

/-- An empty tail gives no obligation. A new result there supplies
an answer where the old plan would run out of work. -/
theorem insert_iff (q : Q) :
    preserves old (q :: old) ask read ↔
      ∀ ⦃a b⦄, old.findSome? ask = some a → ask q = some b → read a = read b := by
  constructor
  · intro ok a b hit extra
    obtain ⟨c,next,eq⟩ := ok hit
    have same : b = c := by simpa [List.findSome?_cons,extra] using next
    exact same ▸ eq
  · intro ok a hit
    cases extra : ask q with
    | none => exact ⟨a,by simpa [List.findSome?_cons,extra] using hit,rfl⟩
    | some b => exact ⟨b,by simp [extra],ok hit extra⟩

namespace Rounds

open Query

variable {poll : Query → Option A}

theorem insert_witnesses (ns : List Nat) (finish : List Query)
    (compatible : ∀ ⦃n⦄, n ∈ ns → ∀ ⦃q a b⦄,
      poll q = some a → poll (witness n) = some b → read a = read b) :
    preserves (plan false ns ++ finish) (plan true ns ++ finish) poll read := by
  induction ns with
  | nil => exact .refl
  | cons n ns ih =>
    have tail := ih (fun ⦃k⦄ used => compatible (List.mem_cons_of_mem _ used))
    have step : preserves (plan false ns ++ finish)
        (witness n :: (plan false ns ++ finish)) poll read := by
      apply (insert_iff _).mpr
      intro a b prior confirmed
      obtain ⟨q,_,yes⟩ := List.exists_of_findSome?_eq_some prior
      exact compatible List.mem_cons_self yes confirmed
    exact (step.trans (tail.front [witness n])).front [ordered n,interleaved n,diagnose (n / 32)]

theorem with_witnesses (start finish : List Query) (first last : Nat)
    (compatible : ∀ ⦃n⦄, n ∈ allowances first last → ∀ ⦃q a b⦄,
      poll q = some a → poll (witness n) = some b → read a = read b) :
    preserves (schedule false start finish first last) (schedule true start finish first last)
      poll read := by
  rw [schedule,schedule,List.append_assoc,List.append_assoc]
  exact (insert_witnesses _ _ compatible).front _

end Rounds
end Mettapedia.Machines.DecisionOrder
