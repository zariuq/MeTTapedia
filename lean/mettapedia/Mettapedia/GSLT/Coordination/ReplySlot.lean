module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Logic.Relation

/-!
# One publication right across changes to a shared question

One owner serializes the final publication for a given obligation. Workers
may begin in any order and finish after the question changes. A revision
identifies the question a worker saw. A separate right authorizes the
single publication. Replacing the question does not create another right.

We model the step that captures a revision separately from the step that
commits. A rejected reply stays pending. Cancellation, recomputation and
external effects after publication are outside the model.
-/

@[expose] public section

namespace Mettapedia.GSLT.Coordination.ReplySlot

/-- Two independent rules. A fresh reply is demanded at publication.
A spent right can either survive a correction or be restored. -/
structure Policy where
  check : Bool
  reissue : Bool

/-- The answer may include the identity of the worker that proposed it. -/
structure Entry (A : Type*) where
  answer : A
  readAt : ℕ
  committedAt : ℕ

structure Room (A : Type*) where
  current : ℕ
  changes : ℕ
  free : Bool
  waiting : Multiset A
  ready : Multiset (A × ℕ)
  journal : List (Entry A)

variable {A : Type*}

def begin (jobs : Multiset A) (changes : ℕ) : Room A :=
  ⟨0,changes,true,jobs,0,[]⟩

/-- A delayed completion uses exactly the version its worker read.
The publication test and the change to the right form a single step. -/
inductive Step (p : Policy) : Room A → Room A → Prop
  | start {n k t w r j a} :
    Step p ⟨n,k,t,a ::ₘ w,r,j⟩ ⟨n,k,t,w,(a,n) ::ₘ r,j⟩
  | revise {n k t w r j} :
    Step p ⟨n,k+1,t,w,r,j⟩ ⟨n+1,k,t || p.reissue,w,r,j⟩
  | publish {n k w r j a m} (current : p.check = true → m = n) :
    Step p ⟨n,k,true,w,(a,m) ::ₘ r,j⟩ ⟨n,k,false,w,r,⟨a,m,n⟩ :: j⟩

abbrev Run (p : Policy) := Relation.ReflTransGen (@Step A p)

variable {p : Policy} {x y : Room A}

theorem conserves_work (step : Step p x y) :
    x.waiting.card + x.ready.card + x.journal.length =
    y.waiting.card + y.ready.card + y.journal.length := by
  cases step <;> simp <;> omega

theorem revision_budget (run : Run p x y) :
    y.current + y.changes = x.current + x.changes := by
  induction run with
  | refl => rfl
  | tail _ step ih => cases step <;> simp_all; omega

def Fresh (s : Room A) : Prop := ∀ e ∈ s.journal, e.readAt = e.committedAt

/-- The record is fresh at its instant of commitment, even if a later
correction has made the recorded answer obsolete. -/
theorem freshness (checked : p.check = true) (run : Run p x y) (start : Fresh x) :
    Fresh y := by
  induction run with
  | refl => exact start
  | tail _ step ih =>
    cases step with
    | start | revise => exact ih
    | publish ok =>
      intro e he
      rcases List.mem_cons.mp he with h | h
      · subst e
        exact ok checked
      · exact ih e h

/-- A free right counts towards the same budget as a publication. -/
def rights (s : Room A) := s.journal.length + s.free.toNat

theorem one_budget (retain : p.reissue = false) (run : Run p x y) :
    rights y = rights x := by
  induction run with
  | refl => rfl
  | tail _ step ih =>
    rw [← ih]
    cases step <;> simp [rights, retain]

theorem single (retain : p.reissue = false) {jobs : Multiset A} {k : ℕ}
    (run : Run p (begin jobs k) y) : y.journal.length ≤ 1 := by
  have count := one_budget retain run
  simp [rights,begin] at count
  omega

/-- Without another revision, even a policy that reissues at each edit
can publish at most once. -/
theorem per_revision (run : Run p x y) (same : y.current = x.current) :
    rights y = rights x := by
  have grows {a b : Room A} (r : Run p a b) : a.current ≤ b.current := by
    induction r with
    | refl => exact le_rfl
    | tail _ step ih => cases step <;> simp_all; omega
  induction run with
  | refl => rfl
  | tail path step ih =>
    have := grows path
    cases step with
    | start => exact ih same
    | publish =>
      rw [← ih same]
      simp [rights]
    | revise => simp only at this same; omega

/-- A current reply at a free slot enables an actual publication. -/
theorem can_publish (n k : ℕ) (waiting : Multiset A) (ready : Multiset (A × ℕ))
    (journal : List (Entry A)) (a : A) (policy : Policy) :
    ∃ t, Step policy ⟨n,k,true,waiting,(a,n) ::ₘ ready,journal⟩ t ∧
        t.journal = ⟨a,n,n⟩ :: journal :=
  ⟨_, .publish (fun _ => rfl), rfl⟩

/-- Capture first, correct second, and only then return the proposal. -/
theorem late (unchecked : p.check = false) :
    ∃ z, Run p (begin ({true} : Multiset Bool) 1) z ∧ ¬ Fresh z := by
  refine ⟨_, ((Relation.ReflTransGen.single (.start (a := true) (w := 0))).tail
    .revise).tail (.publish (fun h => by simp [unchecked] at h)), ?_⟩
  simp [Fresh]

/-- Two correct answers for two successive revisions spend the same
original permission twice. Neither publication used a stale reply. -/
theorem twice (renew : p.reissue = true) :
    ∃ z, Run p (begin (true ::ₘ false ::ₘ 0) 1) z ∧ Fresh z ∧ z.journal.length = 2 := by
  let first : Room Bool := ⟨0,1,false,{false},0,[⟨true,0,0⟩]⟩
  have h : Run p (begin (true ::ₘ false ::ₘ 0) 1) first :=
    (Relation.ReflTransGen.single .start).tail (.publish (fun _ => rfl))
  have next : Run p (begin (true ::ₘ false ::ₘ 0) 1)
      ⟨1,0,true,{false},0,[⟨true,0,0⟩]⟩ := by
    have r := h.tail (Step.revise (n := 0) (k := 0) (t := false))
    simpa [renew] using r
  refine ⟨_, (next.tail (.start (w := 0))).tail (.publish (fun _ => rfl)), ?_, rfl⟩
  simp [Fresh]

/-- Both guards are necessary and sufficient for all job batches,
including those that contain two distinct competing decisions. -/
theorem safe_iff (policy : Policy) :
    (∀ (jobs : Multiset Bool) (k : ℕ) (z : Room Bool), Run policy (begin jobs k) z →
      Fresh z ∧ z.journal.length ≤ 1) ↔ policy.check = true ∧ policy.reissue = false := by
  constructor
  · intro safe
    constructor
    · by_contra h
      obtain ⟨z,run,bad⟩ := late (Bool.eq_false_iff.mpr h)
      exact bad (safe _ _ z run).1
    · by_contra h
      obtain ⟨z,run,_,cost⟩ := twice (p := policy) (by simpa using h)
      have := (safe _ _ z run).2
      omega
  · rintro ⟨check,retain⟩ jobs k z run
    exact ⟨freshness check run (by simp [Fresh,begin]),single retain run⟩

end Mettapedia.GSLT.Coordination.ReplySlot
