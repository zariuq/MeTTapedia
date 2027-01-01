module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableLatent

/-!
# Reusing a negative scan of selected space rows

A negative scan says something about the rows it covered. Even in an
unchanged world, applying it to a new selection requires inclusion of
the new selection in the old one. This condition is also necessary
for a rule that must work for all stores. Exact keys give a corollary
for two-way reuse.

The algebra works over physical occurrences, including open rows.
Checking an extension only scans the appended rows when the prefix
and the interpretation of each selected row have been preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- `all` is also a safe widening when an index cannot track any
more keys. An open row may answer a query for any head. -/
inductive HeadFilter where
  | all
  | names (set : Finset String)

namespace HeadFilter

def allows : HeadFilter → String → Prop
  | .all, _ => True
  | .names set, name => name ∈ set

def accepts (f : HeadFilter) (a : Atom) : Prop :=
  ∀ name, Atoms.literalHead a = some name → f.allows name

def Includes (f g : HeadFilter) : Prop := ∀ n, g.allows n → f.allows n

theorem covers {f g : HeadFilter} (inc : f.Includes g) {a : Atom}
    (mem : g.accepts a) : f.accepts a :=
  fun n h => inc n (mem n h)

theorem posting {f : HeadFilter} {name : String} (ok : f.allows name)
    {a : Atom} (hit : (Bucket.data name).accepts a = true) : f.accepts a := by
  intro n eq
  simp [Bucket.accepts, eq] at hit
  exact hit.symm ▸ ok

theorem open_row (f : HeadFilter) (x : String) (xs : List Atom) :
    f.accepts (.expression (.var x :: xs)) := by
  simp [accepts, Atoms.literalHead, Atoms.applicationHead]

def Clear (f : HeadFilter) (p : List Atom) (safe : Atom → Prop) : Prop :=
  ∀ row ∈ p, f.accepts row → safe row

variable {f g : HeadFilter} {p a : List Atom} {safe : Atom → Prop}

theorem Clear.narrow (old : f.Clear p safe) (inc : f.Includes g) : g.Clear p safe :=
  fun r inP sel => old r inP (covers inc sel)

/-- A single named fact is a separating context for missing coverage. -/
theorem reuse_iff (f g : HeadFilter) :
    (∀ rows ok, f.Clear rows ok → g.Clear rows ok) ↔ f.Includes g := by
  constructor
  · intro reuse n member
    let row := Atom.expression [.symbol n, .symbol "payload"]
    have known : f.Clear [row] f.accepts := fun _ _ e => e
    have observed : g.accepts row := by
      intro k eq
      exact (Option.some.inj (show some n = some k from eq)) ▸ member
    exact reuse _ _ known row List.mem_cons_self observed n rfl
  · exact fun inc _ _ h => h.narrow inc

/-- Two requests may share a cache key if its equality is at least as
fine as equality of their extension on heads. -/
theorem key_iff {K : Type*} (key : HeadFilter → K) :
    (∀ x y, key x = key y → ∀ rows ok, x.Clear rows ok → y.Clear rows ok) ↔
    (∀ x y, key x = key y → ∀ h, x.allows h ↔ y.allows h) := by
  constructor
  · intro safe x y eq h
    exact ⟨(reuse_iff y x).mp (safe y x eq.symm) h, (reuse_iff x y).mp (safe x y eq) h⟩
  · intro exactKey x y eq
    exact (reuse_iff x y).mpr fun h => (exactKey x y eq h).mpr

theorem clear_append :
    f.Clear (p ++ a) safe ↔ f.Clear p safe ∧ f.Clear a safe := by
  simp only [Clear,List.forall_mem_append]

/-- Row classification can itself read live rules or data. The old
classification is usable only where it implies the new one. -/
theorem Clear.delta (old : f.Clear p safe) (inc : f.Includes g)
    {now : Atom → Prop}
    (same : ∀ r ∈ p, g.accepts r → safe r → now r) :
    g.Clear (p ++ a) now ↔ g.Clear a now :=
  clear_append.trans (and_iff_right fun r mem selected =>
    same r mem selected (old.narrow inc r mem selected))

/-- The scan is short circuiting. The price counts inspected
occurrences, including rows skipped by the head test. -/
def test (f : HeadFilter) (r : Atom) : Bool :=
  match f, Atoms.literalHead r with
  | .names set, some name => decide (name ∈ set)
  | _, _ => true

theorem test_iff (f : HeadFilter) (r : Atom) : f.test r = true ↔ f.accepts r := by
  cases f <;> cases eq : Atoms.literalHead r <;> simp [test,accepts,eq,allows]

def scan (f : HeadFilter) (ok : Atom → Bool) : List Atom → Bool × ℕ
  | [] => (true,0)
  | r :: rs =>
    if f.test r = true ∧ ok r = false then (false,1)
    else
      let further := scan f ok rs
      (further.1,further.2 + 1)

theorem scan_iff (f : HeadFilter) (ok : Atom → Bool) (p : List Atom) :
    (f.scan ok p).1 = true ↔ f.Clear p (fun r => ok r = true) := by
  induction p with
  | nil => simp [scan, Clear]
  | cons r rs ih =>
    rw [scan]
    split
    · next no =>
      simp only [Bool.false_eq_true, Clear, List.forall_mem_cons]
      exact iff_of_false id fun h => by simpa [no.2] using h.1 ((test_iff ..).mp no.1)
    · next go =>
      simp only [ih, Clear, List.forall_mem_cons]
      exact (and_iff_right fun h => Bool.eq_true_of_not_eq_false fun b => go ⟨(test_iff ..).mpr h,b⟩).symm

theorem work (f : HeadFilter) (ok : Atom → Bool) (p : List Atom) :
    (f.scan ok p).2 ≤ p.length ∧ ((f.scan ok p).1 = true → (f.scan ok p).2 = p.length) := by
  induction p with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons r rs ih =>
    rw [scan]
    split
    · exact ⟨by simp,by simp⟩
    · exact ⟨Nat.succ_le_succ ih.1,fun accepted => congrArg Nat.succ (ih.2 accepted)⟩

end HeadFilter
end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable
