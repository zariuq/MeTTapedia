module

public import Mettapedia.Machines.Places.ResolvedValues

/-!
# Resolution stamps through branch copies and rollback

The history is a proof device for the set of views that might still
have a cached value. A step may start at *any* of them. A restored
branch recovers its stamp. Neither issuer rolls back.

An activation installs any number of never exposed places before
publishing them. Its stamp can stay. A write to a previously visible
place receives a new stamp. Positions stand for logical identities
throughout the lifetime of the table, including their generation if
storage is recycled.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ResolvedValues

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

variable {H : Type}

structure Snapshot (H : Type) where
  view : View H
  stamp : Nat

structure History (H : Type) where
  seen : List (Snapshot H)
  next : Nat
  high : Nat

inductive Edit (H : Type) where
  | resume
  | activate (size : Nat) (values : Store H)
  | write (pos : Nat) (value : Term H)

def Edit.cost : Edit H → Nat
  | .write .. => 1
  | _ => 0

def Edit.count : Edit H → Nat
  | .activate size _ => size
  | _ => 0

def start (σ : Store H) (size : Nat) : History H :=
  ⟨[⟨⟨fun i => i < size,σ⟩,0⟩],1,size⟩

def enter (s : Snapshot H) (base size : Nat) (values : Store H) : Snapshot H :=
  let new := fun i => base ≤ i ∧ i < base + size
  ⟨⟨fun i => s.view.live i ∨ new i,
    fun i => if base ≤ i ∧ i < base + size then values (i-base) else s.view.store i⟩,s.stamp⟩

def issue (h : History H) (s : Snapshot H) : Edit H → Snapshot H
  | .resume => s
  | .activate n values => enter s h.high n values
  | .write x value =>
    ⟨⟨s.view.live,Function.update s.view.store x value⟩,h.next⟩

def add (h : History H) (s : Snapshot H) (e : Edit H) : History H :=
  ⟨issue h s e :: h.seen, h.next + e.cost, h.high + e.count⟩

structure Valid (h : History H) : Prop where
  bound : ∀ s ∈ h.seen, s.stamp < h.next
  scope : ∀ s ∈ h.seen, ∀ i, s.view.live i → i < h.high
  consistent : ∀ s ∈ h.seen, ∀ t ∈ h.seen, s.stamp = t.stamp → SameFree s.view t.view

theorem SameFree.symm {v w : View H} (h : SameFree v w) : SameFree w v :=
  fun i a b => (h i b a).symm

theorem start_valid (σ : Store H) (size : Nat) : Valid (start σ size) where
  bound := by simp [start]
  scope := by simp [start]
  consistent := by simp [start,SameFree]

variable {h : History H} {s t : Snapshot H}

theorem Valid.new_bound (ok : Valid h) (hs : s ∈ h.seen) (e : Edit H) :
    (issue h s e).stamp < h.next + e.cost := by
  have b := ok.bound _ hs
  cases e <;> simp [Edit.cost, issue, enter, b]

theorem Valid.new_scope (ok : Valid h) (hs : s ∈ h.seen) (e : Edit H)
    (i : Nat) (live : (issue h s e).view.live i) : i < h.high + e.count := by
  cases e with
  | resume | write => exact ok.scope _ hs i live
  | activate n init =>
    rcases live with before | made
    · exact lt_of_lt_of_le (ok.scope _ hs i before) (Nat.le_add_right ..)
    · exact made.2

theorem Valid.old_and_new (ok : Valid h) (hs : s ∈ h.seen) (ht : t ∈ h.seen)
    (e : Edit H) (same : (issue h s e).stamp = t.stamp) :
    SameFree (issue h s e).view t.view := by
  cases e with
  | resume => exact ok.consistent _ hs _ ht same
  | write =>
    exact absurd same.symm (Nat.ne_of_lt (ok.bound _ ht))
  | activate n values =>
    intro i hi hj
    have old := ok.scope _ ht i hj
    have live : s.view.live i := hi.elim id fun made => (Nat.not_le_of_lt old made.1).elim
    have away : ¬ (h.high ≤ i ∧ i < h.high + n) := fun far => Nat.not_le_of_lt old far.1
    simpa only [issue,enter,ite_eq_right away] using ok.consistent _ hs _ ht same i live hj

theorem Valid.add (ok : Valid h) (hs : s ∈ h.seen) (e : Edit H) :
    Valid (add h s e) where
  bound := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact ok.new_bound hs e
    · exact lt_of_lt_of_le (ok.bound _ old) (Nat.le_add_right ..)
  scope := by
    intro v hv i hi
    rcases List.mem_cons.mp hv with rfl | old
    · exact ok.new_scope hs e i hi
    · exact lt_of_lt_of_le (ok.scope _ old i hi) (Nat.le_add_right ..)
  consistent := by
    intro v hv w hw same
    rcases List.mem_cons.mp hv with rfl | a <;> rcases List.mem_cons.mp hw with rfl | b
    · exact fun _ _ _ => Iff.rfl
    · exact ok.old_and_new hs b e same
    · exact (ok.old_and_new hs a e same.symm).symm
    · exact ok.consistent _ a _ b same

/-- Different steps may choose the same predecessor, including after
work on other branches. -/
inductive Runs : History H → List (Edit H) → History H → Prop
  | nil (book : History H) : Runs book [] book
  | step {book last : History H} {parent : Snapshot H} {e : Edit H} {es : List (Edit H)} :
      parent ∈ book.seen → Runs (add book parent e) es last → Runs book (e :: es) last

variable {h' : History H} {es : List (Edit H)}

theorem Runs.valid (run : Runs h es h') (ok : Valid h) : Valid h' := by
  induction run with
  | nil => exact ok
  | step parent _ rest => exact rest (ok.add parent _)

/-- Exact issuance count, independent of the number of copies, fresh
parameters and restored views. -/
theorem Runs.issuance (run : Runs h es h') :
    h'.next = h.next + (es.map Edit.cost).sum ∧
    h'.high = h.high + (es.map Edit.count).sum := by
  induction run with
  | nil => simp
  | step _ _ ih => simpa [add,Nat.add_assoc] using ih

/-- A remembered normal value stays normal on a matching stamp,
irrespective of the number of further walks the caller would have made. -/
theorem Runs.hit {σ : Store H} {size : Nat} (run : Runs (start σ size) es h')
    (hs : s ∈ h'.seen) (ht : t ∈ h'.seen) (same : s.stamp = t.stamp)
    {v : Term H} (left : Visible s.view v) (right : Visible t.view v)
    (remembered : Fixed s.view.store v) (k : Nat) :
    expand t.view.store k v = v := by
  have ok := run.valid (start_valid _ _)
  have common := ok.consistent _ hs _ ht same
  exact (((reuse_iff ..).mpr common v left right).mp remembered).all k

end Mettapedia.Machines.Places.ResolvedValues
