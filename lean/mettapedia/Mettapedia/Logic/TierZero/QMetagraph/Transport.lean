module

public import Mettapedia.Logic.TierZero.QMetagraph.Block
public import Mettapedia.Logic.TierZero.QDag.Schedule
public import Mettapedia.Logic.TierZero.QDag.Storage

/-!
# Transport choices that syntax alone leaves open

A binding signature gives the sorts and binders. A transport contract adds
the permitted uses of a result, the observation that any sharing must
respect, and which invocations are ordered. An access pattern for storage
can forget more than a use policy. An example below shows exactly why a
receiver cannot recover the policy from last-use bits alone.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph

open Mettapedia.OSLF.Binding (Signature)
open QDag

inductive Grade where
  | linear | affine | reusable
  deriving DecidableEq

inductive Use where
  | inspect | copy | consume | discard
  deriving DecidableEq

/-- An inspection reads an observation only. Copy issues another owned
use. This describes one lifetime, after which a slot may be reassigned. -/
inductive Legal (g : Grade) : List Use → Prop
  | consume : Legal g [.consume]
  | discard (mayDrop : g ≠ .linear) : Legal g [.discard]
  | inspect {us} (tail : Legal g us) : Legal g (.inspect :: us)
  | copy {us} (mayCopy : g = .reusable) (tail : Legal g us) : Legal g (.copy :: us)

def permits (g : Grade) : List Use → Bool
  | [] => false
  | .consume :: us => us.isEmpty
  | .discard :: us => decide (g ≠ .linear) && us.isEmpty
  | .inspect :: us => permits g us
  | .copy :: us => decide (g = .reusable) && permits g us

theorem permits_iff {g : Grade} {us : List Use} : permits g us = true ↔ Legal g us := by
  constructor
  · induction us with
    | nil => simp [permits]
    | cons u us ih =>
      cases u with
      | consume => simp [permits] ; rintro rfl; exact .consume
      | discard => simp [permits] ; rintro h rfl; exact .discard h
      | inspect => exact fun h => .inspect (ih h)
      | copy =>
        simp only [permits, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => .copy h.1 (ih h.2)
  · intro h
    induction h with
    | consume => rfl
    | discard h => simp [permits,h]
    | inspect _ ih => exact ih
    | copy h _ ih => subst g; simp [permits,ih]

theorem Legal.count {g : Grade} {us : List Use} (h : Legal g us) :
    (g = .linear → us.count .consume = 1 ∧ us.count .discard = 0) ∧
    (g ≠ .reusable → us.count .copy = 0) := by
  induction h with
  | consume => simp
  | discard h => simp [h]
  | inspect _ ih => simpa [List.count_cons] using ih
  | copy eq _ ih => simp [eq]

/-- At the storage layer both inspection and copying leave the slot
occupied. Discarding and consuming both remove it. -/
def access (i : Nat) : Use → Access
  | .inspect | .copy => .keep i
  | .consume | .discard => .take i

theorem same_storage :
    [Use.inspect,.consume].map (access 0) = [Use.copy,.consume].map (access 0) ∧
    Legal .linear [.inspect,.consume] ∧ ¬ Legal .linear [.copy,.consume] := by
  refine ⟨rfl,.inspect .consume,?_⟩
  rw [← permits_iff]
  decide

/-- The physical reads all see the same value and retire the slot exactly
once. The instruction using each value is still responsible for respecting
the declared access. -/
theorem Legal.fetch {S α : Type} [DecidableEq S] (m : Store S α) (s : S) (i : Nat)
    {x : α} (live : Bank.lookup (m.bank s) i = some x)
    {g : Grade} {us : List Use} (h : Legal g us) :
    m.fetch (us.map fun u => (s,access i u)) =
      some (List.replicate us.length x, m.setBank s (Bank.release (m.bank s) i)) := by
  induction h with
  | consume | discard => simp [Store.fetch,Store.read,access,live]
  | inspect _ ih | copy _ _ ih =>
    simp only [List.map_cons, Store.fetch]
    have keep : m.read (s,.keep i) = some (x,m) := by simp [Store.read,live]
    change ((m.read (s, .keep i)).bind _) = _
    rw [keep]
    simp [ih,List.replicate_succ]

/-- The observation type is chosen by the language. For example, a name,
an occurrence identity or a quotient by an equivalence can be observable. -/
structure Contract (S : Signature) where
  Payload : S.Srt → Type
  Seen : S.Srt → Type
  observe : ∀ {s}, Payload s → Seen s
  grade : S.Srt → Grade
  ordered : ∀ {s}, S.Op s → Bool

namespace Contract

variable {S : Signature} (c : Contract S) {s : S.Srt}

/-- Two representations can be identified for every observer that factors
through the public view precisely when those views agree. -/
theorem interchangeable (x y : c.Payload s) :
    c.observe x = c.observe y ↔
      ∀ test : c.Seen s → Bool, test (c.observe x) = test (c.observe y) := by
  constructor
  · intro eq test; rw [eq]
  · classical
    intro all
    simpa using all (fun v => decide (c.observe x = v))

/-- If every client respects a proposed quotient, so must the declared
observation. Conversely this one test suffices for all clients. -/
theorem quotient_safe (r : c.Payload s → c.Payload s → Prop) :
    (∀ x y, r x y → c.observe x = c.observe y) ↔
      ∀ test : c.Seen s → Bool, ∀ x y, r x y → test (c.observe x) = test (c.observe y) := by
  exact ⟨fun h t x y xy => congrArg t (h x y xy),
    fun h x y xy => (c.interchangeable x y).mpr fun t => h t x y xy⟩

/-- An ordered invocation remains a scheduling barrier. Only the pure
branch exposes an immutable, independently schedulable definition. -/
def event {K W A : Type} (op : S.Op s) (pureOp : Schedule.Let K W A)
    (perform : Schedule.World K W A → Option (Schedule.World K W A)) :
    Schedule.Event K W A :=
  if c.ordered op then .barrier perform else .bind pureOp

theorem pure_exchange {K W A : Type} [DecidableEq K] {t : S.Srt}
    (l : S.Op s) (r : S.Op t) (h : c.ordered l = false) (k : c.ordered r = false)
    (a b : Schedule.Let K W A) (ha hb)
    (safe : Schedule.Independent a b) (w : Schedule.World K W A) (tail) :
    Schedule.run w (c.event l a ha :: c.event r b hb :: tail) =
      Schedule.run w (c.event r b hb :: c.event l a ha :: tail) := by
  simpa [event,h,k] using Schedule.exchange w safe tail

/-- Only a consuming or copying instruction issues the payload to a
client. An inspection issues its public observation. A discard issues
nothing, although the physical slot was read. -/
def expose (use : Use) (x : c.Payload s) : Option (c.Seen s ⊕ c.Payload s) :=
  match use with
  | .inspect => some (.inl (c.observe x))
  | .copy | .consume => some (.inr x)
  | .discard => none

def issue (us : List Use) (x : c.Payload s) :=
  us.filterMap fun u => c.expose u x

def owned (zs : List (c.Seen s ⊕ c.Payload s)) : List (c.Payload s) :=
  zs.filterMap Sum.getRight?

theorem linear_issue (x : c.Payload s) {us : List Use}
    (linear : c.grade s = .linear) (ok : Legal (c.grade s) us) :
    c.owned (c.issue us x) = [x] := by
  rw [linear] at ok
  induction us with
  | nil => cases ok
  | cons u us ih =>
    cases ok with
    | consume => rfl
    | discard h => exact (h rfl).elim
    | inspect h => exact ih h
    | copy h => contradiction

theorem affine_issue (x : c.Payload s) {us : List Use}
    (once : c.grade s ≠ .reusable) (ok : Legal (c.grade s) us) :
    (c.owned (c.issue us x)).length ≤ 1 := by
  induction us with
  | nil => cases ok
  | cons u us ih =>
    cases ok with
    | consume => exact Nat.le_refl 1
    | discard => exact Nat.zero_le _
    | inspect h => exact ih h
    | copy h => exact (once h).elim

/-- This receiver loads one lifetime from a bank. It checks the use
policy before passing any observations to a client. -/
def receive (s : S.Srt) (m : Store Unit (c.Payload s)) (slot : Nat) (us : List Use) :
    Option (List (c.Seen s ⊕ c.Payload s) × Store Unit (c.Payload s)) :=
  if permits (c.grade s) us then do
    let (xs,n) ← m.fetch (us.map fun u => ((),access slot u))
    return ((us.zipWith c.expose xs).filterMap (fun x => x),n)
  else none

theorem receive_exact (m : Store Unit (c.Payload s)) (i : Nat) (us : List Use)
    (x : c.Payload s) (live : Bank.lookup (m.bank ()) i = some x) :
    c.receive s m i us =
      if permits (c.grade s) us then
        some (c.issue us x, m.setBank () (Bank.release (m.bank ()) i)) else none := by
  have pairing : (us.zipWith c.expose (List.replicate us.length x)).filterMap (fun x => x) =
      c.issue us x := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      simp only [List.length_cons, List.replicate_succ,List.zipWith_cons_cons,
        List.filterMap_cons]
      cases h : c.expose u x <;> simp [h,ih,issue]
  unfold receive
  split
  · rename_i h
    rw [(permits_iff.mp h).fetch m () i live]
    simp [pairing]
  · rfl

theorem receive_linear (m : Store Unit (c.Payload s)) (i : Nat) (us : List Use)
    (x : c.Payload s) (live : Bank.lookup (m.bank ()) i = some x)
    (linear : c.grade s = .linear) {ys n}
    (ok : c.receive s m i us = some (ys,n)) :
    c.owned ys = [x] ∧ Bank.lookup (n.bank ()) i = none := by
  rw [c.receive_exact m i us x live] at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨c.linear_issue x linear (permits_iff.mp h),
      by simp [Store.setBank,Bank.released]⟩
  · contradiction

end Contract

/-- Every permitted schedule retains all ordered effects with multiplicity
and in their original order. -/
def barriers {K W A : Type} (es : List (Schedule.Event K W A)) :=
  es.filterMap fun
    | .barrier f => some f
    | .bind _ => none

theorem barriers_preserved {K W A : Type} {xs ys : List (Schedule.Event K W A)}
    (p : Schedule.Reorder xs ys) : barriers xs = barriers ys := by
  induction p with
  | refl => rfl
  | swap => rfl
  | under e _ ih => cases e <;> simp [barriers] at * <;> assumption
  | trans _ _ left right => exact left.trans right

end Mettapedia.Logic.TierZero.QMetagraph
