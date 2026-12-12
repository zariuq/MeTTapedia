module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph

/-! # The finite backward slice used by addressed HOL rewriting

Descending source order visits each row once. The result marks every root
and all ordered children of each marked row. Self and forward edges on the
submitted dependency cone refuse.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeReachable

abbrev Seen (a : Array Bool) (i : Nat) : Prop := a[i]?.getD false = true

def mark (bound : Nat) (a : Array Bool) : List Nat → Option (Array Bool)
  | [] => some a
  | i :: is => do
    guard (i < bound)
    mark bound (a.setIfInBounds i true) is

private theorem seen_set (a : Array Bool) {i : Nat} (valid : i < a.size) (j : Nat) :
    Seen (a.setIfInBounds i true) j ↔ Seen a j ∨ j = i := by
  by_cases eq : i = j
  · subst j; simp [Seen,Array.getElem?_setIfInBounds_self_of_lt valid]
  · simp [Seen,Array.getElem?_setIfInBounds_ne eq,Ne.symm eq]

private theorem mark_spec {bound : Nat} {a out : Array Bool} {ids : List Nat}
    (valid : bound ≤ a.size) (ok : mark bound a ids = some out) :
    out.size = a.size ∧ (∀ j ∈ ids, j < bound) ∧ (∀ j, Seen out j ↔ Seen a j ∨ j ∈ ids) := by
  induction ids generalizing a with
  | nil => cases ok; simp
  | cons i is ih =>
    obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
    have earlier : i < bound := by simpa [guard] using guarded
    obtain ⟨size,within,contains⟩ := ih (by simpa using valid) rest
    refine ⟨by simpa using size,by simpa using And.intro earlier within,?_⟩
    intro j
    rw [contains,seen_set _ (lt_of_lt_of_le earlier valid)]
    simp [or_assoc]

def scan (children : Nat → List Nat) : Nat → Array Bool → Option (Array Bool)
  | 0,a => some a
  | i+1,a => if a[i]?.getD false then do
      scan children i (← mark i a (children i))
    else scan children i a

private structure Scanned (children : Nat → List Nat) (n : Nat) (a b : Array Bool) : Prop where
  size : b.size = a.size
  retains : ∀ i, Seen a i → Seen b i
  higher : ∀ i, n ≤ i → (Seen b i ↔ Seen a i)
  closed : ∀ i, i < n → Seen b i → ∀ j ∈ children i, j < i ∧ Seen b j

private theorem scan_spec {a out : Array Bool} {children : Nat → List Nat} (n : Nat)
    (bound : n ≤ a.size) (ok : scan children n a = some out) : Scanned children n a out := by
  induction n generalizing a with
  | zero => cases ok; exact ⟨rfl,fun _ h => h,fun _ _ => Iff.rfl,by omega⟩
  | succ n ih =>
    by_cases active : Seen a n
    · have act : a[n]?.getD false = true := active
      simp only [scan,act,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨added,inserted,rest⟩ := ok
      obtain ⟨size,earlier,move⟩ := mark_spec (by omega) inserted
      have tail := ih (by omega) rest
      refine ⟨tail.size.trans size,fun i hi => tail.retains _ ((move i).mpr (.inl hi)),?_,?_⟩
      · intro i hi
        rw [tail.higher i (by omega),move]
        have absent : i ∉ children n := fun mem => by have := earlier i mem; omega
        simp [absent]
      · intro i hi seen j child
        by_cases last : i = n
        · subst i; exact ⟨earlier _ child,tail.retains _ ((move _).mpr (.inr child))⟩
        · exact tail.closed i (by omega) seen j child
    · have inactive : a[n]?.getD false = false := Bool.eq_false_iff.mpr active
      have tail := ih (a := a) (by omega) (by simpa [scan,inactive] using ok)
      refine ⟨tail.size,tail.retains,fun i hi => tail.higher i (by omega),?_⟩
      intro i hi seen j child
      by_cases last : i = n
      · subst i; exact False.elim (active ((tail.higher n (by omega)).mp seen))
      · exact tail.closed i (by omega) seen j child

def compute (count : Nat) (children : Nat → List Nat) (roots : List Nat) : Option (Array Bool) := do
  let seeds ← mark count (Array.replicate count false) roots
  scan children count seeds

theorem compute_spec {n : Nat} {children : Nat → List Nat} {roots : List Nat} {live : Array Bool}
    (ok : compute n children roots = some live) :
    live.size = n ∧ (∀ i ∈ roots, Seen live i) ∧
      ∀ i, Seen live i → ∀ j ∈ children i, j < i ∧ Seen live j := by
  obtain ⟨seeds,seed,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨size,_,marked⟩ := mark_spec (by simp) seed
  have scanned := scan_spec n (by simp [size]) rest
  have len : live.size = n := by simpa using scanned.size.trans size
  refine ⟨len,fun i hi => scanned.retains _ ((marked i).mpr (.inr hi)),?_⟩
  intro i seen
  have inBounds : i < n := by
    by_contra! no
    have outside := Array.getElem?_eq_none_iff.mpr (len.symm ▸ no : live.size ≤ i)
    simp [Seen,outside] at seen
  exact scanned.closed i inBounds seen

private theorem scan_least {a out : Array Bool} {children : Nat → List Nat} (n : Nat)
    (bound : n ≤ a.size) (ok : scan children n a = some out) (P : Nat → Prop)
    (within : ∀ i, Seen a i → P i) (closed : ∀ i, P i → ∀ j ∈ children i, P j) :
    ∀ i, Seen out i → P i := by
  induction n generalizing a with
  | zero => cases ok; exact within
  | succ n ih =>
    by_cases active : Seen a n
    · have act : a[n]?.getD false = true := active
      simp only [scan,act,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨mid,markOK,rest⟩ := ok
      obtain ⟨size,_,members⟩ := mark_spec (by omega) markOK
      apply ih (a := mid) (by omega) rest
      intro i included
      rcases (members _).mp included with earlier | child
      · exact within i earlier
      · exact closed n (within n active) i child
    · exact ih (a := a) (by omega)
        (by simpa [scan,Bool.eq_false_iff.mpr active] using ok) within

/-- The mask is the least set containing the roots which is closed under the
source's child relation. Unreferenced rows are excluded even when the bank
contains other well-formed subgraphs. -/
theorem compute_least {n : Nat} {children : Nat → List Nat} {roots : List Nat} {live : Array Bool}
    (ok : compute n children roots = some live) (P : Nat → Prop)
    (rootsIn : ∀ i ∈ roots, P i) (closed : ∀ i, P i → ∀ j ∈ children i, P j) :
    ∀ i, Seen live i → P i := by
  obtain ⟨seeds,seed,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨size,_,marked⟩ := mark_spec (by simp) seed
  apply scan_least n (by simp [size]) rest P _ closed
  intro i seen
  rcases (marked _).mp seen with empty | root
  · by_cases inside : i < n <;> simp [Seen,inside] at empty
  · exact rootsIn i root

private theorem mark_complete (bound : Nat) (a : Array Bool) (ids : List Nat)
    (earlier : ∀ i ∈ ids, i < bound) : ∃ out, mark bound a ids = some out := by
  induction ids generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons i rest ih =>
    obtain ⟨r,done⟩ := ih (a.setIfInBounds i true) (fun j hj => earlier j (by simp [hj]))
    exact ⟨r,by simpa [mark,guard,earlier i (by simp)] using done⟩

private theorem scan_complete (children : Nat → List Nat) (P : Nat → Prop)
    (closed : ∀ i, P i → ∀ j ∈ children i, j < i ∧ P j)
    (n : Nat) (a : Array Bool) (bound : n ≤ a.size) (inside : ∀ i, Seen a i → P i) :
    ∃ b, scan children n a = some b := by
  induction n generalizing a with
  | zero => exact ⟨a,rfl⟩
  | succ n ih =>
    by_cases active : Seen a n
    · have childrenIn := closed _ (inside _ active)
      obtain ⟨mid,made⟩ := mark_complete n a _ (fun j hj => (childrenIn j hj).1)
      obtain ⟨size,_,members⟩ := mark_spec (by omega) made
      obtain ⟨out,ran⟩ := ih mid (by omega) (fun i seen =>
        ((members i).mp seen).elim (inside i) (fun child => (childrenIn i child).2))
      exact ⟨out,by simpa [scan,show a[n]?.getD false = true from active,made] using ran⟩
    · obtain ⟨out,done⟩ := ih a (by omega) inside
      exact ⟨out,by simpa [scan,Bool.eq_false_iff.mpr active] using done⟩

/-- Exact domain of the descending checker, independent of the mask it
produces. Every source edge in the root-reachable part must point backwards. -/
theorem compute_accepts_iff (n : Nat) (children : Nat → List Nat) (roots : List Nat) :
    (compute n children roots).isSome = true ↔ ∃ P : Nat → Prop,
      (∀ i ∈ roots, i < n ∧ P i) ∧ (∀ i, P i → ∀ j ∈ children i, j < i ∧ P j) := by
  constructor
  · intro yes
    obtain ⟨live,ok⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨seeds,seed,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,bounded,_⟩ := mark_spec (by simp) seed
    obtain ⟨_,marked,closed⟩ := compute_spec ok
    exact ⟨Seen live,fun i hi => ⟨bounded i hi,marked i hi⟩,closed⟩
  · rintro ⟨P,valid,closed⟩
    obtain ⟨seeds,init⟩ := mark_complete n (Array.replicate n false) roots (fun i hi => (valid i hi).1)
    obtain ⟨size,_,members⟩ := mark_spec (by simp) init
    obtain ⟨out,ran⟩ := scan_complete children P closed n seeds (by simp [size]) (by
      intro i seen
      rcases (members _).mp seen with empty | root
      · by_cases inside : i < n <;> simp [Seen,inside] at empty
      · exact (valid _ root).2)
    exact Option.isSome_iff_exists.mpr ⟨out,Option.bind_eq_some_iff.mpr ⟨seeds,init,ran⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeReachable
