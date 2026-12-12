module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePositions
/-! # Atomic publication of addressed edits

A proper port of an ordered constructor can be replaced, not silently deleted.
Insertion and erasure of an occurrence are root operations. Checking and
staging do not publish partial results, even on a late permission failure. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
namespace Publication
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

abbrev Address (O : Type*) := O × Path

structure Store (O : Type*) where
  live : Finset O
  label : O → Tree

variable {O : Type*} [DecidableEq O]
def Store.read (s : Store O) (a : Address O) :=
  if a.1 ∈ s.live then part? (s.label a.1) a.2 else none

inductive Write (O : Type*) where
  | erase (o : O)
  | insert (o : O) (t : Tree)
  | put (a : Address O) (t : Tree)

def Write.address : Write O → Address O
  | .erase o | .insert o _ => (o,[])
  | .put a _ => a

def separated (a b : Address O) : Bool :=
  a.1 != b.1 || (!(a.2.isPrefixOf b.2) && !(b.2.isPrefixOf a.2))

def apply? (s : Store O) : Write O → Option (Store O)
  | .erase o => if o ∈ s.live then some {s with live := s.live.erase o} else none
  | .insert o t => if o ∈ s.live then none else
      some ⟨insert o s.live,Function.update s.label o t⟩
  | .put (o,p) t => if o ∈ s.live then
      (replace? (s.label o) p t).map fun v => {s with label := Function.update s.label o v}
    else none

inductive One (s : Store O) : Write O → Store O → Prop where
  | erase : o ∈ s.live → One s (.erase o) {s with live := s.live.erase o}
  | insert : o ∉ s.live → One s (.insert o t) ⟨insert o s.live,Function.update s.label o t⟩
  | put : o ∈ s.live → Edit (s.label o) p t v →
      One s (.put (o,p) t) {s with label := Function.update s.label o v}

theorem one_exact (s u : Store O) (e : Write O) : apply? s e = some u ↔ One s e u := by
  constructor
  · intro h
    cases e with
    | erase o =>
      simp only [apply?] at h
      split at h
      · cases h; exact .erase ‹_›
      · contradiction
    | insert o t =>
      simp only [apply?] at h
      split at h
      · contradiction
      · cases h; exact .insert ‹_›
    | put a t =>
      rcases a with ⟨o,p⟩
      by_cases mem : o ∈ s.live
      · cases v : replace? (s.label o) p t with
        | none => simp [apply?,mem,v] at h
        | some v' => simp [apply?,mem,v] at h; subst u; exact .put mem ((replace_exact ..).mp v)
      · simp [apply?,mem] at h
  · intro h; cases h with
    | erase mem => simp [apply?,mem]
    | insert fresh => simp [apply?,fresh]
    | put mem edit => simp [apply?,mem,(replace_exact ..).mpr edit]

def stage (can : Write O → Bool) : Store O → List (Write O) → Option (Store O)
  | s,[] => some s
  | s,e::es => if can e then (apply? s e).bind (stage can · es) else none

inductive Batch (can : Write O → Bool) : Store O → List (Write O) → Store O → Prop where
  | nil : Batch can s [] s
  | cons : can e = true → One s e v → Batch can v es u → Batch can s (e::es) u

theorem batch_exact (can : Write O → Bool) (s u : Store O) (es : List (Write O)) :
    stage can s es = some u ↔ Batch can s es u := by
  induction es generalizing s with
  | nil => simp only [stage,Option.some.injEq]; exact ⟨fun h => h ▸ .nil,fun h => by cases h; rfl⟩
  | cons e es ih =>
    constructor
    · intro h
      cases ok : can e <;> cases step : apply? s e <;> simp [stage,ok,step] at h
      exact .cons ok ((one_exact ..).mp step) ((ih _).mp h)
    · intro h; cases h with
      | cons ok step rest => simp [stage,ok,(one_exact ..).mpr step,(ih _).mpr rest]

/-- An unsuccessful entire batch leaves the entry state, including labels
and identities; it does not compensate by reinserting an erased value. -/
theorem late_veto (can : Write O → Bool) (s : Store O) (pre post_ : List (Write O))
    (v : Write O) (no : can v = false) : stage can s (pre ++ v :: post_) = none := by
  induction pre generalizing s with
  | nil => simp [stage,no]
  | cons x xs ih =>
    simp only [List.cons_append,stage]; split
    · cases apply? s x <;> simp [ih]
    · rfl

theorem aside {t u v : Tree} {p q : Path} (apart : Apart p q) (e : Edit t p u v) :
    part? v q = part? t q := by
  induction apart generalizing t v with
  | branch ne =>
    cases e with
    | child get step => simp [part?,List.getElem?_set_ne ne]
  | underPart i _ ih =>
    cases e with
    | child get step =>
      simp only [part?,get,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose,Option.bind_some]
      exact ih step

theorem apart_of_separate (p q : Path) (h : p.isPrefixOf q = false ∧ q.isPrefixOf p = false) : Apart p q := by
  induction p generalizing q with
  | nil => simp at h
  | cons i p ih =>
    cases q with
    | nil => simp at h
    | cons j q =>
      by_cases same : i = j
      · subst j; exact .underPart _ (ih _ (by simpa [List.isPrefixOf] using h))
      · exact .branch same

/-- Stable *value reads* outside a write. A test for no matches is not a
list of positive value reads and needs its own domain or revalidation. -/
theorem read_one {s u : Store O} {e : Write O} (h : One s e u) (b : Address O)
    (away : separated e.address b = true) : u.read b = s.read b := by
  rcases b with ⟨k,q⟩
  cases h with
  | @erase o mem =>
    have ne : k ≠ o := by intro eq; subst k; simp [separated,Write.address] at away
    simp [Store.read,Finset.mem_erase,ne]
  | @insert o t fresh =>
    have ne : k ≠ o := by intro eq; subst k; simp [separated,Write.address] at away
    simp [Store.read,ne,Function.update_of_ne]
  | @put o p t v mem edit =>
    by_cases ne : k = o
    · subst k
      have hp := apart_of_separate p q (by simpa [separated,Write.address] using away)
      simp [Store.read,mem,aside hp edit]
    · simp [Store.read,Function.update_of_ne ne]

theorem read_batch {s u : Store O} {es : List (Write O)} {can} (h : Batch can s es u)
    (a : Address O) (outside : ∀ e ∈ es, separated e.address a = true) : u.read a = s.read a := by
  induction h with
  | nil => rfl
  | cons _ e _ ih =>
    exact (ih (fun _ hm => outside _ (.tail _ hm))).trans (read_one e a (outside _ (.head _)))

end Publication
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
