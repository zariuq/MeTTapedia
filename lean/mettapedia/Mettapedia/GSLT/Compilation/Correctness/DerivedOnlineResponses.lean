module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineContinuation
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixLocal

/-!
# Computing challenges and answers

A finite table of allowed pairs determines all next challenges.
One candidate pair yields at most one possible receiving block,
regardless of the number of earlier ways to produce its prefix.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

abbrev allows (t : Table A B) : RelationAt A B := fun p q => (p,q) ∈ t

local instance : DecidableEq Event := eventEq

/-- Get the next authentic firing, first checking all input positions
already consumed. -/
def following : List Event → List (Firing A) → Option (Firing A)
  | [],es => es.head?
  | _::_,[] => none
  | x::xs,e::es => if x = e.val then following xs es else none

theorem following_iff (xs : List Event) (es : List (Firing A)) (e : Firing A) :
    following xs es = some e ↔ xs ++ [e.val] <+: es.map Subtype.val := by
  induction xs generalizing es with
  | nil =>
    cases es with
    | nil => simp [following]
    | cons h es =>
      change some h = some e ↔ e.val :: [] <+: h.val :: es.map Subtype.val
      rw [Option.some.injEq,List.cons_prefix_cons]
      simp [Subtype.ext_iff,eq_comm]
  | cons x xs ih =>
    cases es with
    | nil => simp [following]
    | cons a es =>
      rw [following,List.cons_append,List.map_cons,List.cons_prefix_cons]
      split
      · rename_i h; simp only [h,ih,true_and]
      · rename_i h; simp only [h,reduceCtorEq,false_and]

def challenges (t : Table A B) (xs : List Event) :=
  t.filterMap fun z => following xs (authentic z.1.block.val)

theorem challenges_iff (t : Table A B) (xs : List Event) (e : Firing A) :
    e ∈ challenges t xs ↔ Demand (allows t) (xs ++ [e.val]) := by
  simp only [challenges,List.mem_filterMap,Prod.exists,following_iff]
  rfl

/-- Once a prefix has been emitted, the remaining block of a proposed
successor is uniquely determined. Check that very block. -/
def continueAt (f : State A → State B) (xs ys : List Event) (e : Firing A)
    (pair : History A × History B) : Option (Output f e) := do
  guard (word pair.1.block.val = xs ++ [e.val])
  let b ← blockAt (f e.val.start) (f e.val.finish) ((authentic pair.2.block.val).drop ys.length)
  guard (word pair.2.block.val = ys ++ word b.val)
  return b

theorem continueAt_iff (f : State A → State B) (xs ys : List Event) (e : Firing A)
    (p : History A) (q : History B) (b : Output f e) :
    continueAt f xs ys e (p,q) = some b ↔
      word p.block.val = xs ++ [e.val] ∧ word q.block.val = ys ++ word b.val := by
  constructor
  · intro step
    simp only [continueAt,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at step
    obtain ⟨_,first,b,_,_,last,rfl⟩ := step
    constructor
    · by_contra no
      simp [no] at first
    · by_contra no
      simp [no] at last
  · rintro ⟨sourceEq,outputEq⟩
    have rd := (block_iff ((authentic q.block.val).drop ys.length) b).mpr (by
      rw [List.map_drop]
      change _ = (word q.block.val).drop ys.length
      rw [outputEq,List.drop_left])
    simp [continueAt,sourceEq,rd,outputEq]

def responses (t : Table A B) (f : State A → State B)
    (xs ys : List Event) (e : Firing A) :=
  t.filterMap (continueAt f xs ys e)

theorem responses_iff (t : Table A B) (f : State A → State B) (xs ys : List Event)
    (e : Firing A) (b : Output f e) :
    b ∈ responses t f xs ys e ↔ At (allows t) (xs ++ [e.val]) (ys ++ word b.val) := by
  simp only [responses,List.mem_filterMap,Prod.exists,continueAt_iff]
  rfl

theorem response_unique (f : State A → State B) (ys : List Event)
    (e : Firing A) (b d : Output f e)
    (same : ys ++ word b.val = ys ++ word d.val) : b = d :=
  Subtype.ext (Live.injective _ _ (List.append_cancel_left same))

def ready (t w : Table A B) (f : State A → State B) (xs ys : List Event) :=
  (challenges t xs).all fun e => !(responses w f xs ys e).isEmpty

theorem ready_iff (t w : Table A B) (f : State A → State B) (xs ys : List Event) :
    ready t w f xs ys = true ↔ Ready (allows t) (allows w) f xs ys := by
  rw [ready,List.all_eq_true]
  have exists_iff {α : Type} (l : List α) : l ≠ [] ↔ ∃ x, x ∈ l := by
    cases l <;> simp
  simp only [challenges_iff,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    exists_iff,responses_iff,Ready]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
