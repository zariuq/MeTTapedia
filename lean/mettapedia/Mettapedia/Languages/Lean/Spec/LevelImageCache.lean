module

public import Mettapedia.Languages.Lean.Spec.LevelImages
public import Mettapedia.Machines.RevisionedQueryFacts

/-!
# Reusing a universe instance in a later walk

A term number and a parameter-map number have meaning in a particular
generation. A walk is free to use a retained row from this generation.
Between generations the decoding of the source and the actual parameter
dependencies matter. These are mathematical observations of the syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelImages

open Lean4Lean
open Mettapedia.Machines.RevisionedQueryFacts

/-- Substitution with an unchanged child preserves the original
presentation, including nonsimplified maxima. -/
theorem fix_level {ls : List VLevel} (u : VLevel)
    (fixed : ∀ i ∈ uses u, ls.getD i .zero = .param i) : update ls u = u := by
  induction u with
  | zero => rfl
  | param i => exact fixed i List.mem_cons_self
  | succ a ih => rw [update, ih fixed]
  | max a b ih jh | imax a b ih jh =>
    rw [uses, List.forall_mem_append] at fixed
    rw [update, ih fixed.1, jh fixed.2]
    simp

theorem untouched (e : Expr) {ls : List VLevel}
    (fixed : ∀ i ∈ slots e, ls.getD i .zero = .param i) :
    decorate (update ls) e = e := by
  have eq : decorate (update ls) e = decorate id e :=
    (exact_roots _ _ e).mpr fun u seen =>
      fix_level u (fun i used => fixed i (List.mem_flatMap.mpr ⟨u, seen, used⟩))
  rw [eq]
  clear eq fixed
  induction e <;> simp_all [decorate]

/-- A summary of the changed positions can have false positives.
No intersection with the summary licenses skipping the entire term. -/
theorem disjoint {Bit : Type} (mark : Nat → Bit) (mentions changes : Set Bit)
    (e : Expr) (ls : List VLevel)
    (term : ∀ i ∈ slots e, mark i ∈ mentions)
    (map : ∀ i ∈ slots e, ls.getD i .zero ≠ .param i → mark i ∈ changes)
    (apart : ∀ k ∈ mentions, k ∉ changes) :
    decorate (update ls) e = e := by
  apply untouched
  intro i seen
  by_contra changed
  exact apart _ (term i seen) (map i seen changed)

variable {Stamp Code MapId : Type}

structure Store (Stamp Code MapId : Type) where
  term : Stamp → Code → Expr
  levels : Stamp → MapId → List VLevel

abbrev Key (Code MapId : Type) := Code × MapId × Policy

namespace Store

variable (s : Store Stamp Code MapId)

def compute (epoch : Stamp) (key : Key Code MapId) : List Expr :=
  [decorate (key.2.2.act (s.levels epoch key.2.1)) (s.term epoch key.1)]

variable [DecidableEq Stamp] [DecidableEq Code] [DecidableEq MapId]

/-- No walk number is needed. A hit returns exactly the same raw syntax
and performs zero instance computations. -/
theorem later_walk (epoch : Stamp) (key : Key Code MapId)
    (cache : Cache Stamp (Key Code MapId) Expr) (good : Valid s.compute cache)
    (present : (lookup epoch key cache).isSome) :
    let answer := request s.compute ⟨epoch, key⟩ cache
    answer.facts = [decorate (key.2.2.act (s.levels epoch key.2.1)) (s.term epoch key.1)] ∧
      answer.computations = 0 :=
  ⟨request_exact s.compute _ cache good, hit_skips_computation s.compute _ cache present⟩

/-- The identifiers may all change. An entry still answers exactly
when every observed universe root has the new image. -/
theorem transfer_iff {old new : Stamp} {a b : Key Code MapId}
    {cache : Cache Stamp (Key Code MapId) Expr} (good : Valid s.compute cache)
    {facts : List Expr} (hit : lookup old a cache = some facts)
    (same : s.term old a.1 = s.term new b.1) :
    facts = s.compute new b ↔
      ∀ u ∈ roots (s.term new b.1), a.2.2.act (s.levels old a.2.1) u =
        b.2.2.act (s.levels new b.2.1) u := by
  rw [lookup_sound s.compute cache good old a hit]
  simp only [compute, same, List.cons.injEq, and_true, exact_roots]

theorem by_dependency {old new : Stamp} {a b : Key Code MapId}
    {cache : Cache Stamp (Key Code MapId) Expr} (good : Valid s.compute cache)
    {facts : List Expr} (hit : lookup old a cache = some facts)
    (subject : s.term old a.1 = s.term new b.1) (policy : a.2.2 = b.2.2)
    (args : ∀ i ∈ slots (s.term new b.1), (s.levels old a.2.1).getD i .zero =
      (s.levels new b.2.1).getD i .zero) :
    facts = s.compute new b := by
  rw [lookup_sound s.compute cache good old a hit]
  simp only [compute, subject, policy, reuse _ _ args]

end Store

/-- Reusing the same number for a new expression invalidates an
unguarded lookup even when the map and its mode stay the same. -/
theorem recycled_number :
    let store : Store Bool Nat Nat :=
      ⟨fun epoch _ => if epoch then .sort (.succ .zero) else .sort .zero, fun _ _ => []⟩
    let key : Key Nat Nat := (4, 3, .structural)
    let after := (request store.compute ⟨false, key⟩ []).cache
    lookup false key after ≠ some (store.compute true key) ∧
      lookup true key after = none := by decide

end Mettapedia.Languages.Lean.Spec.LevelImages
