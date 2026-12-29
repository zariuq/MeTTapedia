module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# Filtering the output ports before observing a search

A premise can insist on a particular answer pattern and export only
part of a matching reply. A failed match does not end a first-answer
search. The same producer serves ordinary calls, absence, collection
and first success. There is no new search instruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

universe u v
variable {Q : Type u} {V : Type v}

structure Projection (Q : Type u) (V : Type v) where
  question : Q
  select : V → Option V

namespace Projection

def emit {R : Type*} : Option V → Code R V
  | none => .empty
  | some x => .quote x

def code (p : Projection Q V) : Code (Q ⊕ Projection Q V) V :=
  .letE (.call (.inl p.question)) fun v => emit (p.select v)

def extend (P : Equations Q V) : Equations (Q ⊕ Projection Q V) V := P.link id code

@[simp] theorem preserved (P : Equations Q V) (o : Order) (q : Q) :
    (extend P).runs o (.inl q) = P.runs o q :=
  P.library_runs o id code q

/-- On a finished list the continuation emits exactly the matching
replies, with one occurrence at each successful input position. -/
theorem series {R : Type*} (o : Order) (ρ : Replies R V) (f : V → Option V)
    (xs ys : List V) :
    Search.series (fun x => (emit (f x)).eval o ρ) (Search.exactList []) xs (.done ys) ↔
      ys = xs.filterMap f := by
  induction xs generalizing ys with
  | nil => simp [Search.series,Search.exactList]
  | cons x xs ih =>
    simp only [Search.series, Search.append, ih, List.filterMap_cons]
    cases h : f x <;> simp [emit, Code.eval, Search.start, Search.exactList]

variable (P : Equations Q V) (o : Order) (p : Projection Q V)

theorem reports :
    (extend P).runs o (.inr p) = Search.bind (Search.start (P.runs o p.question))
      (fun x => (emit (p.select x)).eval o ((extend P).runs o)) := by
  rw [Equations.unfold_at (extend P) o (.inr p)]
  change Code.eval o ((extend P).runs o) ((code p).subst _) = _
  rw [Code.rename_eval,code,Code.eval,Code.eval]
  change Search.bind (Search.start ((extend P).runs o (.inl p.question))) _ = _
  rw [preserved]
  congr 1
  funext x
  cases p.select x <;> rfl

theorem done (ys : List V) :
    (extend P).runs o (.inr p) (.done ys) ↔
      ∃ xs, P.runs o p.question (.done xs) ∧ ys = xs.filterMap p.select := by
  rw [reports, Search.bind_done]
  apply exists_congr
  intro xs
  simp only [Search.start,reduceCtorEq, false_or, series]

theorem returns (out : Multiset V) :
    (extend P).Returns o (.inr p) out ↔
      ∃ raw, P.Returns o p.question raw ∧ out = raw.filterMap p.select := by
  constructor
  · rintro ⟨ys,h,rfl⟩
    obtain ⟨xs,g,rfl⟩ := (done P o p ys).mp h
    exact ⟨_,⟨xs,g,rfl⟩,rfl⟩
  · rintro ⟨_,⟨xs,h,rfl⟩,rfl⟩
    exact ⟨_,(done ..).mpr ⟨xs,h,rfl⟩,rfl⟩

theorem collect (k : Multiset V → Search V) (out : Multiset V) :
    Search.ends (Search.gather ((extend P).runs o (.inr p)) k) out ↔
      ∃ raw, P.Returns o p.question raw ∧ Search.ends (k (raw.filterMap p.select)) out := by
  rw [Bags.ends_gather]
  constructor
  · rintro ⟨b,h,g⟩
    obtain ⟨raw,e,rfl⟩ := (returns P o p b).mp h
    exact ⟨raw,e,g⟩
  · rintro ⟨raw,e,g⟩
    exact ⟨_,(returns ..).mpr ⟨raw,e,rfl⟩,g⟩

theorem first {xs ys : List V} (complete : P.runs .written p.question (.done xs)) :
    Search.once ((extend P).runs .written (.inr p)) (.done ys) ↔
      ys = (xs.filterMap p.select).take 1 :=
  Stream.first_when_done _ _ ((done ..).mpr ⟨_,complete,rfl⟩)

/-- Count even a many-to-one projection by counting the input
occurrences whose projected answer is the requested value. -/
theorem count [DecidableEq V] {raw : Multiset V}
    (complete : P.Returns o p.question raw) (v : V) :
    (extend P).Returns o (.inr p) (raw.filterMap p.select) ∧
    (raw.filterMap p.select).count v = (raw.filter fun x => p.select x = some v).card := by
  refine ⟨(returns ..).mpr ⟨raw,complete,rfl⟩,?_⟩
  clear complete
  induction raw using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    by_cases hit : p.select x = some v
    · simp [hit,ih]
    · cases e : p.select x with
      | none => simp [e,ih]
      | some y =>
        have ne : y ≠ v := by simpa [e] using hit
        simp [e,ih,ne,Ne.symm ne]

end Projection

end Mettapedia.GSLT.Compilation.AnswerSearch
