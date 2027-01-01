module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Projection

/-!
# First matching reply on a finite prefix

The producer may keep running after an output pattern succeeds. A first
answer reads just the visible replies through the earliest successful
match. An empty answer requires the producer to finish and every reply
to fail the match.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Projection

universe u v
variable {Q : Type u} {V : Type v}

private theorem append_head (o : Order) (ρ : Replies Q V) (a : Option V)
    (rest : Search V) (x : V) :
    (∃ r, Search.append ((emit a).eval o ρ) rest r ∧ r.visible.head? = some x) ↔
      ∃ r, rest r ∧ (a.toList ++ r.visible).head? = some x := by
  have step : (emit a).eval o ρ = Search.start (Search.exactList a.toList) := by
    cases a <;> rfl
  rw [step]
  constructor
  · rintro ⟨xs | xs,run,hit⟩
    · rcases run with pause | ⟨ys,zs,done,tail,rfl⟩
      · obtain rfl : xs = [] := by simpa [Search.start,Search.exactList] using pause
        cases hit
      · obtain rfl : ys = a.toList := by simpa [Search.start,Search.exactList] using done
        exact ⟨.more zs,tail,hit⟩
    · obtain ⟨ys,zs,done,tail,rfl⟩ := run
      obtain rfl : ys = a.toList := by simpa [Search.start,Search.exactList] using done
      exact ⟨.done zs,tail,hit⟩
  · rintro ⟨xs | xs,tail,hit⟩
    · exact ⟨.more (a.toList ++ xs),Or.inr ⟨_,_,Or.inr rfl,tail,rfl⟩,hit⟩
    · exact ⟨.done (a.toList ++ xs),⟨_,_,Or.inr rfl,tail,rfl⟩,hit⟩

private theorem series_head (o : Order) (ρ : Replies Q V) (select : V → Option V)
    (tail : Report V) (quiet : tail.visible = []) (xs : List V) (x : V) :
    (∃ r, Search.series (fun a => (emit (select a)).eval o ρ) (· = tail) xs r ∧
      r.visible.head? = some x) ↔ (xs.filterMap select).head? = some x := by
  induction xs with
  | nil => simp [Search.series,quiet]
  | cons a xs ih =>
    rw [Search.series,append_head]
    cases h : select a with
    | none => simpa [h] using ih
    | some y =>
      have active : ∃ r, Search.series (fun a => (emit (select a)).eval o ρ) (· = tail) xs r := by
        cases xs with
        | nil => exact ⟨tail,rfl⟩
        | cons b bs => exact ⟨.more [],Or.inl (Code.stoppable ..)⟩
      simp [h,exists_and_right,active]

variable (P : Equations Q V) (o : Order) (p : Projection Q V)

/-- The first success may follow any number of mismatches. The witness
on the right can be a proper prefix of a nonterminating computation. -/
theorem first_prefix (x : V) :
    Search.once ((extend P).runs o (.inr p)) (.done [x]) ↔
      ∃ r, P.runs o p.question r ∧ (r.visible.filterMap p.select).head? = some x := by
  have filtered (r : Report V) :
      (∃ s, Search.feed (fun a => (emit (p.select a)).eval o ((extend P).runs o)) r s ∧
        s.visible.head? = some x) ↔ (r.visible.filterMap p.select).head? = some x := by
    cases r with
    | more xs => exact series_head o _ _ (.more []) rfl xs x
    | done xs => exact series_head o _ _ (.done []) rfl xs x
  rw [Search.once_singleton,reports]
  constructor
  · rintro ⟨s,⟨r,h,step⟩,head⟩
    have hit := (filtered r).mp ⟨s,step,head⟩
    rcases h with rfl | raw
    · cases hit
    · exact ⟨r,raw,hit⟩
  · rintro ⟨r,raw,hit⟩
    obtain ⟨s,step,head⟩ := (filtered r).mpr hit
    exact ⟨s,⟨r,Or.inr raw,step⟩,head⟩

/-- The successful reply is present in the same report as every
earlier mismatch. This also records the input to the projection. -/
theorem first_match (x : V) :
    Search.once ((extend P).runs o (.inr p)) (.done [x]) ↔
      ∃ r, P.runs o p.question r ∧ ∃ before a after,
        r.visible = before ++ a :: after ∧
        (∀ v ∈ before, p.select v = none) ∧ p.select a = some x := by
  rw [first_prefix]
  constructor
  · rintro ⟨r,seen,head⟩
    obtain ⟨_,hit⟩ := List.head?_eq_some_iff.mp head
    obtain ⟨before,a,after,eq,miss,selected,_⟩ := List.filterMap_eq_cons_iff.mp hit
    exact ⟨r,seen,before,a,after,eq,miss,selected⟩
  · rintro ⟨r,seen,before,a,after,eq,miss,selected⟩
    exact ⟨r,seen,List.head?_eq_some_iff.mpr ⟨_,List.filterMap_eq_cons_iff.mpr
      ⟨before,a,after,eq,miss,selected,rfl⟩⟩⟩

/-- No prefix can justify a value outside the pattern's image. -/
theorem rejects (x : V) (miss : ∀ a, p.select a ≠ some x) :
    ¬ Search.once ((extend P).runs o (.inr p)) (.done [x]) := by
  intro h
  obtain ⟨_,_,_,a,_,_,_,hit⟩ := (first_match ..).mp h
  exact miss a hit

/-- Absence of a matching reply must account for the entire search. -/
theorem first_empty :
    Search.once ((extend P).runs o (.inr p)) (.done []) ↔
      ∃ xs, P.runs o p.question (.done xs) ∧ ∀ a ∈ xs, p.select a = none := by
  rw [Search.once_empty,done]
  simp only [eq_comm (a := ([] : List V)),List.filterMap_eq_nil_iff]

namespace Controls

open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

/-- The first reply misses the pattern. The second matches, and the
last branch calls itself forever. -/
def producer : Equations Bool Nat
  | false => .superpose (.quote 0) (.superpose (.quote 1) (.call true))
  | true => .call true

def keepOne : Projection Bool Nat := ⟨false, fun n => if n = 1 then some 7 else none⟩

private theorem loop (n : Nat) : run producer n true = .stop := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem never_done (xs : List Nat) : ¬producer.runs .written false (.done xs) := by
  intro done
  obtain ⟨n,h⟩ := (end_iff ..).mp done
  cases n with
  | zero => cases h
  | succ n =>
    change Producer.push 0 (Producer.push 1 (run producer n true).report) = _ at h
    rw [loop] at h
    cases h

theorem first_after_miss :
    Search.once ((extend producer).runs .written (.inr keepOne)) (.done [7]) ∧
    ¬ ∃ ys, (extend producer).runs .written (.inr keepOne) (.done ys) := by
  refine ⟨(first_prefix ..).mpr ⟨_,run_sound producer 1 false,rfl⟩,?_⟩
  rintro ⟨ys,h⟩
  obtain ⟨_,complete,_⟩ := (done ..).mp h
  exact never_done _ complete

/-- Cutting at the first raw answer would incorrectly return zero. -/
theorem premature_cut :
    Search.once (producer.runs .written false) (.done [0]) ∧
    ¬ Search.once ((extend producer).runs .written (.inr keepOne)) (.done [0]) := by
  refine ⟨(Search.once_singleton ..).mpr ⟨_,run_sound producer 1 false,rfl⟩,
    rejects _ _ _ _ ?_⟩
  intro a
  by_cases h : a = 1 <;> simp [keepOne,h]

/-- Even a pattern that rejects every reply cannot turn an unfinished
producer into an exhaustive failure. -/
theorem no_false_failure (p : Projection Bool Nat) (asked : p.question = false) :
    ¬ Search.once ((extend producer).runs .written (.inr p)) (.done []) := by
  rw [first_empty,asked]
  rintro ⟨_,complete,_⟩
  exact never_done _ complete

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.Projection
