module

public import Mettapedia.GSLT.Compilation.MaximalCommitExecutions

/-! # The next publication after a physical firing prefix

Two executions may use different occurrence identities and leave different
demand and answer rows. At a fixed program and provider, the current object
row determines all their possible finite words of future committed rows.
This also decides when a particular physical prefix witnesses the end of a
maximal visible history.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.MaximalCommitExecutions
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation
open DemandCommitTraces.Occurrences (Observed)
variable {O : Type} [DecidableEq O] {R : Relations} {p : List Clause} {moves : List Nat}

private theorem last_row {x y : Expr} {w : List Expr} (path : DemandCommitTraces.RowPath R p moves x w y) :
    y = w.getLastD x := by
  induction path with
  | nil => rfl
  | cons edge _ ih => rw [List.getLastD_cons,← edge.2]; exact ih

theorem read_after_commits (moded : ∀ c ∈ p, Moded c) {s t : SState O} {b : Multiset Expr} {x : Expr} {w : List Expr}
    (reads : ReadsBag s b) (row : AtRow R p x b) (prefix_ : Observed R p moves s w t) :
    ∃ bag, ReadsBag t bag ∧ AtRow R p (w.getLastD x) bag := by
  obtain ⟨bag,word,read⟩ := DemandCommitTraces.Occurrences.read_observed moded reads row prefix_
  obtain ⟨_,path,atEnd⟩ := DemandCommitTraces.read_word row word
  exact ⟨bag,read,last_row path ▸ atEnd⟩

variable [Infinite O]

/-- All future finite words, including repeated destinations and the empty
word. Observation of the identities or cost of internal firings is finer. -/
theorem continuations_after_commits (moded : ∀ c ∈ p, Moded c) {s t : SState O} {b : Multiset Expr} {x : Expr} {w : List Expr}
    (reads : ReadsBag s b) (row : AtRow R p x b) (prefix_ : Observed R p moves s w t) (u : List Expr) :
    (∃ finish, Observed R p moves t u finish) ↔
      ∃ y, DemandCommitTraces.RowPath R p moves (w.getLastD x) u y := by
  obtain ⟨bag,view,atEnd⟩ := read_after_commits moded reads row prefix_
  constructor
  · rintro ⟨finish,observed⟩
    obtain ⟨_,word,_⟩ := DemandCommitTraces.Occurrences.read_observed moded view atEnd observed
    obtain ⟨y,path,_⟩ := DemandCommitTraces.read_word atEnd word
    exact ⟨y,path⟩
  · rintro ⟨y,path⟩
    obtain ⟨finish,_,observed,_,_⟩ := (DemandCommitTraces.Occurrences.trace_iff moded view atEnd u y).mp path
    exact ⟨finish,observed⟩

/-- Once a finite word has actually been observed, maximality can be tested
at the physical endpoint of that very observation. -/
theorem maximal_at_observed_end (moded : ∀ c ∈ p, Moded c) {s t : SState O} {b : Multiset Expr} {x : Expr}
    (reads : ReadsBag s b) (row : AtRow R p x b) {n : Nat} {w : Fin (n+1) → Expr} (first : w 0 = x)
    (prefix_ : Observed R p moves s (List.ofFn fun i : Fin n => w i.succ) t) :
    Physical R p moves s x (.finite n w) ↔ NoNext R p moves t := by
  obtain ⟨bag,read,atEnd⟩ := read_after_commits moded reads row prefix_
  constructor
  · rintro ⟨_,other,seen,terminal⟩
    obtain ⟨otherBag,otherRead,otherEnd⟩ := read_after_commits moded reads row seen
    exact (noNext_iff moded read atEnd).mpr ((noNext_iff moded otherRead otherEnd).mp terminal)
  · exact fun terminal => ⟨first,t,prefix_,terminal⟩

end Mettapedia.GSLT.Compilation.MaximalCommitExecutions
