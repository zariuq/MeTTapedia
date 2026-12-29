module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Multiplicity
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Compiling the existing call-and-return semantics

A menu enumerates applicable *occurrences*. Two sites can have the
same body. A genuine local variable already travels in the request
context of a moded inference. This file concerns such requests, not
the separate infinitary rule quantifying over cofinitely many names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

open Hosting.Premises.CallReturn

universe u
variable {Q V T I : Type u}

/-- The single-answer reading, relative to a relation of available
answers. It has no search order, schedule or fuel parameter. -/
def holds (A : Answers Q V) : Clause Q V → V → Prop
  | .fail, _ => False
  | .give x, y => x = y
  | .alt a b, x => holds A a x ∨ holds A b x
  | .use q k, x => ∃ v, A q v ∧ holds A (k v) x
  | .absent .., _ | .one .., _ | .collect .., _ => False

def supported (D : Definition Q V) : Answers Q V :=
  fun q v => ∃ t, Derives D (D q) v t

theorem realizes (D : Definition Q V) (c : Clause Q V) (v : V)
    (h : holds (supported D) c v) : ∃ t, Derives D c v t := by
  induction c with
  | fail | absent | one | collect => cases h
  | give => cases h; exact ⟨_,.give⟩
  | alt _ _ a b =>
    rcases h with l | r
    · obtain ⟨_,d⟩ := a l
      exact ⟨_,.left d⟩
    · obtain ⟨_,d⟩ := b r
      exact ⟨_,.right d⟩
  | use q k ih =>
    obtain ⟨x,⟨_,first⟩,rest⟩ := h
    obtain ⟨_,last⟩ := ih x rest
    exact ⟨_,.via first last⟩

theorem supported_le {D : Definition Q V} {A : Answers Q V}
    (closed : ∀ q v, holds A (D q) v → A q v) : supported D ≤ A := by
  rintro q v ⟨_,d⟩
  apply closed
  generalize D q = c at d ⊢
  induction d with
  | give => rfl
  | left _ h => exact Or.inl h
  | right _ h => exact Or.inr h
  | via _ _ child next => exact ⟨_,closed _ _ child,next⟩
  | absent impossible => cases impossible
  | one observed =>
    obtain ⟨_,impossible,_⟩ := observed
    cases impossible
  | collect observed =>
    obtain ⟨_,impossible,_⟩ := observed
    cases impossible

namespace Calls

/-- Conditions can be evaluated by any decision procedure for the
declared test. No test is selected by the spelling of a rule. -/
def lower (tests : T → Prop) [DecidablePred tests] : Body Q V T → Clause Q V
  | .refuse => .fail
  | .yield v => .give v
  | .check t b => if tests t then lower tests b else .fail
  | .invoke q k => .use q fun v => lower tests (k v)
  | .fresh .. => .fail

theorem lower_positive (tests : T → Prop) [DecidablePred tests] (b : Body Q V T) :
    Positive (lower tests b) := by
  induction b with
  | refuse | fresh => exact .fail
  | yield => exact .give
  | check _ _ ih => rw [lower]; split; exact ih; exact .fail
  | invoke _ _ ih => exact .use ih

theorem lower_iff (tests : T → Prop) [DecidablePred tests]
    (b : Body Q V T) (A : Answers Q V) (v : V) :
    holds A (lower tests b) v ↔ (withoutFresh b).holdsIn tests A v := by
  induction b with
  | refuse | yield | fresh => rfl
  | check t b ih =>
    by_cases h : tests t <;> simp [lower,withoutFresh,Body.holdsIn,h,holds,ih]
  | invoke _ _ ih => simp only [lower,holds,withoutFresh,Body.holdsIn,ih]

/-- A row has an address even when its body agrees with another row.
Only applicability is supplied here. No assumption about finding the
answers of any premise occurs in this interface. -/
structure Menu (P : Program Q V T I) where
  rows : Q → List (I × Body Q V T)
  mem : ∀ q i b, (i,b) ∈ rows q ↔ P.entry q i b
  unique : ∀ q, ((rows q).map Prod.fst).Nodup
  finiteScope : P.opensNames = false

def alternatives (tests : T → Prop) [DecidablePred tests] :
    List (I × Body Q V T) → Clause Q V
  | [] => .fail
  | (_,body) :: tail => .alt (lower tests body) (alternatives tests tail)

theorem alternatives_iff (tests : T → Prop) [DecidablePred tests]
    (rows : List (I × Body Q V T)) (A : Answers Q V) (v : V) :
    holds A (alternatives tests rows) v ↔
      ∃ i b, (i,b) ∈ rows ∧ (withoutFresh b).holdsIn tests A v := by
  induction rows with
  | nil => simp [alternatives,holds]
  | cons row rest ih =>
    rcases row with ⟨i,b⟩
    rw [alternatives,holds,lower_iff,ih]
    constructor
    · rintro (hb | ⟨j,c,m,h⟩)
      · exact ⟨i,b,.head _,hb⟩
      · exact ⟨j,c,.tail _ m,h⟩
    · rintro ⟨j,c,m,h⟩
      rcases List.mem_cons.mp m with e | e
      · cases e; exact Or.inl h
      · exact Or.inr ⟨j,c,e,h⟩

namespace Menu
variable {P : Program Q V T I} [DecidablePred P.holds] (m : Menu P)

def clauses : Definition Q V := fun q => alternatives P.holds (m.rows q)

theorem positive (q : Q) : Positive (m.clauses q) := by
  unfold clauses
  induction m.rows q with
  | nil => exact .fail
  | cons row tail ih =>
    rcases row with ⟨i,b⟩
    exact .alt (lower_positive P.holds b) ih

theorem reading (A : Answers Q V) (q : Q) (v : V) :
    holds A (m.clauses q) v ↔ P.consequence A q v := by
  rw [clauses,alternatives_iff]
  simp only [m.mem,Program.consequence,Program.scopedBody,m.finiteScope,Bool.false_eq_true,↓reduceIte]
  rfl

/-- Forgetting occurrences recovers the independently specified
declarative least model, prior to any completion hypothesis. -/
theorem support_eq : supported m.clauses = P.leastModel := by
  apply le_antisymm
  · apply supported_le
    intro q v h
    rw [← P.consequence_leastModel]
    exact (m.reading _ q v).mp h
  · refine P.leastModel_le (answers := supported m.clauses) ?_
    intro q v h
    exact realizes _ _ _ ((m.reading _ q v).mpr h)

theorem completed {o : Order} {q : Q} {b : Multiset V}
    (h : Equations.Returns (compile m.clauses) o q b) (v : V) :
    v ∈ b ↔ ∃ trace, Evaluation P (.call q) v trace := by
  rw [answers_iff m.positive h]
  change supported m.clauses q v ↔ P.derivable q v
  rw [m.support_eq, P.leastModel_iff_derivable]

end Menu

end Calls

end Mettapedia.GSLT.Compilation.AnswerSearch
