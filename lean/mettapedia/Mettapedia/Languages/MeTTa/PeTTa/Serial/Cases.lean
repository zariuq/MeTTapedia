module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Selection

/-!
# Inversion for ordered cases on collected results

A successful pattern for one occurrence requires a singleton list.
A later arm can only run when every preceding pattern failed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (Cases matchValue selectCase)

variable {p : Program} {s t : State} {b bound : Subst}
  {e a x y pat body : Atom} {rows : Cases} {vs : List Atom} {head name : String}

def casesOn (e : Atom) (rows : Cases) :=
  form "case" [e, .expression (rows.map fun row => .expression [row.1, row.2])]

def singletonPattern (pat : Atom) := form "cons" [pat, .expression []]

theorem Gives.casesOn (run : Gives p s b (Serial.casesOn e rows) t a) :
    ∃ u v bound code, Gives p s b e u v ∧
      selectCase b v rows = some (bound, code) ∧ Gives p u bound code t a :=
  Gives.select run (Eval.read_cases_encoded rows)

theorem Gives.collectCases (run : Gives p s b (Serial.casesOn (form "collapse" [e]) rows) t a) :
    ∃ u vs bound code, Computes p s b e u vs ∧
      selectCase b (.expression vs) rows = some (bound, code) ∧ Gives p u bound code t a := by
  obtain ⟨mid, value, env, code, query, selected, response⟩ := run.casesOn
  obtain ⟨vs, rfl, answers⟩ := Computes.collect query
  exact ⟨mid, vs, env, code, answers, selected, response⟩

theorem select_cons {row : Atom × Atom}
    (selection : selectCase b x (row :: rows) = some (bound, body)) :
    (matchValue b row.1 x = some bound ∧ body = row.2) ∨
    (matchValue b row.1 x = none ∧ selectCase b x rows = some (bound, body)) := by
  rcases row with ⟨pat, chosen⟩
  rw [selectCase] at selection
  split at selection
  · cases selection
    exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨by assumption, selection⟩

theorem select_single {row : Atom × Atom}
    (selection : selectCase b x [row] = some (bound, body)) :
    matchValue b row.1 x = some bound ∧ body = row.2 :=
  (select_cons selection).resolve_right (fun rest => by cases rest.2)

theorem singleton_match (matched : matchValue b (singletonPattern pat) (.expression vs) = some bound) :
    ∃ value, vs = [value] ∧ matchValue b pat value = some bound := by
  cases vs with
  | nil => simp [singletonPattern, form, matchValue] at matched
  | cons value rest =>
    simp only [singletonPattern, form, matchValue] at matched
    cases first : matchValue b pat value with
    | none => simp [first] at matched
    | some env =>
      cases rest with
      | nil =>
        simp [first, matchValue.matchValues] at matched
        exact ⟨value, rfl, by rw [first, matched]⟩
      | cons => simp [first, matchValue.matchValues] at matched

theorem capture_form (plain : head ≠ "cons")
    (matched : matchValue b (form head [pat]) x = some bound) :
    ∃ a, x = form head [a] ∧ matchValue b pat a = some bound := by
  obtain ⟨fields, eq, length⟩ := matched_form plain matched
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp length
  subst x
  refine ⟨a, rfl, ?_⟩
  unfold form at matched
  rw [SpaceSemantics.matchValue_expression_of_not_cons _ _ _ (by simp)] at matched
  cases matchAt : matchValue b pat a <;>
    simp [matchValue.matchValues, matchValue, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,
      matchAt] at matched
  rw [matched]

theorem match_literal (literal : SpaceSemantics.Literal pat)
    (matched : matchValue b pat a = some bound) : a = pat ∧ bound = b := by
  rw [SpaceSemantics.matchValue_literal literal] at matched
  split at matched
  · cases matched
    exact ⟨Eq.symm (by assumption), rfl⟩
  · contradiction

theorem match_empty (matched : matchValue b (.expression []) a = some bound) :
    a = .expression [] ∧ bound = b :=
  match_literal (.expression [] (by simp) (by simp)) matched

theorem match_symbol (matched : matchValue b (.symbol name) a = some bound) :
    a = .symbol name ∧ bound = b :=
  match_literal (.symbol name) matched

theorem match_fresh (free : b.lookup name = none) (v : Atom) :
    matchValue b (.var name) v = some ((name, v) :: b) := by
  cases v <;> simp [matchValue, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, free]

theorem fresh_value (free : b.lookup name = none)
    (matched : matchValue b (.var name) a = some bound) : bound = (name,a) :: b :=
  Option.some.inj (matched.symm.trans (match_fresh free a))

end Mettapedia.Languages.MeTTa.PeTTa.Serial
