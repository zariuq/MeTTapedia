module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Store

/-!
# Patterns and constructor fields

A constructor-headed pattern matches the literal head before its fields.
The fields are read in order with the successive substitutions. In
particular, a repeated key is an equality test against the caller's key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (matchValue)
open Mettapedia.Languages.ProcessCalculi.MORK (matchAtom)

variable {p : Program} {s t : State} {b bound : Subst} {x y a v : Atom}
  {head key : String} {ps vs : List Atom}

theorem match_bound (present : b.lookup key = some a) (value : Atom) :
    matchValue b (.var key) value = if value = a then some b else none := by
  cases value <;> simp [matchValue, matchAtom, present]

theorem match_fields (plain : head ≠ "cons")
    (matched : matchValue b (form head ps) a = some bound) :
    ∃ vs, a = form head vs ∧ matchValue.matchValues b ps vs = some bound := by
  obtain ⟨values, rfl, _⟩ := matched_form plain matched
  refine ⟨values, rfl, ?_⟩
  unfold form at matched
  rw [SpaceSemantics.matchValue_expression_of_not_cons _ _ _ (by simp [plain])] at matched
  simpa [matchValue.matchValues, matchValue, matchAtom] using matched

theorem match_pair (plain : head ≠ "cons")
    (matched : matchValue b (form head [x,y]) a = some bound) :
    ∃ v w mid, a = form head [v,w] ∧ matchValue b x v = some mid ∧
      matchValue mid y w = some bound := by
  obtain ⟨values, rfl, fields⟩ := match_fields plain matched
  have length := (Eval.matchValues_length fields).symm
  match values with
  | [] | [_] | _ :: _ :: _ :: _ => simp at length
  | [v,w] =>
    simp only [matchValue.matchValues, bind, Option.bind] at fields
    cases first : matchValue b x v with
    | none => simp [first] at fields
    | some mid =>
      cases second : matchValue mid y w with
      | none => simp [first, second] at fields
      | some env =>
        simp [first, second] at fields
        subst env
        exact ⟨_, _, mid, rfl, first, second⟩

theorem match_tuple (plain : head ≠ "cons") :
    matchValue b (form head ps) (form head vs) = matchValue.matchValues b ps vs := by
  unfold form
  rw [SpaceSemantics.matchValue_expression_of_not_cons _ _ _ (by simp [plain])]
  simp [matchValue.matchValues, matchValue, matchAtom]

theorem match_cons_pair (b : Subst) (x y v : Atom) (vs : List Atom) :
    matchValue b (form "cons" [x,y]) (.expression (v :: vs)) =
      (matchValue b x v).bind (fun env => matchValue env y (.expression vs)) := by
  simp [form, matchValue, bind]

theorem Gives.cons (run : Gives p s b (form "cons" [x, y]) t a) :
    ∃ u v vs, Gives p s b x u v ∧ Gives p u b y t (.expression vs) ∧
      a = .expression (v :: vs) := by
  obtain ⟨u, v, t', value, first, second, call⟩ := run.binary_builtin rfl rfl rfl rfl rfl
  cases value with
  | expression vs =>
    change Except.ok (ε := Effects.Fault) (t', [Atom.expression (v :: vs)]) =
      .ok (t, [a]) at call
    cases call
    exact ⟨_, _, _, first, second, rfl⟩
  | _ => contradiction

theorem Gives.size (run : Gives p s b (form "size-atom" [x]) t a) :
    ∃ v, Gives p s b x t v ∧
      a = match v with
        | .expression items => .grounded (.int items.length)
        | _ => .expression [] := by
  obtain ⟨u, v, first, call⟩ := run.unary_builtin rfl rfl rfl rfl
  cases v <;> cases call <;> exact ⟨_, first, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
