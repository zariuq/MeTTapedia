module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Inversion
public import Mettapedia.Languages.MeTTa.PeTTa.MatchValueExtension

/-!
# Recognizing authored cases

Recover a uniquely defined body from a program, and reason about every row
that can be selected. A successful ordinary constructor pattern pins the
head and the exact arity, even when some of its fields are variables or
list-view patterns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (Equation Cases ValueMatch matchValue selectCase)
open Mettapedia.Languages.ProcessCalculi.MORK (matchAtom_complete matchAtom_lookupExtends)

variable {p : Program} {head name : String} {params : List Atom} {v body pat : Atom}
  {b bound : Subst} {rows : Cases} {s t : State}

def equation? (p : Program) (head : String) (params : List Atom) : Option Atom :=
  if !Eval.ioHead head && !StdLib.known head && p.declarations.isEmpty then
    match p.equations.filter (·.head == head) with
    | [eq] => if eq.arguments == params then some eq.body else none
    | _ => none
  else none

theorem equation_found (found : equation? p head params = some body) :
    Definition p head params body := by
  unfold equation? at found
  split at found
  · rename_i valid
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at valid
    split at found
    · rename_i eq filter
      have mem : eq ∈ p.equations.filter (·.head == head) := by
        rw [filter]
        exact List.mem_cons_self
      have named := beq_iff_eq.mp (List.mem_filter.mp mem).2
      split at found
      · rename_i args
        have argsEq := beq_iff_eq.mp args
        cases found
        refine ⟨valid.1.1, valid.1.2, valid.2, ?_⟩
        rw [filter, ← named, ← argsEq]
      · contradiction
    · contradiction
  · contradiction

theorem matched_form (plain : head ≠ "cons")
    (matched : matchValue b (form head params) v = some bound) :
    ∃ values, v = form head values ∧ values.length = params.length := by
  have parsed := SpaceSemantics.matchValue_sound matched
  unfold form at parsed
  cases parsed with
  | cons => contradiction
  | atomic notExpr _ => exact (notExpr _ rfl).elim
  | expression _ fields =>
    cases fields with
    | cons first tail =>
      cases first with
      | atomic _ symbol =>
        cases symbol
        exact ⟨_, rfl, (Eval.matchValues_length (SpaceSemantics.matchValues_complete tail)).symm⟩

theorem selected_row (selected : selectCase b v rows = some (bound, body)) :
    ∃ pat, (pat, body) ∈ rows ∧ matchValue b pat v = some bound := by
  have picked := SpaceSemantics.selectCase_sound selected
  clear selected
  induction picked with
  | first matchAt => exact ⟨_, List.mem_cons_self, matchAt⟩
  | later _ _ tail =>
    obtain ⟨pat, member, matched⟩ := tail
    exact ⟨pat, List.mem_cons_of_mem _ member, matched⟩

theorem binding_preserves (matched : SpaceSemantics.matchBinding b pat v = some bound) :
    bound.lookupExtends b := by
  cases SpaceSemantics.matchBinding_sound matched with
  | quoted h => exact matchAtom_lookupExtends (matchAtom_complete h)
  | ordinary _ h => exact h.lookupExtends

theorem Gives.lookup {a : Atom} (run : Gives p s b (.var name) t a)
    (bound : b.lookup name = some v) : t = s ∧ a = v := by
  simpa only [applySubst, bound, Option.getD_some] using run.variable

theorem Definition.unary_var {a : Atom}
    (source : Definition p head [.var name] body) {xs : List Atom}
    (run : Invokes p s head [a] t xs) :
    Computes p s [(name, a)] body t xs :=
  source.invoked (by
    cases a <;> simp [matchValue.matchValues, matchValue,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, Subst.lookup]) run

theorem Definition.binary_vars {a d : Atom} {other : String}
    (source : Definition p head [.var name, .var other] body)
    (distinct : name ≠ other) {xs : List Atom}
    (run : Invokes p s head [a,d] t xs) :
    Computes p s [(other, d), (name, a)] body t xs := by
  refine source.invoked ?_ run
  cases a <;> cases d <;>
    simp [SpaceSemantics.matchValue.matchValues, matchValue,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, Subst.lookup, distinct]

end Mettapedia.Languages.MeTTa.PeTTa.Serial
