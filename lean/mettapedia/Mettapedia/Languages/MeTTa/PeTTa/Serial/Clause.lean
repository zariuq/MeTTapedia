module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Bindings

/-!
# Selecting one equation of a function defined by patterns

Membership in the source, pattern compatibility with the actual values and
the separation check identify the entire list of selected bodies. Thus a
proof of one disjoint equation can be reused without unfolding its siblings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (Equation matchValue)

variable {p : Program} {head : String} {params values xs : List Atom} {body : Atom}
  {s t : State} {b : Subst}

/-- The source contains this particular equation. -/
def containsClause (p : Program) (head : String) (params : List Atom) (body : Atom) : Bool :=
  !Eval.ioHead head && !StdLib.known head && p.declarations.isEmpty &&
    p.equations.any fun e => e.head == head && e.arguments == params && e.body == body

structure Clause (p : Program) (head : String) (params : List Atom) (body : Atom) : Prop where
  distinct : separated p.equations = true
  declared : containsClause p head params body = true

theorem Clause.facts (cl : Clause p head params body) :
    Eval.ioHead head = false ∧ StdLib.known head = false ∧
      p.declarations = [] ∧ (⟨head, params, body⟩ : Equation) ∈ p.equations := by
  have found := cl.declared
  simp only [containsClause, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.any_eq_true,
    beq_iff_eq] at found
  obtain ⟨⟨⟨ordinary, defined⟩, types⟩, ⟨n, as, code⟩, member, ⟨rfl, rfl⟩, rfl⟩ := found
  exact ⟨ordinary, defined, types, member⟩

theorem Clause.dispatch (cl : Clause p head params body) : FunctionAt p head params.length := by
  obtain ⟨ordinary, defined, types, member⟩ := cl.facts
  refine ⟨ordinary, defined, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨⟨head, params, body⟩, List.mem_filter.mpr ⟨member, by simp⟩, rfl⟩
  · intro i _
    simp [Eval.argumentIsRaw, defined, types]

theorem Clause.selected (cl : Clause p head params body)
    (compatible : matchValue.matchValues [] params values = some b) :
    equations p head values = [.evaluate b body] := by
  have member : Eval.Control.evaluate b body ∈ Eval.clauses p head values := by
    refine List.mem_filterMap.mpr ⟨⟨head, params, body⟩, cl.facts.2.2.2, ?_⟩
    simp [compatible]
  have live : Control.evaluate b body ∈ equations p head values := by
    refine List.mem_map.mpr ⟨⟨.evaluate b body, []⟩, ?_, rfl⟩
    exact List.mem_filterMap.mpr ⟨_, member, rfl⟩
  have short := equations_unique cl.distinct head values
  generalize equations p head values = cs at short live ⊢
  cases cs with
  | nil => cases live
  | cons a cs =>
    cases cs with
    | nil => simp_all
    | cons => simp at short

theorem Clause.invoked (cl : Clause p head params body)
    (compatible : matchValue.matchValues [] params values = some b)
    (observed : Invokes p s head values t xs) :
    Computes p s b body t xs := by
  obtain ⟨n, m, ok⟩ := observed.selection (Eval.matchValues_length compatible ▸ cl.dispatch)
  rw [cl.selected compatible] at ok
  exact ⟨n, m, ok⟩

theorem Clause.invoke (cl : Clause p head params body)
    (compatible : matchValue.matchValues [] params values = some b)
    (done : Returns p s b body t xs) : Applies p s head values t xs := by
  have f := cl.dispatch
  rw [Eval.matchValues_length compatible] at f
  exact f.applies (cl.selected compatible) done

end Mettapedia.Languages.MeTTa.PeTTa.Serial
