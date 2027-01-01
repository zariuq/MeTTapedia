module

public import Mettapedia.Languages.MeTTa.PeTTa.DestinationSkeleton

/-!
# Destination scheduling controls

The data being checked are ordinary PeTTa atoms and branch equations.
A clash can suppress a goal that raises, a visible write or even a
nonterminating suffix. Conversely a fresh receiver can take any value
in the one-way binding matcher. The two tests have different domains.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.EagerDFS.Destination.Scheduling

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open Mettapedia.Logic.ConstraintTypes (Trace)

theorem fresh_move {bindings : Subst} {x : String} (fresh : bindings.lookup x = none)
    (value : Atom) :
    SpaceSemantics.matchBinding bindings (.var x) value = some ((x,value)::bindings) := by
  simp [SpaceSemantics.matchValue,matchAtom,fresh]

/-- At every operand the move can replace the match exactly when
the variable is unbound. Even a known matching value would keep the
old packet instead of prepending a second row. -/
theorem move_iff (bindings : Subst) (x : String) :
    (∀ v, SpaceSemantics.matchBinding bindings (.var x) v = some ((x,v)::bindings)) ↔
      bindings.lookup x = none := by
  refine ⟨?_,fun h v => fresh_move h v⟩
  intro all
  cases h : bindings.lookup x with
  | none => rfl
  | some a =>
    have e := all a
    simp [SpaceSemantics.matchValue,matchAtom,h] at e

namespace Controls

def pair (x y : Atom) : Atom := .expression [.symbol "pair",x,y]

theorem fields_independent :
    check 2 ∅ (pair (.var "x") (.var "y")) (pair (.symbol "a") (.symbol "b")) = true ∧
    check 2 ∅ (pair (.var "x") (.var "x")) (pair (.symbol "a") (.symbol "b")) = false ∧
    check 1 (covered [(.var "x",.symbol "a")]) (.var "x") (.symbol "b") = false ∧
    check 1 ∅ (.var "x") (pair (.var "x") (.symbol "a")) = false := by decide +kernel

theorem repeated_really_clashes :
    ¬ Meets [] (pair (.var "x") (.var "x")) (pair (.symbol "a") (.symbol "b")) := by
  rintro ⟨σ,_,eq⟩
  simp only [pair,UnifyingConstraintPresentation.read_expression,
    Atom.expression.injEq,List.map_cons,List.cons.injEq] at eq
  have wrong := eq.2.1.symm.trans eq.2.2.1
  simp [read,encode,decode] at wrong

def clashSite := pair (.symbol "ok") (.var "out")
def expected := pair (.symbol "bad") (.var "got")

theorem disjoint : ¬ Meets [] clashSite expected := by
  rintro ⟨σ,_,eq⟩
  simp [clashSite,expected,pair,UnifyingConstraintPresentation.read_expression] at eq
  have wrong := eq.1
  simp [read,encode,decode] at wrong

theorem prunes_fault (σ : Environment) (e : Bool) :
    let work : Work Unit Bool Unit := fun _ => .fault e
    before [] clashSite expected [] work ≠ after σ [] clashSite expected [] work := by
  intro work
  rw [ne_eq,clash _ _ _ disjoint]
  simp [Inert,work,Trace.terminalFault]

theorem prunes_write (σ : Environment) :
    let work : Work Unit Unit Unit := fun _ => .effect () .done
    before [] clashSite expected [] work ≠ after σ [] clashSite expected [] work := by
  intro work
  rw [ne_eq,clash _ _ _ disjoint]
  simp [Inert,work,Trace.effects]

theorem silent_clash (σ : Environment) (c : Equations) :
    let work : Work Unit Unit Unit := fun _ => .answer ((),c) .done
    before [] clashSite expected [] work = after σ [] clashSite expected [] work := by
  intro work
  exact (clash _ _ _ disjoint).mpr ⟨rfl,rfl⟩

/-- An operation inspecting an unresolved input distinguishes the
schedules even when the new constraint is satisfiable. -/
def inspect : Work Unit Unit Bool := fun args =>
  .effect (decide (args = [.symbol "resolved"])) .done

def identityEnv : Environment := fun x => .var x

theorem undetermined_read :
    resolve [] = some identityEnv ∧ Meets [] (.var "x") (.symbol "resolved") ∧
    before [] (.var "x") (.symbol "resolved") [.var "x"] inspect ≠
    after identityEnv [] (.var "x") (.symbol "resolved") [.var "x"] inspect := by
  have solved : resolve [] = some (Mettapedia.Logic.LP.Subst.id signature) := by
    simp [resolve, equations, Mettapedia.Logic.LP.unifyTotal]
  have yes : Meets [] (.var "x") (.symbol "resolved") :=
    (sound 1 (covered []) (.var "x") (.symbol "resolved") (by decide +kernel)).meets
      (fun _ h => h) (c := []) solved
  refine ⟨solved,yes,?_⟩
  have accept := (refine_iff [] [(.var "x",.symbol "resolved")] (.var "x") (.symbol "resolved")).mpr ⟨rfl,yes⟩
  obtain ⟨τ,h⟩ := resolve_complete (source := [(.var "x",.symbol "resolved")]) (by
    obtain ⟨model,old,e⟩ := yes
    exact ⟨model,(solves_append_equation model [] ..).mpr ⟨old,e⟩⟩)
  have readX : read τ (.var "x") = .symbol "resolved" := by
    have a := resolve_sound h (.var "x",.symbol "resolved") (.head _)
    exact a.trans (by simp [read,encode,decode])
  unfold before after
  rw [accept]
  simp only [List.nil_append,h,List.map_cons,List.map_nil,readX]
  have unbound : read identityEnv (.var "x") = .var "x" := by
    simp [read,identityEnv,encode,decode]
  simp [unbound,inspect,Trace.filterMap]

end Controls
end Mettapedia.Languages.MeTTa.PeTTa.EagerDFS.Destination.Scheduling
