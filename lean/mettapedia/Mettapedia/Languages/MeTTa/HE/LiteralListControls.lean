module

public import Mettapedia.Languages.MeTTa.HE.LiteralListReverse

/-!
# Controls for literal-list delivery

A program can contain active equations without any of them applying
to a list headed by a scalar. An equation for a numeric tuple defeats
this argument. These controls distinguish the edit from a change of
fuel and keep the ordering and payloads of both lists visible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.LiteralList.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open CompletedDelivery.Controls (equation)
open TupleProjection (tuple)

def twice := Space.ofList [
  equation (.expression [.symbol "twice",.var "x"]) (.expression [.var "x",.var "x"]),
  equation (.expression [.symbol "twice",.var "x"]) (.var "x")]

theorem stored : Named twice := by
  intro lhs rhs member
  change _ ∈ [_,_] at member
  simp only [equation,List.mem_cons,List.not_mem_nil,or_false,Atom.expression.injEq,
    List.cons.injEq] at member
  rcases member with h | h <;> exact ⟨"twice",[.var "x"],h.2.1⟩

/-- On lists with a repeated value the two prices differ and the
outputs agree. No total resource budget is inferred. -/
theorem repeated (b : Bindings) (live : List Atom) :
    let xs : List GroundedValue := [.int 1,.int 2,.int 1,.int 3]
    let result := tuple [.int 3,.int 1,.int 2,.int 1]
    reverse twice GroundedDispatch.standard live 8 false 5 (tuple xs) b = [(result,b,44)] ∧
    reverse twice GroundedDispatch.standard live 8 true 5 (tuple xs) b = [(result,b,0)] := by
  dsimp only
  constructor
  · exact reverse_exact _ _ _ _ false stored (standard _) b (by decide) (by decide)
  · exact reverse_exact _ _ _ _ true stored (standard _) b (by decide) (by decide)

def two := tuple [.int 1,.int 2]
def nine := tuple [.int 9]
def edited := (Space.ofList []).add (equation two nine)

theorem unnamed : ¬ Named edited := by
  intro named
  obtain ⟨_,_,eq⟩ := named two nine (by decide)
  cases eq

/-- An operation with both arguments already in value form can
produce a reducible expression. Reusing the result would change it. -/
theorem created_call :
    let finish := fun v (_ : Bindings) (_ : ℕ) => [v]
    put edited GroundedDispatch.none [] 16 false (.grounded (.int 1))
        (tuple [.int 2]) Bindings.empty finish = [nine] ∧
    put edited GroundedDispatch.none [] 16 true (.grounded (.int 1))
        (tuple [.int 2]) Bindings.empty finish = [two] := by
  have evaluated : evalAtom edited GroundedDispatch.none two Atom.undefinedType
      Bindings.empty 16 [] = [(nine,Bindings.empty)] :=
    TupleProjection.numeric_tail_edit.2.1
  have made : minimalStep edited GroundedDispatch.none (.expression
      [.symbol "cons-atom",.grounded (.int 1),tuple [.int 2]]) Bindings.empty 17 [] =
        [(two,Bindings.empty)] := by
    simp only [tuple,List.map_cons,List.map_nil]
    rw [minimalStep]
    rfl
  simp [put,made,deliver,evaluated]

end Mettapedia.Languages.MeTTa.HE.LiteralList.Controls
