module

public import Mettapedia.GSLT.Compilation.AnswerSearch.LocalLaws

/-!
# Controls for late matching, priority and the caller environment

A variable can occur on both sides of the specialization boundary.
A superficially variable-shaped default can also be a *test* if its
name is already supplied by the caller. These controls use the actual
declarative run judgment for ordinary PeTTa.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Specialization.Controls

open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst matchAtom)
open SpaceSemantics (Program matchValue selectCase)
open CompletedEquations
open LocalLaws

def red : Atom := .symbol "red"
def blue : Atom := .symbol "blue"

def pairs : Program where
  equations := [⟨"pairing",[.var "x",.var "x"],.var "x"⟩,
                ⟨"pairing",[blue,.var "y"],.var "y"⟩]
  declarations := []

theorem remaining :
    candidates pairs "pairing" [red] = [⟨[("x",red)],[.var "x"],.var "x"⟩] := by
  simp [candidates,pairs,prepare,consume,matchValue,matchAtom,red,blue,Subst.lookup,List.find?]

theorem diagonal :
    Yields pairs (call pairs "pairing" [red,red]) [red] ∧
    Yields pairs (call pairs "pairing" [red,blue]) [] := by
  have arity (x : Atom) : OrdinaryCall pairs "pairing" ([red] ++ [x]) :=
    ⟨rfl,rfl,rfl,List.mem_cons_self⟩
  constructor
  · intro w
    have second : matchValue.matchValues [("x",red)] [.var "x"] [red] = some [("x",red)] := by
      simp [matchValue.matchValues,matchValue,matchAtom,Subst.lookup,List.find?]
    exact (single (arity red) remaining second).mpr (Yields.bound (value := red) rfl w)
  · intro w
    apply (specialize (arity blue)).mpr
    rw [remaining]
    simp only [List.filterMap_cons]
    have miss : applyRow [blue] ⟨[("x",red)],[.var "x"],.var "x"⟩ = none := by
      simp [applyRow,matchValue.matchValues,matchValue,matchAtom,Subst.lookup,List.find?,red,blue]
    rw [miss]
    exact .nil _

def env : Subst := [("fallback",Effects.boolean true)]
def test : Atom := .expression [.symbol "quote",Effects.boolean false]

theorem default_is_test :
    Yields pairs (.evaluate env (.expression [.symbol "case",test,
      .expression (twoArms red blue "fallback")])) [] ∧
    Yields pairs (.evaluate env (.expression [.symbol "if",test,red,blue])) [blue] := by
  have answer : Yields pairs (.evaluate env test) [Effects.boolean false] :=
    Yields.quote pairs env (Effects.boolean false)
  constructor
  · intro w
    apply (case_iff test _ (casesOf red blue "fallback") rfl).mpr
    refine ⟨w,_,answer w,?_⟩
    have none : selectCase env (Effects.boolean false) (casesOf red blue "fallback") = none := by
      simp [selectCase,casesOf,matchValue,matchAtom,env,Subst.lookup,List.find?,Effects.boolean]
    simp only [List.filterMap_cons,none,Option.map_none]
    exact .nil _
  · intro w
    apply (if_iff test red blue).mpr
    exact ⟨w,_,answer w,batch_singleton_iff.mpr (Yields.symbol pairs env "blue" w)⟩

/-- A repeated variable is not fresh and a second occurrence does
not get a fresh independent answer. -/
theorem forgetting_changes_match :
    matchValue.matchValues [("x",red)] [.var "x"] [blue] = none ∧
    matchValue.matchValues [] [.var "x"] [blue] = some [("x",blue)] := by
  simp [matchValue.matchValues,matchValue,matchAtom,Subst.lookup,List.find?,red,blue]

end Mettapedia.GSLT.Compilation.AnswerSearch.Specialization.Controls
