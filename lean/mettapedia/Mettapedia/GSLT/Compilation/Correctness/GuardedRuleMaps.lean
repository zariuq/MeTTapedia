module

public import Mettapedia.GSLT.Compilation.Correctness.GuardedHeads
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementMatching

/-!
# Mapping a firing with local tests

A permutation reorders the discovered bindings. Recursing through
the quantified premises checks the actual elements in their original
order. At a supplied argument tuple the two runs agree exactly,
including a failed guard. This yields a new checked witness in the
receiving rule without assuming that witness as input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)
open ParameterBindings (collect)

abbrev endpoint (q : RewriteRule) (x : Pattern) := (run q x).map (·.2.2)

variable {q : RewriteRule}

theorem computed (a : Shape q) (xs : List Pattern) (len : xs.length = a.parameters.length) :
    let bs := collect a.parameters xs
    let sites := site a.operator a.parameters
    endpoint q (.apply a.operator xs) =
      if (sequence (implicitFrame sites 0) bs q.premises).isSome then
        applyBindingsMoved? sites bs 0 q.right
      else none := by
  intro bs here
  simp only [endpoint,run,a.matched _ len,a.initial,a.reduct]
  cases sequence (implicitFrame here 0) bs q.premises <;>
    cases applyBindingsMoved? here bs 0 q.right <;> rfl

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)

def change (r : Image old new) (named : namedArguments? old new) (a : Shape q) :
    Shape (r.clause q) where
  operator := destination old new a.operator a.parameters.length
  parameters := reorder (indices old new a.operator a.parameters.length) a.parameters
  left := by
    change term r.action q.left = _
    rw [a.left,r.parameters_at named]
  distinct := (reorder.perm (positions named _ _)).symm.nodup a.distinct
  bindings := by simp [Image.clause,a.bindings]
  premises := by
    change (q.premises.map r.premise).all condition = true
    exact List.all_eq_true.mpr (fun x mem => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      exact (remains r p).trans (List.all_eq_true.mp a.premises p hp))

include named

theorem at_parameters (a : Shape q) (xs : List Pattern) (len : xs.length = a.parameters.length) :
    endpoint (r.clause q) (term r.action (.apply a.operator xs)) =
      (endpoint q (.apply a.operator xs)).map (term r.action) := by
  let b := change r named a
  let order := indices old new a.operator a.parameters.length
  let ys := reorder order (xs.map (term r.action))
  have perm : b.parameters.Perm a.parameters := reorder.perm (positions named _ _)
  have size : ys.length = b.parameters.length := by
    have first : order.Perm (List.range (xs.map (term r.action)).length) := by
      rw [List.length_map,len]
      exact positions named _ _
    exact (reorder.perm first).length_eq.trans
      ((List.length_map _).trans (len.trans perm.length_eq.symm))
  let before := collect a.parameters xs
  let after := collect b.parameters ys
  have paired : Assignment r.action before after := r.assignment named a.operator a.parameters xs a.distinct len
  have scope : together (site a.operator a.parameters) (site b.operator b.parameters) := by
    intro x
    simp only [captures,perm.mem_iff]
  have guards := same_sequence r scope named paired 0 a.premises
  have value := Assignment.moved r named paired (fun x _ => scope x) 0 q.right
  rw [r.acts named,len]
  change endpoint (r.clause q) (.apply b.operator ys) = _
  rw [computed b _ size,computed a _ len]
  change (if (sequence (implicitFrame (site b.operator b.parameters) 0) after
      (q.premises.map r.premise)).isSome then
    applyBindingsMoved? (site b.operator b.parameters) after 0 (term r.action q.right)
    else none) = _
  rw [guards,value]
  split <;> rfl

variable {env next : Engine.RelationEnv} {l k : Syntax.LanguageDef.Source}
  {i j : Nat} {x y : Pattern} {bs : Bindings} {ds : List Witness}
  {first : InternalBoundaryPolicy} (last : InternalBoundaryPolicy)

theorem replay (a : Shape q) (declared : l.rewrites[i]? = some q)
    (received : k.rewrites[j]? = some (r.clause q))
    (ok : Inputs.StepValid .schematic env l x (.rule i bs ds) y first) :
    ∃ out children,
      run (r.clause q) (term r.action x) = some (out,children,term r.action y) ∧
      Inputs.StepValid .schematic next k (term r.action x)
        (.rule j out children) (term r.action y) last := by
  have input := (a.run_iff declared).mpr ok
  have atHead : bs ∈ Inputs.schematic.matchLeft q x := by
    unfold run at input
    split at input
    · rename_i seed h
      obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp input
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp later
      cases eq
      rw [h]; exact List.mem_cons_self
    · contradiction
  obtain ⟨xs,rfl,len,_⟩ := a.inputs atHead
  have known := at_parameters r named a xs len
  rw [endpoint,endpoint,input] at known
  obtain ⟨⟨out,children,t⟩,computed,same⟩ := Option.map_eq_some_iff.mp known
  change t = term r.action y at same
  subst t
  exact ⟨out,children,computed,((change r named a).run_iff received).mp computed⟩

#print axioms at_parameters
#print axioms replay

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Guarded
