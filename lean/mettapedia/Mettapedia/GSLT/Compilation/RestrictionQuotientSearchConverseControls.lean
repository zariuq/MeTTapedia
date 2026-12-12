module

public import Mettapedia.GSLT.Compilation.RestrictionQuotientSearchSortedCapture

/-! # π's scope extrusion read outward, through the converse

π's scope extrusion `{ν x. P, rest} = ν x. {P, rest}` moves `rest` across `ν x`. By the capture convention the inward
orientation lifts `rest` under the binder, and the outward orientation lowers it out from under the binder, with no
instance when `rest` uses `x`. The compiler gives the outward orientation no clauses of its own: it is typed nowhere
(`outward_silent`), and the inward orientation's converse reads it.

* **Positive.** Under an outer `ν y`, `ν y. ν x. {x<x>, y<y>}` extrudes to `ν y. {ν x. x<x>, y<y>}`: the reference to
  `y`, index 1 inside `ν x`, is index 0 outside it. The reference relation's reduct of the outward orientation lowers it
  (`outward_reduct_lowers`), and the compiled run of π moves there in one move, by the converse of the inward step
  (`compiled_extrudes`).
* **Negative.** `ν x. {x<x>, x<x>}` has no extrusion: each component uses `x`. The outward orientation matches it, and
  no match has a reduct (`outward_refuses`). No compiled move takes `ν y. ν x. {x<x>, x<x>}` to
  `ν y. {ν x. x<x>, y<y>}`, the term a copy of `rest` without lowering would give, reading `x`'s references as `y`'s
  (`compiled_never_misreads`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
namespace Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule Orientation)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (matchRule ruleReduct?)
open LanguageDef.EquationSemantics LanguageDef.WellSorted
open LanguageDef (subtermsOf mem_subtermsOf_fill)
open Uniform.TypedEquationsPiCalculus (piDeclaredCanonical)
open Controls (restrict outside captured bag out)


open Uniform.DemandTransformation (Moves)
open Uniform.EquationRules (moves placeRow clausesOf)
open Uniform.DemandRules (premiseRelations)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

/-- π's scope extrusion, `{ν x. P, rest} = ν x. {P, rest}`. -/
def extrusionRow : Equation := piDeclaredCanonical.equations[2]'(by decide +kernel)

/-- **The outward orientation has no clauses**: it is typed nowhere, and the inward one has clauses. -/
theorem outward_silent :
    extrusionRow.name = "ScopeExtrusion@0" ∧
      Uniform.EquationRules.orientationEmitted piDeclaredCanonical extrusionRow .reverse = false ∧
      Uniform.EquationRules.orientationEmitted piDeclaredCanonical extrusionRow .forward = true := by
  decide_cbv

/-- **Positive, the reference relation**: at `ν x. {x<x>, y<y>}`, `y` being index 1 inside `ν x`, the outward
orientation matches with `P := x<x>` and `rest := {y<y>}`, and its reduct lowers `rest` past `ν x`, giving
`{ν x. x<x>, y<y>}` with `y` at index 0. -/
theorem outward_reduct_lowers :
    [("rest", bag [out (.bvar 1)]), ("P", out (.bvar 0))] ∈
        matchRule (orientedRule extrusionRow .reverse) (restrict (bag [out (.bvar 0), out (.bvar 1)])) ∧
      ruleReduct? (orientedRule extrusionRow .reverse) [("rest", bag [out (.bvar 1)]), ("P", out (.bvar 0))] =
        some outside := by
  decide +kernel

/-- **Negative, the reference relation**: at `ν x. {x<x>, x<x>}` the outward orientation matches, and every match
leaves `rest` using `x`, so none has a reduct. -/
theorem outward_refuses :
    matchRule (orientedRule extrusionRow .reverse) captured ≠ [] ∧
      ∀ bs ∈ matchRule (orientedRule extrusionRow .reverse) captured,
        ruleReduct? (orientedRule extrusionRow .reverse) bs = none := by
  decide +kernel

/-- **Positive, the compiled run**: from `ν y. ν x. {x<x>, y<y>}` the compiled run of π moves in one move to
`ν y. {ν x. x<x>, y<y>}`, by the converse of the inward extrusion under `ν y` (`lawful_sorted_move`). -/
theorem compiled_extrudes :
    ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
      Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves
        (placeRow [] (.base "Proc") safe) (placeRow [] (.base "Proc") original) := by
  obtain ⟨program, emitted, _, compiled⟩ := Uniform.TypedEquationsPiCalculus.pi_compiledGSLT
  obtain ⟨move, _⟩ := compiled LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty
  exact ⟨program, emitted, (move safeObject _).mpr ⟨sourceObject, rfl, .inr (.inr lawful_sorted_move)⟩⟩

/-- **Negative, the compiled run**: no compiled move takes `ν y. ν x. {x<x>, x<x>}` to `ν y. {ν x. x<x>, y<y>}`. That
term is what a copy of `rest` without lowering would give: it reads the references to `x` as references to `y`. -/
theorem compiled_never_misreads :
    ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
      ¬ Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves
        (placeRow [] (.base "Proc") bad) (placeRow [] (.base "Proc") original) := by
  obtain ⟨program, emitted, _, compiled⟩ := Uniform.TypedEquationsPiCalculus.pi_compiledGSLT
  obtain ⟨move, _⟩ := compiled LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty
  refine ⟨program, emitted, fun misread => ?_⟩
  obtain ⟨actual, eq, fired⟩ := (move capturedObject _).mp misread
  have same : sourceObject = actual := Subtype.ext (Uniform.EquationRules.placeRow_inj eq).2.2
  subst same
  rcases fired with reaction | equation | converse
  · have raw := LanguageDef.SortedRewriting.step_of_sortedStep reaction
    have sameLayers (n : Nat) : rewriteAt base piDeclaredCanonical n = rewriteAt base Corpus.pi n :=
      rewriteAt_layers (L := piDeclaredCanonical) (K := Corpus.pi) (fun _ _ => rfl) n
    have listed := (Pi.raw_enumeration bad original).mpr ((step_of_layers sameLayers _ _).mp raw)
    exact (by decide +kernel :
      original ∉ Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartners.rawSuccessors bad) listed
  · exact no_equation_either_way.2 equation
  · exact no_equation_either_way.1 converse

end Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture

#print axioms Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture.outward_silent
#print axioms Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture.outward_reduct_lowers
#print axioms Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture.outward_refuses
#print axioms Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture.compiled_extrudes
#print axioms Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture.compiled_never_misreads
