module

public import Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances
public import Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls

@[expose] public section

/-!
# Controls for the triples under binding declarations

The core exchange of π (`ScopeExtrusionControls.piCoreExchange`) declares that `P` receives its two binders as
`#0, #1` on the left and as `#1, #0` on the right. Its forward orientation is read by the clauses under its declaration
(`exchange_reads`): its one occurrence renames by the swap (`exchange_renaming`). In a language whose one equation is
the core exchange, the compiled triple relates the source `ν ν PiOut(#0, #1)` to the exchanged term
`ν ν PiOut(#1, #0)` (`exchange_triple_swaps`), and every instance of it from the source is the exchanged term, never
the source itself (`exchange_triple_never_identity`). A declaration on a side with a collection rest is outside the
clauses' fragment (`extrusion_not_read`), so the core of π, whose rows all carry declarations, is refused at its
scope extrusion (`piCore_refused`); a row in canonical form carries none for the capture convention
(`CaptureBindingSpec.canonicalDeclaration`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_sound matchPattern_iff_matchRel)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureSitesOf)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (declaredReduct? support)
open Mettapedia.OSLF.Binding.RestrictionExchangeControls (exchangeSource exchangedSource)
open Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls (piCore piCoreExchange piCoreForward)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (inst)
open RootRewritesOnTheStep (encode encode_injective)
open DemandTransformation (Clause Derives goalHolds)
open EquationRules (clausesOf clausesOf_spec equationRelation)

/-- The declaration of the core exchange: `P` receives its binders swapped on the right. -/
def exchangeSpec : RuleBindingSpec where
  dependencies := [("P", [.base "Name", .base "Name"])]
  occurrences := [⟨"P", .left, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩, ⟨"P", .right, [0, 0, 0, 0], [.bvar 1, .bvar 0]⟩]

theorem piCoreForward_declared : piCoreForward.bindings = some exchangeSpec := by decide +kernel

/-- **Positive: the clauses under its declaration read the forward exchange.** -/
theorem exchange_reads : DeclaredTriples.declaredReads piCoreForward exchangeSpec = true := by decide +kernel

/-- **The one occurrence of `P` on the produced side renames by the swap**, under its two binders. -/
theorem exchange_renaming :
    (DeclaredTriples.renamedOccurrences? piCoreForward exchangeSpec).map
        (·.map fun entry => (entry.2.targets, entry.2.base)) = some [([1, 0], 2)] := by
  decide +kernel

/-- The bindings matching the source against the exchange's matched side. -/
def sourceBindings : Bindings := [("P", .apply "PiOut" [.bvar 0, .bvar 1])]

theorem exchange_matches : matchPattern piCoreForward.left exchangeSource = [sourceBindings] := by decide +kernel

/-- **Under its declaration, the exchange's declared reduct at the match is the exchanged term.** -/
theorem exchange_instantiates :
    declaredReduct? piCoreForward exchangeSpec (captureSitesOf piCoreForward.left [])
      (support (captureSitesOf piCoreForward.left []) sourceBindings) sourceBindings = some exchangedSource := by
  decide +kernel

/-- π's grammar with the core exchange as its one equation. -/
def exchangeLanguage : LanguageDef.Source :=
  { LanguageDef.Source.empty "pi-exchange" with
    «types» := piCore.types
    «terms» := piCore.terms
    «equations» := [piCoreExchange] }

theorem exchangeLanguage_compiles : (clausesOf exchangeLanguage []).isOk = true := by decide +kernel

theorem exchange_triple : ∃ c, DeclaredTriples.declaredTriple equationRelation piCoreForward exchangeSpec = some c :=
  Option.isSome_iff_exists.mp (by decide +kernel)

/-- **Positive: the compiled triple of the exchange relates the source to the exchanged term.** In the compiled
program of the language whose one equation is the core exchange, the triple under the declaration has an instance
from the row of `ν ν PiOut(#0, #1)` to the row of `ν ν PiOut(#1, #0)` whose goals are derived. -/
theorem exchange_triple_swaps : ∃ program, clausesOf exchangeLanguage [] = .ok program ∧
    ∃ c, DeclaredTriples.declaredTriple equationRelation piCoreForward exchangeSpec = some c ∧
      ∃ θ : ℕ → Expr, inst θ c.input = encode exchangeSource ∧ inst θ c.output = encode exchangedSource ∧
        ∀ g ∈ c.body, goalHolds (DemandRules.premiseRelations .empty exchangeLanguage)
          (Derives (DemandRules.premiseRelations .empty exchangeLanguage) program) θ g := by
  cases computed : clausesOf exchangeLanguage [] with
  | error reason => exact absurd exchangeLanguage_compiles (by rw [computed]; exact Bool.false_ne_true)
  | ok program =>
      obtain ⟨rules, equations, -, -⟩ := clausesOf_spec computed
      obtain ⟨c, lowered⟩ := exchange_triple
      have matched : MatchRel piCoreForward.left exchangeSource sourceBindings :=
        matchPattern_sound (by rw [exchange_matches]; exact List.mem_singleton_self _)
      exact ⟨program, rfl, c, lowered, DeclaredTripleInstances.declaredTriple_complete rules.collections rules.build
        (equations.renames (by decide +kernel)) exchange_reads lowered (by decide +kernel) matched
        exchange_instantiates⟩

/-- **Negative: the compiled triple of the exchange is never the identity.** Every instance of it from the row of the
source, its goals derived, is the row of the exchanged term, which is not the source. -/
theorem exchange_triple_never_identity {program : List Clause} (computed : clausesOf exchangeLanguage [] = .ok program)
    {c : Clause} (lowered : DeclaredTriples.declaredTriple equationRelation piCoreForward exchangeSpec = some c)
    {θ : ℕ → Expr} (input : inst θ c.input = encode exchangeSource)
    (goals : ∀ g ∈ c.body, goalHolds (DemandRules.premiseRelations .empty exchangeLanguage)
      (Derives (DemandRules.premiseRelations .empty exchangeLanguage) program) θ g) :
    inst θ c.output = encode exchangedSource ∧ inst θ c.output ≠ encode exchangeSource := by
  obtain ⟨rules, equations, -, -⟩ := clausesOf_spec computed
  obtain ⟨t, outputIs, initial, matched, instantiated⟩ := DeclaredTripleInstances.declaredTriple_sound
    rules.collections rules.build (equations.renames (by decide +kernel)) exchange_reads lowered input goals
  have found := matchPattern_iff_matchRel.mpr matched
  rw [exchange_matches, List.mem_singleton] at found
  subst found
  rw [exchange_instantiates, Option.some.injEq] at instantiated
  subst instantiated
  refine ⟨outputIs, fun same => ?_⟩
  have equal := encode_injective (outputIs.symm.trans same)
  exact absurd equal (by decide)

/-- π's core scope extrusion. -/
def piCoreExtrusion : Equation := piCore.equations[2]'(by decide +kernel)

/-- **Negative: a declaration on a side with a collection rest is outside the clauses' fragment.** -/
theorem extrusion_not_read : EquationRules.orientationDeclaredReads piCoreExtrusion .forward = false ∧
    Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw piCoreExtrusion = false := by
  decide +kernel

/-- **Negative: the core of π is refused at its scope extrusion**, whose declaration reads by the capture convention
on sides with a collection rest; in canonical form the row carries no declaration. -/
theorem piCore_refused : clausesOf piCore [] = .error (.declaredBinding "ScopeExtrusion@0") :=
  EquationRules.Controls.eq_error_of_refusalOf (by decide +kernel)

end Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples.declaredTriple_moded
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples.declaredConverse_moded
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples.instantiateWith?_rewrite
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances.declaredTriple_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances.declaredTriple_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances.declaredConverse_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances.declaredConverse_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.exchange_reads
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.exchange_renaming
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.exchange_instantiates
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.exchange_triple_swaps
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.exchange_triple_never_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.extrusion_not_read
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredTriplesControls.piCore_refused
