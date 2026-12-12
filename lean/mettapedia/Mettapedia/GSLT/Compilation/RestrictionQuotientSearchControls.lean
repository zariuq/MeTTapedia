module

public import Mettapedia.GSLT.Compilation.RestrictionQuotientSearch
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsProcessCalculi
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexCompleteness
import all Mathlib.Data.List.Sort

/-! # Static reading and operational controls for restriction standard forms

The shape of the exchange equation and the binding of context in
extrusion are independent. A raw extrusion lifts the remainder it moves
under a binder (`raw_extrusion_lifts`); moved without the lift, the
remainder would identify two distinct private names
(`capture_changes_standard_form`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.Languages.ProcessCalculi
open PiCalculus.PiCalcInstance (piCalc piNameContext)
open PiCalculus.Blocks (piRepBlock piNameContext_base)
open LanguageDef.EquationSemantics LanguageDef.WellSorted LanguageDef.RestrictionBlocks
open Uniform.TypedEquationsPiCalculus (piDeclaredCanonical)
open Uniform.TypedEquationsProcessCalculi (ccsDeclaredCanonical)

/-- The difference remains even after the source's exchange declarations
are installed. Both models use a declared reading for exchange while the
published restriction-block models also declare extrusion's dependencies. -/
theorem static_inventories :
    (piDeclaredCanonical.equations.map fun e => e.bindings.isSome) =
      [false,true,false,false,false,false,false,false] ∧
    (piCalc.equations.map fun e => e.bindings.isSome) = [false,true,true,false,false,false,false,false] ∧
    (ccsDeclaredCanonical.equations.map fun e => e.bindings.isSome) = [false,true,false,false] ∧
    (CCS.ccsCalc.equations.map fun e => e.bindings.isSome) = [false,true,true,true] := by decide +kernel

def out (channel : Pattern) : Pattern := .apply "PiOut" [channel, channel]
def restrict (p : Pattern) : Pattern := .apply "PiNu" [.lambda none p]
def bag (xs : List Pattern) : Pattern := .collection .hashBag xs none
def outside : Pattern := bag [restrict (out (.bvar 0)), out (.bvar 0)]
def captured : Pattern := restrict (bag [out (.bvar 0), out (.bvar 0)])
def lifted : Pattern := restrict (bag [out (.bvar 0), out (.bvar 1)])

/-- In the raw equation reading of the core-decorated module the remainder
moved under the extra binder is lifted past it: its `#0`, the outer private
name, becomes `#1`. -/
theorem raw_extrusion_lifts :
    EquationContextStep base piDeclaredCanonical (restrict outside) (restrict lifted) := by
  let row := piDeclaredCanonical.equations[2]'(by decide +kernel)
  let bs : Bindings := [("rest",bag [out (.bvar 0)]),("P",out (.bvar 0))]
  apply EquationContextStep.inContext (.apply "PiNu" [] (.lambda none .hole) [])
  apply Or.inl
  refine ⟨0, EquationInstanceAt.moving (equation := row) (orientation := .forward) (initialBindings := bs)
    (finalBindings := bs) (List.getElem_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.nil _)
    (by decide +kernel)⟩

/-- The lifted state is not the captured one. -/
theorem lifted_ne_captured : lifted ≠ captured := by decide

/-- Both states type-check as closed processes. Their number of live
private names distinguishes them in the restriction-and-replication theory. -/
theorem capture_changes_standard_form :
    let s := restrict outside
    let t := restrict captured
    checkOpenPatternWellSorted Corpus.pi FreeTypeContext.empty [] (.base "Proc") s = true ∧
      checkOpenPatternWellSorted Corpus.pi FreeTypeContext.empty [] (.base "Proc") t = true ∧
      canonR piRepBlock s ≠ canonR piRepBlock t := by decide +kernel

theorem lawful_extrusion_excludes_capture :
    ¬ EquationEquiv base piCalc (restrict outside) (restrict captured) := by
  rw [equationEquiv_iff_canonR_eq (block := piRepBlock) piNameContext_base
    (checkHasType_sound (by decide +kernel) : HasType piCalc piNameContext [] (restrict outside) (.base "Proc"))
    (checkHasType_sound (by decide +kernel) : HasType piCalc piNameContext [] (restrict captured) (.base "Proc"))
    (by decide +kernel) (by decide +kernel)]
  exact capture_changes_standard_form.2.2

section Replication

open Mettapedia.OSLF.NativeTypes.GeneratedLogic

def listener : Pattern := .apply "PiInp" [.bvar 0, .lambda none (.apply "PiNil" [])]
def server : Pattern := .apply "PiRep" [listener]
def waiting := restrict (bag [server, out (.bvar 0)])
def exposed := restrict (bag [server, listener, out (.bvar 0)])

/-- A closed replicated listener and an output are ready to communicate
modulo unfolding. Directly stepping the single standard representative
misses that communication. The actual finite presentation enumerator
recovers it. -/
theorem replication_requires_exposure :
    PiPrenexForms.domain waiting = true ∧
    PiPrenexForms.canon exposed = PiPrenexForms.canon waiting ∧
    (PiPartners.rawSuccessors (PiPrenexForms.canon waiting)).isEmpty = true ∧
    (PiPartners.rawSuccessors exposed).isEmpty = false ∧
    (PiPartners.listed waiting).isEmpty = false := by decide_cbv

end Replication

end Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.Controls
