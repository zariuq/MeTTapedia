module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
public import Mettapedia.OSLF.MeTTaIL.ScopedEquationControls
public import Mettapedia.OSLF.MeTTaIL.Upstream.Ambient
public meta import Mettapedia.OSLF.MeTTaIL.Upstream.Ambient

/-!
# Controls: declared equations in the reference relation

An equation with binders that declares the bound names its metavariables may use is read through that declaration.

- **Exchanging restrictions** keeps the displayed names on both sides.
  Their comparison has the same bare pattern on both sides.
  Reading the declared arguments exchanges the two indices, both on
  the written equation and on its comparison.
- **Scope extrusion** is an equation step under a binder, in both directions (`extrusion_step`,
  `extrusion_step_back`).
- **Negative**: a component that uses the restricted name is not moved out of its scope (`dependent_not_extruded`), and
  the ordinary matcher no longer reads either equation (`newComm_not_raw`, `extrusion_not_raw`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStepDeclaredControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution

/-! ## Exchanging restrictions -/

def name : TypeExpr := .base "Name"
def zero : Pattern := .apply "PZero" []
def new (body : Pattern) : Pattern := .apply "PNew" [.lambda none body]
def amb (name body : Pattern) : Pattern := .apply "PAmb" [name, body]

/-- The comparison view has two occurrences of the same body with different argument lists. -/
def newComm : Equation where
  name := "NewComm"
  typeContext := [("P", .base "Proc")]
  premises := []
  left := new (new (.fvar "P"))
  right := new (new (.fvar "P"))
  bindings := some
    { dependencies := [("P", [name, name])]
      occurrences :=
        [{ name := "P", site := .left, path := [0, 0, 0, 0], arguments := [.bvar 0, .bvar 1] },
         { name := "P", site := .right, path := [0, 0, 0, 0], arguments := [.bvar 1, .bvar 0] }] }

def restriction (label : String) (body : Pattern) : Pattern :=
  .apply "PNew" [.lambda (some label) body]

def displayed : Equation :=
  {newComm with
    left := restriction "x" (restriction "y" (.fvar "P"))
    right := restriction "y" (restriction "x" (.fvar "P"))}

/-- The authored language with its binders resolved and their written names kept.
`Upstream.Ambient.reduced` is its comparison view, which erases the names. -/
def presented : LanguageDef.Source :=
  match CoreReduction.present Upstream.Ambient.language with
  | .ok named => named
  | .error _ => Upstream.Ambient.language

theorem authored : presented.equations[0]? = some displayed := by decide +kernel

theorem compared : CoreReduction.compareEquation displayed = newComm := by rfl

theorem reduced_compared : Upstream.Ambient.reduced.equations[0]? = some newComm := by
  decide +kernel

theorem displays_differ : displayed.left ≠ displayed.right := by decide +kernel

def exchange : LanguageDef.Source := { LanguageDef.Source.empty "Exchange" with equations := [newComm] }

/-- `(νx)(νy) x[y[0]]` -/
def nested : Pattern := new (new (amb (.bvar 1) (amb (.bvar 0) zero)))

/-- `(νx)(νy) y[x[0]]` -/
def swapped : Pattern := new (new (amb (.bvar 0) (amb (.bvar 1) zero)))

/-- The ordinary matcher sees the same pattern on both sides. -/
theorem newComm_raw_is_identity : newComm.left = newComm.right := rfl

theorem newComm_not_raw : readsRaw newComm = false := by decide +kernel

/-- **Read through its declaration, `NewComm` exchanges the restrictions.** -/
theorem newComm_swaps : AuthoredEquation RelationEnv.empty exchange nested swapped :=
  .declared (orientation := .forward) (ambient := 0) (List.mem_singleton_self _) newComm_not_raw (by decide +kernel)

theorem nested_ne_swapped : nested ≠ swapped := by decide

/-- On the authored equation itself the output has the written order
of names and the two different argument indices. -/
def before := restriction "x" (restriction "y" (amb (.bvar 1) (amb (.bvar 0) zero)))

def after := restriction "y" (restriction "x" (amb (.bvar 0) (amb (.bvar 1) zero)))

theorem displayed_swaps :
    AuthoredEquation RelationEnv.empty presented before after :=
  .declared (orientation := .forward) (ambient := 0) (List.mem_of_getElem? authored)
    (by decide +kernel) (by decide +kernel)

theorem presented_equivalent : Equivalent RelationEnv.empty presented before after := by
  have empty : presented.equations.all (·.premises.isEmpty) := by decide +kernel
  exact literal_inclusion _ _ (fun e mem => List.isEmpty_iff.mp (List.all_eq_true.mp empty e mem))
    (.rel _ _ (.inContext .hole (.inl displayed_swaps)))

/-- The comparison view relates the two displays as well. One use of its equation
forgets the names, so the proof goes through the two unnamed terms. -/
theorem displayed_equivalent :
    Equivalent RelationEnv.empty Upstream.Ambient.reduced before after := by
  have empty : Upstream.Ambient.reduced.equations.all (·.premises.isEmpty) := by decide +kernel
  have step {source target : Pattern}
      (found : target ∈ applyEquationAt Upstream.Ambient.reduced 0 newComm .forward source) :
      Equivalent RelationEnv.empty Upstream.Ambient.reduced source target :=
    literal_inclusion _ _ (fun e mem => List.isEmpty_iff.mp (List.all_eq_true.mp empty e mem))
      (.rel _ _ (.inContext .hole (.inl (.declared (orientation := .forward) (ambient := 0)
        (List.mem_of_getElem? reduced_compared) newComm_not_raw found))))
  have first : Equivalent RelationEnv.empty Upstream.Ambient.reduced before swapped :=
    step (by decide +kernel)
  have exchanged : Equivalent RelationEnv.empty Upstream.Ambient.reduced nested swapped :=
    step (by decide +kernel)
  have last : Equivalent RelationEnv.empty Upstream.Ambient.reduced after nested :=
    step (by decide +kernel)
  have laws := (equivalentSetoid RelationEnv.empty Upstream.Ambient.reduced).iseqv
  exact laws.trans first (laws.trans (laws.symm exchanged) (laws.symm last))

#print axioms authored
#print axioms reduced_compared
#print axioms displayed_swaps
#print axioms presented_equivalent
#print axioms displayed_equivalent

/-! ## Scope extrusion -/

theorem extrusion_member : ScopedEquationControls.extrusionEquation ∈ ScopedEquationControls.language.equations :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

theorem extrusion_not_raw : readsRaw ScopedEquationControls.extrusionEquation = false := by decide +kernel

/-- **Extrusion is an equation step under an outer binder.** -/
theorem extrusion_step :
    EquationStep RelationEnv.empty ScopedEquationControls.language (.lambda none ScopedEquationControls.extrusionSource)
      (.lambda none ScopedEquationControls.extrusionTarget) :=
  .inContext (.lambda none .hole)
    (Or.inl (.declared (orientation := .forward) (ambient := 1) (source := ScopedEquationControls.extrusionSource)
      (target := ScopedEquationControls.extrusionTarget) extrusion_member extrusion_not_raw
      (by rw [ScopedEquationControls.extrusion_preserves_the_two_contexts]; exact List.mem_singleton_self _)))

/-- **And back**: the restriction widens over the independent component. -/
theorem extrusion_step_back :
    EquationStep RelationEnv.empty ScopedEquationControls.language (.lambda none ScopedEquationControls.extrusionTarget)
      (.lambda none ScopedEquationControls.extrusionSource) :=
  .inContext (.lambda none .hole)
    (Or.inl (.declared (orientation := .reverse) (ambient := 1) (source := ScopedEquationControls.extrusionTarget)
      (target := ScopedEquationControls.extrusionSource) extrusion_member extrusion_not_raw
      (by rw [ScopedEquationControls.extrusion_reverse_restores_the_two_contexts]; exact List.mem_singleton_self _)))

/-- **A component using the restricted name stays in its scope.** -/
theorem dependent_not_extruded (target : Pattern) :
    target ∉ applyEquationAt ScopedEquationControls.language 1 ScopedEquationControls.extrusionEquation .forward
      (.apply "Nu" [.lambda none (.apply "Pair"
        [.apply "Out" [.bvar 0, .bvar 1], .apply "Out" [.bvar 0, .bvar 1]])]) := by
  rw [ScopedEquationControls.dependent_component_cannot_be_extruded]
  exact List.not_mem_nil

end Mettapedia.OSLF.MeTTaIL.ReferenceStepDeclaredControls
