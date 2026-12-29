module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TelescopeEquation
public import Mettapedia.Languages.Lean.Spec.RecursorEquations

/-!
# A recursor calculation under all its local hypotheses

For any installed family and any constructor position, the active
equation compares the actual call with the selected method applied
to the constructor fields and recursive hypotheses. Its result has
the open motive applied to precisely the constructor and indices.
This step is independent of the inversion of sort or product paths.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Layout (Request)

namespace TelescopeEquation

open Revision (familyJ Derives)
open Lean4Lean (VLevel)
open RecursorApplication (Installed)
open RecursiveCalls (binders lhs output)
open MethodApplication (rhs)

variable {t u : Theory} {r : Request} {p : Recursors.Policy} {i m : Nat} {c : Constructor}
    {df : Equation}

theorem installation (stage : Installed t r p) (more : Grows t u)
    (closed : EnvClosed u.visible u.equations) : Installed u r p :=
  ⟨stage.toData.grow more closed,fun j within => more.visible.lookup (stage.read j within)⟩

theorem at_parameters {s} (typed : t.RuleTyped df) (law : t.equations df) (permit : eqAllowed s df) :
    Derives t df.uvars s [] df.lhs df.rhs df.type := by
  obtain ⟨left,right,ty⟩ := typed.levels
  have observed : Derives t df.uvars s [] (df.lhs.instL (VLevel.params df.uvars))
      (df.rhs.instL (VLevel.params df.uvars)) (df.type.instL (VLevel.params df.uvars)) :=
    .extra law permit left right ty (fun _ used => VLevel.params_wf used) VLevel.params_length
  rwa [left.instL_params,right.instL_params,ty.instL_params] at observed

variable (stage : Installed t r p) (hit : r.d.ctors[m]? = some (i,c))
include stage hit

theorem calculation :
    let rule := p.equation r.d m i c
    Derives t rule.uvars r.safety [] rule.lhs rule.rhs rule.type ↔
      familyJ t r.safety (p.arity r.d) (binders r.d p c).reverse
        (lhs r.d p i c) (rhs r.d p m c) (output r.d p i c) := by
  have entry := List.mem_of_getElem? hit
  have left := RecursiveCalls.left stage entry
  have right := MethodApplication.right stage hit
  rw [← List.append_nil (binders r.d p c).reverse] at left right
  have result := abstraction stage.closed (RecursiveCalls.domains stage entry) left right
  rw [List.append_nil] at result
  exact result

theorem activated (law : t.equations {p.equation r.d m i c with isUnsafe := r.isUnsafe}) :
    familyJ t r.safety (p.arity r.d) (binders r.d p c).reverse
      (lhs r.d p i c) (rhs r.d p m c) (output r.d p i c) := by
  refine (calculation stage hit).mp (at_parameters (s := r.safety)
    (df := {p.equation r.d m i c with isUnsafe := r.isUnsafe}) (RecursorEquations.row stage hit) law ?_)
  intro unsafeFlag
  rw [Request.safety,show r.isUnsafe = true from unsafeFlag]
  rfl

end TelescopeEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
