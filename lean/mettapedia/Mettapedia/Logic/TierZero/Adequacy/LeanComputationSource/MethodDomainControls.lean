module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodDomains
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservationControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingLaws

/-!
# An ignored method at a computed domain

The operator ignores the supplied method and returns an identity
function. A method returning its argument fits. Replacing it by a
method returning the type of its argument rules out every result
type, even after more applications. The two method annotations agree
with the computed domain only by beta conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains.ExampleMethod

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open EliminationInversion (empty_regular emptyInversion empty_product_domain)
open FamilyObservation.Controls (prop one empty arrow identity lower empty_type)

local notation "J" => Revision.Derives Theory.empty 0 _root_.Lean.DefinitionSafety.safe

def redex := Expr.app (.lam prop prop) empty
def required := Expr.forallE redex prop
def ignore := Expr.lam required identity
def changed := Expr.lam prop prop
def inputs : List Pair := [(redex, prop)]
def names (_ : _root_.Lean.Name) : Prop := False

theorem laws : ShapeLaws .empty 0 .safe names :=
  ShapeLaws.inactive empty_regular (emptyInversion 0 names)
    (fun ⦃_ _ _ _ _⦄ seen path => empty_product_domain seen path)

theorem reduce : J [] redex prop one :=
  .beta (B := one) (e := prop) (lower _) empty_type

theorem operator_type : J [] ignore ignore (.forallE required arrow) :=
  .lamDF (.forallEDF (reduce.trans reduce.symm) (lower _))
    (.lamDF (lower _) (.bvar .zeroC))

theorem accepts : ∃ T, J [] (.app ignore identity) (.app ignore identity) T := by
  have method : J [] identity identity arrow := .lamDF (lower _) (.bvar .zeroC)
  exact (consumes (C := prop) (D := prop) empty_regular.generation
    (fun ⦃_⦄ ctx => laws.split ctx) .initial (.inactive empty_regular.quiet)
    laws.inversion inputs operator_type method).mpr ⟨⟨Path.one reduce, trivial⟩, Path.same⟩

theorem unequal : ¬ Path .empty 0 .safe (inside [] inputs) prop one := by
  intro path
  have sort := laws.inversion.sorts (Γ := [.cdecl redex])
    (.formed .initial (reduce.trans reduce.symm)) (l := .zero) (m := .succ .zero) path
  have h := Lean4Lean.VLevel.equiv_def.mp sort []
  simp [Lean4Lean.VLevel.eval] at h

theorem refuses (args : List Expr) (y T : Expr) :
    ¬ J [] ((Expr.app ignore changed).appN args) y T := by
  have method : J [] changed changed (.forallE prop one) := .lamDF (lower _) (lower _)
  exact wrong_result (C := prop) (D := one) empty_regular.generation
    (fun ⦃_⦄ ctx => laws.split ctx) .initial (.inactive empty_regular.quiet)
    laws.inversion inputs operator_type method unequal args

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains.ExampleMethod
