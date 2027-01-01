module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyTypeArgument
public import Mettapedia.Logic.TierZero.Adequacy.EliminationInversion

/-!
# Two arguments after a type parameter

For E : (A : Type) → A → A → Prop, compare E Prop X X
and E (Prop → Prop) id id, where X is the empty proposition.
The different parameters are visible at a free E. A defined E
can ignore them. At a predicate over two proofs of one proposition
even an abstract family cannot distinguish the two proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation.Controls

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open EliminationInversion (empty_regular empty_product_domain empty_sort_forallE_false)
open ProjectionWalk (Through)
open TypedProjection (Typed)

local notation "J" => Revision.Derives Theory.empty 0 _root_.Lean.DefinitionSafety.safe
local notation "Walk" => Through (Typed Theory.empty 0 _root_.Lean.DefinitionSafety.safe [])

def prop := Expr.sort .zero
def one := Expr.sort (.succ .zero)
def empty := Expr.forallE prop (.bvar 0)
def arrow := Expr.forallE prop prop
def identity := Expr.lam prop (.bvar 0)
def suffix := Expr.forallE (.bvar 0) (.forallE (.bvar 1) prop)
def family := Expr.forallE one suffix
def scope := [LocalDecl.cdecl family]

theorem lower (Γ : List LocalDecl) : J Γ prop prop one := .sortDF trivial trivial rfl

theorem upper : J [] one one (.sort (.succ (.succ .zero))) :=
  .sortDF (by decide) (by decide) rfl

theorem empty_type : J [] empty empty prop :=
  .defeqDF (.sortDF (l := .imax (.succ .zero) .zero) (l' := .zero)
    (by decide) trivial Lean4Lean.VLevel.imax_zero)
    (.forallEDF (lower _) (.bvar .zeroC))

theorem arrow_type : J [] arrow arrow one :=
  .defeqDF (.sortDF (l := .imax (.succ .zero) (.succ .zero)) (l' := .succ .zero)
    (by decide) (by decide) Lean4Lean.VLevel.imax_self)
    (.forallEDF (lower _) (lower _))

theorem id_type : J [] identity identity arrow := .lamDF (lower _) (.bvar .zeroC)

theorem tail : Returns .empty 0 .safe .zero [.cdecl one] suffix :=
  .more (u := .succ .zero) (.bvar .zeroC)
    (.more (u := .succ .zero) (.bvar (.succ .zeroC)) .stop)

theorem left (k : Nat) : Walk k (suffix.inst prop) [empty,empty] prop :=
  .enter empty_type (.enter empty_type .stop)

theorem right (k : Nat) : Walk k (suffix.inst arrow) [identity,identity] prop :=
  .enter id_type (.enter id_type .stop)

theorem abstract_family :
    ¬ J scope (call prop [empty,empty]) (call arrow [identity,identity]) prop := by
  intro same
  have move := first_type empty_regular.closed
    (predicate (u := .succ .zero) (by decide) empty_type) tail
    (fun ⦃_ _ _ _⦄ h => empty_product_domain (P := fun _ => False) .initial h)
    (lower []) arrow_type (left 1) (right 1) same
  exact empty_sort_forallE_false (P := fun _ => False) .initial move

theorem defined_family :
    J [] ((ignore family empty).appN [prop,empty,empty])
      ((ignore family empty).appN [arrow,identity,identity]) prop := by
  have all : Returns .empty 0 .safe .zero [] family := .more upper tail
  have l := all.value empty_regular.closed empty_type (k := 0)
    (.enter (lower []) (left 1))
  have r := all.value empty_regular.closed empty_type (k := 0)
    (.enter arrow_type (right 1))
  exact l.trans r.symm

def proofScope :=
  [LocalDecl.cdecl (.forallE prop suffix),.cdecl (.bvar 1),.cdecl (.bvar 0),.cdecl prop]

theorem proof_indices :
    J proofScope ((Expr.bvar 0).appN [.bvar 3,.bvar 2,.bvar 2])
      ((Expr.bvar 0).appN [.bvar 3,.bvar 1,.bvar 1]) prop := by
  have h : J proofScope (.bvar 0) (.bvar 0) (.forallE prop suffix) := .bvar .zeroC
  have P : J proofScope (.bvar 3) (.bvar 3) prop := .bvar (.succ (.succ (.succ .zeroC)))
  have a : J proofScope (.bvar 2) (.bvar 2) (.bvar 3) := .bvar (.succ (.succ .zeroC))
  have b : J proofScope (.bvar 1) (.bvar 1) (.bvar 3) := .bvar (.succ .zeroC)
  have both := Revision.Derives.proofIrrel P a b
  have start : J proofScope (.app (.bvar 0) (.bvar 3)) (.app (.bvar 0) (.bvar 3))
      (.forallE (.bvar 3) (.forallE (.bvar 4) prop)) := .appDF h P
  exact .appDF (B := prop) (.appDF start both) both

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyObservation.Controls
