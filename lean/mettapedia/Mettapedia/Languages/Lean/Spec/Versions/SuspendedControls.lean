module

public import Mettapedia.Languages.Lean.Spec.Versions.SuspendedEvidence
public import Mettapedia.Languages.Lean.Spec.Versions.ProductControls

/-!
# An application using a child's suspended type

The polymorphic identity takes a function type and the identity at
that type. Its result checks against a parent domain. The two sides
name different loose indices with different argument arrays.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Suspended.Controls

open Products.Controls
open Mettapedia.Machines.ImageAgreement
open Expr Demand

local notation "J" => TypedDefEq true ProjGuardPolicy.strictNeverZero Env.empty (fun _ => False) 0
  _root_.Lean.DefinitionSafety.safe []

def inputs : Premises := [(typeEndo,⟨kind,#[]⟩),(self,⟨.bvar 0,#[typeEndo]⟩)]
def child := poly.appN [typeEndo,self]
def output : Image := ⟨.bvar 1,#[typeEndo,self]⟩
def parent := Expr.lam typeEndo (.bvar 0)

theorem operands : ∀ p ∈ inputs, J p.1 p.1 p.2.value := by
  intro p h
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact evidenceTyped (typeEndo,kind) List.mem_cons_self
  · exact evidenceTyped (self,typeEndo) (.tail _ List.mem_cons_self)

theorem node : issue 2 8 poly polyType inputs child (.bvar 1) = some output := by
  with_unfolding_all rfl

theorem compared :
    Images.machine.agrees 8 output.view (Binders.start (.bvar 0) #[typeEndo]) = true := by
  decide +kernel

theorem parentTyped :
    J parent parent (instantiate (.forallE (.bvar 0) (.bvar 1)) #[typeEndo]) :=
  .lamDF (evidenceTyped (typeEndo,kind) List.mem_cons_self) (.bvar .zeroC)

theorem composed : J (.app parent child) (.app parent child) typeEndo :=
  pending_child (A := .bvar 0) (B := .bvar 1) (σ := #[typeEndo])
    parentTyped polyTyped operands node compared

theorem cutoff :
    Images.machine.agrees 0 output.view (Binders.start (.bvar 0) #[typeEndo]) = false ∧
    output.consistent ⟨.bvar 0,#[typeEndo]⟩ 0 = true := by
  exact ⟨Images.machine.zero_limit _ _,(Image.agreement _ _ _).mpr rfl⟩

theorem refutations :
    (issue 1 32 poly polyType inputs child (.bvar 1)).isNone = true ∧
    (issue 2 32 poly polyType inputs child typeEndo).isNone = true ∧
    (issue 2 32 poly polyType inputs (.app child self) (.bvar 1)).isNone = true ∧
    (issue 2 32 poly polyType [(typeEndo,⟨kind,#[]⟩),(self,⟨kind,#[]⟩)] child (.bvar 1)).isNone = true ∧
    output.consistent ⟨.bvar 0,#[self]⟩ 32 = false ∧
    output.consistent ⟨.bvar 1,#[self,typeEndo]⟩ 32 = false := by
  decide +kernel

theorem under_scope :
    let a : Image := ⟨.lam (.bvar 0) (.bvar 1),#[.bvar 0]⟩
    a.consistent ⟨.lam (.bvar 0) (.bvar 1),#[]⟩ 8 = true ∧
    a.consistent ⟨.lam (.bvar 0) (.bvar 0),#[]⟩ 8 = false ∧
    a.consistent ⟨.forallE (.bvar 0) (.bvar 1),#[]⟩ 8 = false := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products.Suspended.Controls
