module

import Mathlib.Data.List.Forall2

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSelectionAction

/-!
# Structural information at an endpoint of conversion

The outer constructor determines a shape for the type, up to a
path of conversions. A constant retains both level vectors because
the type in the constant rule is instantiated at the left vector.
A projection retains the comparison with the receiver used to
compute its field type. All judgments are in the original theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety)

namespace TypeGeneration

inductive Shape (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) : Expr → Expr → Prop
  | variableAt {i A} : LocalTyLookup Γ i A → Shape t U s Γ (.bvar i) A
  | sort {l : VLevel} : l.WF U → Shape t U s Γ (.sort l) (.sort (.succ l))
  | constant {n ci ls ms} :
      t.visible.lookup n = some ci → constAllowed s ci → ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) → (∀ l ∈ ms, l.WF U) → ls.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls ms → Shape t U s Γ (.const n ms) (ci.type.instL ls)
  | apply {f a A B} : Derives t U s Γ f f (.forallE A B) → Derives t U s Γ a a A →
      Shape t U s Γ (.app f a) (B.inst a)
  | lambda {A x B l} : Derives t U s Γ A A (.sort l) → Derives t U s (.cdecl A :: Γ) x x B →
      Shape t U s Γ (.lam A x) (.forallE A B)
  | product {A B l m} : Derives t U s Γ A A (.sort l) → Derives t U s (.cdecl A :: Γ) B B (.sort m) →
      Shape t U s Γ (.forallE A B) (.sort (.imax l m))
  | define {A v x B l} :
      Derives t U s Γ A A (.sort l) → Derives t U s Γ v v A →
      Derives t U s (.ldecl A v :: Γ) x x B → Shape t U s Γ (.letE A v x) (B.inst v)
  | projection {owner i x S A} : Selection t U s Γ owner i x S A →
      Shape t U s Γ (.proj owner i x) A
  | number (n : Nat) : t.visible.lookup natName = some natInductInfo →
      Shape t U s Γ (.lit (.natVal n)) (.const natName [])
  | text (v : String) : t.revision = .v436 →
      (∃ ci, t.visible.lookup stringName = some ci ∧ constAllowed s ci) →
      Shape t U s Γ (.lit (.strVal v)) (.const stringName [])

def Generated (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (x T : Expr) :=
  ∃ A, Shape t U s Γ x A ∧ Path t U s Γ A T

variable {t u : Theory} {U V : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {d : LocalDecl} {A B x T : Expr} {l : VLevel} {ls : List VLevel}

theorem Shape.generated (h : Shape t U s Γ x T) : Generated t U s Γ x T := ⟨_,h,.same⟩

theorem Generated.follow (h : Generated t U s Γ x A) (path : Path t U s Γ A B) :
    Generated t U s Γ x B := by
  obtain ⟨_,shape,prior⟩ := h
  exact ⟨_,shape,prior.trans path⟩

theorem Generated.cast (h : Generated t U s Γ x A) (ty : Derives t U s Γ A B (.sort l)) :
    Generated t U s Γ x B :=
  h.follow (.one ty)

theorem Shape.grow (h : Shape t U s Γ x A) (more : Revision.Grows t u) : Shape u U s Γ x A := by
  cases h with
  | variableAt atVar => exact .variableAt atVar
  | sort wf => exact .sort wf
  | constant hit safe scope valid left size eq => exact .constant (more.visible.lookup hit) safe scope valid left size eq
  | apply fn arg => exact .apply (fn.weakenTheory more) (arg.weakenTheory more)
  | lambda domain body => exact .lambda (domain.weakenTheory more) (body.weakenTheory more)
  | product domain body => exact .product (domain.weakenTheory more) (body.weakenTheory more)
  | define domain value body => exact .define (domain.weakenTheory more) (value.weakenTheory more) (body.weakenTheory more)
  | projection pick => exact .projection (pick.grow more)
  | number _ hit => exact .number _ (more.visible.lookup hit)
  | text _ rev hit =>
    obtain ⟨_,found,safe⟩ := hit
    exact .text _ (more.revision.symm.trans rev) ⟨_,more.visible.lookup found,safe⟩

theorem Generated.grow (h : Generated t U s Γ x A) (more : Revision.Grows t u) :
    Generated u U s Γ x A := by
  obtain ⟨_,shape,path⟩ := h
  exact ⟨_,shape.grow more,path.grow more⟩

theorem Shape.levels (h : Shape t U s [] x A) (keep : LevelRenaming.Permitted t U ls)
    (wf : ∀ l ∈ ls, l.WF V) : Shape t V s [] (x.instL ls) (A.instL ls) := by
  have scope : ∀ {xs : List VLevel}, ∀ l ∈ xs.map (VLevel.inst ls), l.WF V := by
    intro xs z mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact VLevel.WF.inst wf
  cases h with
  | variableAt atVar => cases atVar
  | sort => exact .sort (VLevel.WF.inst wf)
  | constant hit safe bounded _ _ size eq =>
    rw [Expr.instL_instL]
    exact .constant hit safe bounded scope scope (by simpa using size)
      (by simpa using eq.imp fun _ _ => VLevel.inst_congr_l)
  | apply fn arg =>
    rw [Expr.instL_inst]
    exact .apply (LevelRenaming.specialize keep wf fn) (LevelRenaming.specialize keep wf arg)
  | lambda domain body =>
    exact .lambda (LevelRenaming.specialize keep wf domain) (LevelRenaming.specialize keep wf body)
  | product domain body =>
    exact .product (LevelRenaming.specialize keep wf domain) (LevelRenaming.specialize keep wf body)
  | define domain value body =>
    rw [Expr.instL_inst]
    exact .define (LevelRenaming.specialize keep wf domain) (LevelRenaming.specialize keep wf value)
      (LevelRenaming.specialize keep wf body)
  | projection pick => exact .projection (pick.levels keep wf)
  | number _ hit => exact .number _ hit
  | text _ rev hit => exact .text _ rev hit

theorem Generated.levels (h : Generated t U s [] x A) (keep : LevelRenaming.Permitted t U ls)
    (wf : ∀ l ∈ ls, l.WF V) : Generated t V s [] (x.instL ls) (A.instL ls) := by
  obtain ⟨_,shape,path⟩ := h
  exact ⟨_,shape.levels keep wf,path.levels keep wf⟩

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
