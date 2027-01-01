module

public import Mettapedia.Languages.Lean.Spec.RetainedBranch
public import Mettapedia.Languages.Lean.Spec.RetainedIndexControls

/-!
# An abstract carrier with a proof wrapper

Encode a one-field proof as ∀ R : Prop, (B → R) → R. Packing applies
the continuation to the field. The projection takes R := B and the
identity continuation. A handler receives the index and the entire
proof wrapper. Equalizing the results at the two test indices would
force Prop to be a function space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RetainedIndices.Controls

open Lean4Lean Expr
open Revision (Derives)
open NatWeakHead

local notation "J" => Derives natTheory 0 _root_.Lean.DefinitionSafety.safe

def premise := Expr.forallE prop (.forallE (.bvar 0) (.bvar 1))
def exampleProof := Expr.lam prop (.lam (.bvar 0) (.bvar 0))
def cont := Expr.forallE premise (.bvar 1)
def wrapper := Expr.forallE prop (.forallE cont (.bvar 1))
def pack := Expr.lam prop (.lam cont (.app (.bvar 0) (.bvar 2)))
def project := Expr.lam wrapper (.app (.app (.bvar 0) premise) (.lam premise (.bvar 0)))

variable {Γ : List LocalDecl} {u : VLevel} {P Q : Expr}

theorem implication (hu : u.WF 0) (p : J Γ P P (.sort u))
    (q : J (.cdecl P :: Γ) Q Q prop) : J Γ (.forallE P Q) (.forallE P Q) prop :=
  .defeqDF (.sortDF (l := .imax u .zero) (l' := .zero) ⟨hu,trivial⟩ trivial VLevel.imax_zero)
    (.forallEDF p q)

theorem premise_prop (Γ : List LocalDecl) : J Γ premise premise prop :=
  implication (by decide : (VLevel.succ .zero).WF 0) (lower Γ)
    (implication (u := .zero) trivial (.bvar .zeroC) (.bvar (.succ .zeroC)))

theorem premise_proof (Γ : List LocalDecl) : J Γ exampleProof exampleProof premise :=
  .lamDF (lower Γ) (.lamDF (.bvar .zeroC) (.bvar .zeroC))

theorem continuation (Γ : List LocalDecl) : J (.cdecl prop :: Γ) cont cont prop :=
  implication (u := .zero) trivial (premise_prop _) (.bvar (.succ .zeroC))

theorem wrapper_prop (Γ : List LocalDecl) : J Γ wrapper wrapper prop :=
  implication (by decide : (VLevel.succ .zero).WF 0) (lower Γ)
    (implication (u := .zero) trivial (continuation Γ) (.bvar (.succ .zeroC)))

theorem construct (Γ : List LocalDecl) : J (.cdecl premise :: Γ) pack pack wrapper :=
  .lamDF (lower _)
    (.lamDF (continuation _) (.appDF (A := premise) (B := .bvar 2)
      (.bvar .zeroC) (.bvar (.succ (.succ .zeroC)))))

theorem projection (Γ : List LocalDecl) :
    J Γ project project (.forallE wrapper premise) :=
  .lamDF (wrapper_prop Γ)
    (.appDF (A := .forallE premise premise) (B := premise)
      (.appDF (A := prop) (B := .forallE cont (.bvar 1))
        (.bvar .zeroC) (premise_prop _))
      (.lamDF (premise_prop _) (.bvar .zeroC)))

def stage := scope [] (.succ (.succ .zero)) one wrapper
def method (i : Expr) := Expr.lam wrapper (result (.bvar 1) i.lift (.bvar 0))

theorem method_body {i : Expr} (index : J stage i i one) :
    J (.cdecl wrapper :: stage) (result (.bvar 1) i.lift (.bvar 0))
      (result (.bvar 1) i.lift (.bvar 0)) (.bvar 2) :=
  .appDF (A := wrapper) (B := .bvar 3)
    (.appDF (A := one) (B := .forallE wrapper (.bvar 4))
      (.bvar (.succ .zeroC)) (index.weak natTheory_closed (.cdecl wrapper)))
    (.bvar .zeroC)

def trial (i : Expr) (index : J stage i i one) :
    Branch natTheory 0 .safe stage (.bvar 1) (.bvar 0) i wrapper where
  proposition := wrapper
  fieldType := premise
  major := pack.inst exampleProof
  consume := method i
  project := project
  constructor := pack
  body := pack
  prop := wrapper_prop _
  proof := (construct stage).inst_cdecl natTheory_closed (premise_proof stage)
  applied := .lamDF (wrapper_prop _) (method_body index)
  projection := projection _
  intro := construct _
  payload := construct _
  computes := by
    have body := (method_body index).weakN natTheory_closed
      (LiftCtx.succ (d := .cdecl wrapper) (LiftCtx.one (d := .cdecl premise)))
    have eq := Derives.beta body (construct stage)
    have restore : (i.lift.liftN 1 1).inst pack = i.lift := by
      rw [lift,liftN_liftN_merge i 1 1 0 1 (by decide) (by decide)]
      exact inst_liftN_gap i pack 1 0 0 (by decide) (by decide)
    change J (.cdecl premise :: stage) (.app (method i).lift pack)
      (result (.bvar 1) ((i.lift.liftN 1 1).inst pack) (pack.liftN 0)) (.bvar 2) at eq
    rw [restore,liftN_zero] at eq
    exact eq

theorem different_results :
    ¬ J stage (trial prop (lower _)).call (trial arrow (function_space _)).call (.bvar 1) := by
  intro same
  apply distinct
  exact branch_indices (B := wrapper) natTheory_closed (upper []) (wrapper_prop _)
    (lower []) (function_space []) (trial prop (lower _)) (trial arrow (function_space _)) same

end Mettapedia.Languages.Lean.Spec.RetainedIndices.Controls
