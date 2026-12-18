module

public import Mettapedia.Languages.Lean.ConLecheModel.SpecSoundness

/-!
# Controls for the set semantics of the specification

One positive and one negative control for each notion of `SpecSemantics` and `SpecSoundness`,
in every model `M`:

* **Well-denotedness** (`SModel.WD`): `∀ p : Prop, p` is well denoted, its fibres being
  propositions; under a hypothesis whose value is the proof point, `∀ q : Prop, h` is not, its
  fibre being that point, which is no type.
* **Satisfaction** (`SModel.SatS`): the empty set, the false proposition, satisfies the context
  `p : Prop`; nothing satisfies the context `h : ∀ p : Prop, p`.
* **Holding** (`SModel.Holds`): the identity on proofs holds, through the core's soundness;
  `Prop ≡ Type : Type` does not, the two universes being distinct.
* **Models of an environment** (`SModel.Models`): every model models the empty environment; no
  model models the environment with the axiom `boom : ∀ p : Prop, p`, which types a closed proof
  of `∀ p : Prop, p` in the core, so the core's consistency needs its model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (DefinitionSafety)

universe u

namespace SpecSemanticsControls

variable {V : Type u} [SetTheory V] (M : SModel V)

/-! ## Well-denotedness -/

/-- **Positive control:** `∀ p : Prop, p` is well denoted: its fibres are propositions. -/
theorem wd_falseExpr (ns : List Nat) : M.WD ns [] falseExpr := by
  refine ⟨True.intro, fun x hx => ⟨True.intro, Or.inl ?_⟩⟩
  change x ∈ˢ (univ 0 : V) at hx
  change x ∈ˢ (univZero : V)
  rwa [univ_zero] at hx

/-- **Negative control:** at a valuation giving the hypothesis `h` the proof point,
`∀ q : Prop, h` is not well denoted: its fibre is the proof point, which is no type. -/
theorem not_wd_forall_proof (ns : List Nat) :
    ¬ M.WD ns [(pt : V)] (.forallE (.sort .zero) (.bvar 1)) := fun h =>
  (h.2 SetTheory.empty (empty_mem_univ 0)).2.ne_pt rfl

/-! ## Satisfaction -/

/-- **Positive control:** the false proposition `∅` satisfies the context `p : Prop`. -/
theorem satS_prop (ns : List Nat) : M.SatS ns [.cdecl (.sort .zero)] [SetTheory.empty] :=
  .cdecl .nil True.intro (IsTy_univ _) (empty_mem_univ 0)

/-- **Negative control:** nothing satisfies the context `h : ∀ p : Prop, p`. -/
theorem not_satS_false (ns : List Nat) (x : V) : ¬ M.SatS ns [.cdecl falseExpr] [x] := by
  intro h
  cases h with
  | cdecl _ _ _ hx =>
    rw [M.evalS_falseExpr] at hx
    exact not_mem_empty _ hx

/-! ## Models of an environment -/

/-- **Positive control:** every model models the empty environment without equations. -/
theorem models_empty (safety : DefinitionSafety) : M.Models Env.empty (fun _ => False) safety where
  const hc := nomatch hc
  delta hc := nomatch hc
  eqn hd := hd.elim

/-- The axiom `boom : ∀ p : Prop, p`. -/
def boomInfo : ConstInfo := .axiomInfo `boom 0 falseExpr false

/-- The environment with the axiom `boom`. -/
def boomEnv : Env := Env.empty.extend boomInfo

theorem boomEnv_lookup : boomEnv.lookup `boom = some boomInfo :=
  Env.lookup_extend_self _ _

theorem boom_allowed : constAllowed .safe boomInfo :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- **Negative control:** no model models the environment with the axiom `boom`. -/
theorem not_models_boom : ¬ M.Models boomEnv (fun _ => False) .safe := fun hM => by
  have hmem := (hM.const boomEnv_lookup boom_allowed [] rfl).2.2
  change M.const `boom [] ∈ˢ M.evalS [] [] falseExpr at hmem
  rw [M.evalS_falseExpr] at hmem
  exact not_mem_empty _ hmem

/-- The axiom `boom` is a closed proof of `∀ p : Prop, p` in the core: the consistency of the core
(`SModel.no_false_core`) needs a model of the environment. -/
theorem boom_typed (pg : ProjGuardPolicy) :
    TypedDefEq false pg boomEnv (fun _ => False) 0 .safe [] (.const `boom []) (.const `boom [])
      falseExpr :=
  .constDF (ls := []) (ls' := []) boomEnv_lookup boom_allowed (by decide) (fun _ h => nomatch h)
    (fun _ h => nomatch h) rfl .nil

/-! ## Holding -/

/-- **Positive control:** the identity on proofs, `fun (p : Prop) (x : p) => x`, holds in every
model at every universe values, by the core's soundness. -/
theorem holds_prop_id (pg : ProjGuardPolicy) (ns : List Nat) :
    M.Holds ns [] (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
      (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) :=
  SModel.holds_core (models_empty M .safe) envClosed_empty ns (positive_control_prop_id pg)

/-- **Negative control:** `Prop ≡ Type : Type` holds in no model: the two universes differ. -/
theorem not_holds_prop_type (ns : List Nat) :
    ¬ M.Holds ns [] (.sort .zero) (.sort (.succ .zero)) (.sort (.succ .zero)) := fun h => by
  have he := (h [] .nil).2.2.2.2.1
  change (univ 0 : V) = univ (0 + 1) at he
  exact absurd (univ_injective he) (by omega)

end SpecSemanticsControls

end Mettapedia.Languages.Lean.ConLecheModel
