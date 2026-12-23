module

public import Mettapedia.Languages.Lean.Spec.AdmissionErasure
public import Mettapedia.Languages.Lean.Spec.EnvironmentViews
public import Mettapedia.Languages.Lean.ConLecheModel.TypedSpecSoundness

/-!
# Hiding a proof and hiding a value

* Hiding the proof of a theorem loses nothing: the theorem still equals its proof
  (`hidden_proof_unfolds`).
* Hiding the value of a definition loses the equation with that value
  (`hidden_value_is_lost`, relative to ω inaccessible cardinals). The hidden constant could just as
  well be another proposition.
-/

open Lean (DefinitionSafety)
open Lean4Lean Mettapedia.Languages.Lean.Spec

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.ViewControls

universe u

/-- `False → False`, for `False := ∀ p : Prop, p`. -/
def falseToFalse : Expr := .forallE falseExpr falseExpr

/-- The identity on proofs of `False`. -/
def idFalse : Expr := .lam falseExpr (.bvar 0)

theorem falseExpr_prop {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} (Γ : List LocalDecl) :
    TypedHasType false pg E eqs 0 .safe Γ falseExpr (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax (.succ .zero) .zero) (l' := .zero) ⟨trivial, trivial⟩ trivial VLevel.imax_zero)
    (.forallEDF (.sortDF trivial trivial rfl) (.bvar .zeroC))

theorem falseToFalse_prop {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} :
    TypedHasType false pg E eqs 0 .safe [] falseToFalse (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero) ⟨trivial, trivial⟩ trivial VLevel.imax_zero)
    (.forallEDF (falseExpr_prop _) (falseExpr_prop _))

theorem idFalse_typed {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} :
    TypedHasType false pg E eqs 0 .safe [] idFalse falseToFalse :=
  .lamDF (falseExpr_prop _) (.bvar .zeroC)

/-- One theorem, `t : False → False := fun h => h`. -/
def theoremEnv : Env := Env.empty.extend (.thmInfo `t 0 falseToFalse idFalse)

theorem theoremEnv_admitted (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedEnvExt false pg policy (Env.empty, fun _ => False) (theoremEnv, fun _ => False) :=
  .step (.refl _) (.addThm `t 0 falseToFalse idFalse .zero rfl (by simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName])
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    falseToFalse_prop rfl idFalse_typed)

/-- **Positive control:** with its proof hidden, the theorem still equals it. -/
theorem hidden_proof_unfolds (pg : ProjGuardPolicy) :
    TypedDefEq false pg theoremEnv.hideProofs (fun _ => False) 0 .safe []
      (.const `t []) idFalse falseToFalse :=
  (typedDefEq_hideProofs_iff (fun _ h => by cases h) (theoremEnv_admitted pg {})).mpr
    (.delta (ci := .thmInfo `t 0 falseToFalse idFalse) (ls := []) (Env.lookup_extend_self _ _)
      ⟨nofun, nofun⟩ rfl ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨⟨trivial, trivial⟩, trivial⟩ (by simp) rfl)

/-- One definition, `p : Prop := value`. -/
def definitionEnv (value : Expr) : Env :=
  Env.empty.extend (.defnInfo `p 0 (.sort .zero) value .safe)

/-- The same constant with its value hidden. -/
def hiddenEnv : Env := Env.empty.extend (.axiomInfo `p 0 (.sort .zero) false)

theorem hiddenEnv_view (value : Expr) : hiddenEnv.View (definitionEnv value) := by
  intro c shown found
  rcases Env.lookup_extend_cases found with rfl | none
  · have here : c = `p := by
      by_contra other
      exact absurd ((Env.lookup_extend_ne _ _ other).symm.trans found) nofun
    subst here
    exact ⟨_, Env.lookup_extend_self _ _, .statement (ci := .defnInfo `p 0 (.sort .zero) value .safe) `p false
      fun _ _ => ⟨nofun, nofun⟩⟩
  · cases none

theorem definitionEnv_unfolds {pg : ProjGuardPolicy} {value : Expr} (scope : value.LevelWF 0) :
    TypedDefEq false pg (definitionEnv value) (fun _ => False) 0 .safe []
      (.const `p []) value (.sort .zero) := by
  have unfolds := TypedDefEq.delta (ext := false) (pg := pg) (eqs := fun _ => False) (U := 0) (safety := .safe)
    (Γ := []) (E := definitionEnv value) (ci := .defnInfo `p 0 (.sort .zero) value .safe) (ls := [])
    (Env.lookup_extend_self _ _) ⟨nofun, nofun⟩ rfl trivial scope (by simp) rfl
  rwa [show value.instL [] = value from scope.instL_params] at unfolds

/-- `p : Prop := False → False` is consistent. -/
theorem definitionEnv_consistent (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) :
    ¬ ∃ e, TypedHasType false pg (definitionEnv falseToFalse) (fun _ => False) 0 .safe [] e falseExpr := by
  obtain ⟨value, type, erased, sort, typed⟩ := typed_erase (EnvSim.empty .safe)
    (falseToFalse_prop (pg := pg) (E := Env.empty) (eqs := fun _ => False))
  obtain ⟨_, _, sort', succ, typed'⟩ := typed_erase (EnvSim.empty .safe)
    (show TypedHasType false pg Env.empty (fun _ => False) 0 .safe [] (.sort .zero) (.sort (.succ .zero)) from
      .sortDF trivial trivial rfl)
  cases sort; cases sort'; cases succ
  obtain ⟨venv, added, -, sim, -⟩ :=
    IsErasure.extend_delta (ci := .defnInfo `p 0 (.sort .zero) falseToFalse .safe)
      (IsErasure.empty .safe) rfl ⟨nofun, nofun⟩ rfl rfl erased ⟨_, typed'⟩ typed
  exact typedSpec_consistent_of_omegaInaccessibles hω
    (fun {_} => .def_ (ci := ⟨⟨⟨0, .sort .zero⟩, `p⟩, value⟩) .empty (by simp [VModel.NotReserved]) typed added) sim

/-- **Negative control:** with its value hidden, a definition no longer equals it. -/
theorem hidden_value_is_lost (hω : OmegaInaccessibles.{u}) (pg : ProjGuardPolicy) :
    TypedDefEq false pg (definitionEnv falseExpr) (fun _ => False) 0 .safe []
        (.const `p []) falseExpr (.sort .zero) ∧
      ¬ TypedDefEq false pg hiddenEnv (fun _ => False) 0 .safe []
        (.const `p []) falseExpr (.sort .zero) := by
  refine ⟨definitionEnv_unfolds ⟨trivial, trivial⟩, fun hidden => ?_⟩
  have shown := hidden.ofView (hiddenEnv_view falseToFalse) fun _ h => h
  have unfolds := definitionEnv_unfolds (pg := pg) (value := falseToFalse)
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  exact definitionEnv_consistent hω pg ⟨_, .defeqDF (unfolds.symm.trans shown) idFalse_typed⟩

end Mettapedia.Languages.Lean.ConLecheModel.ViewControls
