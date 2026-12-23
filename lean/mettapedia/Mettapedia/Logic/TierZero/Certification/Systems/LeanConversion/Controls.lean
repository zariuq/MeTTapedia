module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion.Telescope
public import Mettapedia.Languages.Lean.Spec.CheckControls
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.Versions.RecursorObservationControls

/-! # Separating conversion controls

A failed bounded check is only an observation of that search. The
disabled projection control instead excludes every answer of the
permission-aware interpretation. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open ProofLanguage


open CheckControls
open Revision.HistoryControls
open Value

def localCase (Γ : List LocalDecl) (U : Nat := 0) : Context :=
  ⟨Env.empty,.strictNeverZero,[],U,.safe,Γ⟩

instance (c : Context) (b n : Nat) (x y T : Expr) : Decidable (c.accepts b n x y T) :=
  decidable_of_iff _ (c.accepts_iff b n x y T).symm

theorem same_proposition :
    (localCase [.cdecl (.bvar 1),.cdecl (.bvar 0),.cdecl (.sort .zero)]).accepts 0 24
      (.bvar 0) (.bvar 1) (.bvar 2) := by
  apply (Context.accepts_iff ..).mpr
  exact irrel_checked .strictNeverZero

theorem different_propositions :
    ¬ (localCase [.cdecl (.bvar 1),.cdecl (.bvar 1),.cdecl (.sort .zero),
       .cdecl (.sort .zero)]).accepts 0 24 (.bvar 0) (.bvar 1) (.bvar 2) := by
  decide +kernel

theorem eta_domain :
    let A := Expr.sort .zero
    let B := Expr.sort (.succ .zero)
    let f := Expr.forallE A A
    let c := localCase [.cdecl f]
    c.accepts 0 24 (.lam A (.app (.bvar 1) (.bvar 0))) (.bvar 0) f ∧
    ¬ c.accepts 0 24 (.lam B (.app (.bvar 1) (.bvar 0))) (.bvar 0) f := by
  decide +kernel

theorem parameter_scope :
    let e := Expr.sort (.param 0)
    let T := Expr.sort (.succ (.param 0))
    (localCase [] 1).accepts 0 4 e e T ∧ ¬ (localCase [] 0).accepts 0 4 e e T := by
  decide +kernel

theorem local_escape :
    (localCase [.cdecl (.sort .zero)]).accepts 0 4 (.bvar 0) (.bvar 0) (.sort .zero) ∧
    ¬ (localCase []).accepts 0 4 (.bvar 0) (.bvar 0) (.sort .zero) := by
  decide +kernel

theorem missing_constant :
    let e := Expr.const `Unregistered []
    ¬ (localCase []).accepts 0 4 e e (.sort .zero) := by
  decide +kernel

theorem prop_field :
    let e := Expr.proj `PBox 0 (.bvar 0)
    let c : Context := ⟨pboxEnv,.strictNeverZero,[],0,.safe,[.cdecl (.const `PBox [])]⟩
    ¬ c.accepts 0 24 e e tNat := by
  intro e c accepted
  have found := (c.accepts_iff ..).mp accepted
  obtain ⟨_,h⟩ := Res.isOk_eq_true found
  obtain ⟨A,hA,_⟩ := Res.bind_eq_ok h
  have absent := pbox_proj_refused .strictNeverZero
  unfold synth chk at absent
  have : c.arithmetic 0 = [] := by unfold c Context.arithmetic pboxEnv; rw [Env.foldl_extend_empty]; decide +kernel
  change Check.run true c.guard c.env c.rules (c.arithmetic 0) 0 .safe 24
    (.synth c.locals e e) = .ok A at hA
  rw [this] at hA
  have bad : (none : Option Expr) = some A := absent.symm.trans (congrArg Res.toOption hA)
  cases bad

theorem disabled_field {p : Pattern} {y T : Expr}
    (steps : Relation.ReflTransGen (Rewrites definition) query p) :
    let m := (Permissions.operations (admitted (wrap plain)) 1 .safe wCtx).model
    T ∉ (eval m (stateValuation m) [term project,term y] p).types := by
  intro m found
  exact no_field (Permissions.licensed _ _ _ _ steps found)

theorem no_small_equation {df : Mettapedia.Languages.Lean.Spec.Equation} :
    ¬ (admitted Revision.Controls.natSmall).equations df :=
  fun h => small_stuck.2 ⟨df,h⟩

theorem major_demand :
    Release.v436.revision = Release.v437.revision ∧
    Release.v436.demand .zero ≠ Release.v437.demand .zero ∧
    Release.v437.demand .zero = Release.v438.demand .zero := by
  decide +kernel

end Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
