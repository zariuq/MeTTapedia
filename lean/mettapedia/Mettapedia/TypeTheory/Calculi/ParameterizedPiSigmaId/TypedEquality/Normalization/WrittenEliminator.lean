module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Eliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenDomains

/-!
# Keeping the written method of a based identity elimination

A root step on erasures gives back a term without written domains. To keep
the actual method, first recover the *annotated* arguments of a declaration
from the typing of its application. The argument types are determined by
the declaration, even if the use site widened the result universe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality.Normalization

open UniverseLevel (LevelOrder)
open TelescopeAbstraction (closeType applyClosed)

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n : Nat}

/-- Supply a declaration with the written terms in a substitution, oldest first. -/
def writtenCall (c : DeclName) : {k : Nat} → Ctx H k → ATm.ASub H k n → ATm H n
  | _, .nil, _ => .const c
  | _, .snoc Θ _, σ => .app (writtenCall c Θ (fun i => σ i.succ)) (σ 0)

theorem erase_writtenCall (c : DeclName) :
    ∀ {k : Nat} (Θ : Ctx H k) (σ : ATm.ASub H k n),
      (writtenCall c Θ σ).erase = applyClosed Θ (ATm.eraseSub σ) (.const c)
  | _, .nil, _ => rfl
  | _, .snoc Θ _, σ => by
    rw [writtenCall, ATm.erase, erase_writtenCall c Θ]
    rfl

/-- Rebuild the annotated application from a declaration and a substitution
without re-inferring the argument types. -/
theorem ATyped.writtenCall_intro {R : Rules H} {Γ : Ctx H n} {c : DeclName}
    {k : Nat} {Θ : Ctx H k} {C : Tm H k} {σ : ATm.ASub H k n}
    (args : ASubstMor R Θ Γ σ)
    (fn : ATyped R Γ (.const c) (liftClosed (closeType Θ C))) :
    ATyped R Γ (writtenCall c Θ σ) (subst (ATm.eraseSub σ) C) := by
  induction Θ with
  | nil =>
    rw [subst_closed]
    exact fn
  | snoc Θ E ih =>
    have prev : ASubstMor R Θ Γ (fun i => σ i.succ) := by
      intro i
      have typed := args i.succ
      rw [Ctx.lookup_snoc_succ, subst_rename_wk] at typed
      exact typed
    have funType := ih (C := .pi E C) prev fn
    have last := args 0
    rw [Ctx.lookup_snoc_zero, subst_rename_wk] at last
    have app := ATyped.appElim funType last
    change ATyped R Γ (writtenCall c (.snoc Θ E) σ)
      (inst0 (ATm.eraseSub σ 0) (subst (liftSub (tailSub (ATm.eraseSub σ))) C)) at app
    rwa [inst0_subst_liftSub, consSub_tailSub] at app

/-- In particular, a written domain inside a method must check even when
the whole call immediately reduces to another argument. -/
theorem ATyped.writtenCall_inv (facts : FormFacts S.R S.roles)
    {Γ : Ctx H n} (formed : CtxFormed S.R Γ) {c : DeclName} :
    ∀ {k : Nat} (Θ : Ctx H k) (C : Tm H k), S.R.constantType c = some (closeType Θ C) →
      ∀ {σ : ATm.ASub H k n} {T : Tm H n}, ATyped S.R Γ (writtenCall c Θ σ) T →
        ASubstMor S.R Θ Γ σ := by
  intro k Θ
  induction Θ with
  | nil => exact fun _ _ _ _ _ i => Fin.elim0 i
  | snoc Θ E ih =>
    intro C decl σ T typing
    rw [writtenCall] at typing
    obtain ⟨A, B, fn, arg, _⟩ := typing.generation
    have earlier := ih (.pi E C) decl fn
    have prefixTyped := fn.erase
    rw [erase_writtenCall] at prefixTyped
    obtain ⟨_, _, le⟩ := Typed.telescope_inv facts formed Θ (.pi E C) decl prefixTyped
    obtain ⟨agree, _⟩ := TypeLe.pi_parts facts le (Typed.isType prefixTyped formed) formed
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ATyped S.R Γ (σ 0) (subst (ATm.eraseSub σ) (rename wk E))
      rw [subst_rename_wk]
      exact ATyped.convTypeEq arg agree.symm
    · change ATyped S.R Γ (σ j.succ) (subst (ATm.eraseSub σ) (rename wk (Ctx.lookup Θ j)))
      rw [subst_rename_wk]
      exact earlier j

/-- The order on the surface is carrier, base, motive, method, endpoint,
evidence. The six de Bruijn slots of the telescope go the other way. -/
def pathArguments (A x P d y p : ATm H n) : ATm.ASub H 6 n :=
  Fin.cases p (Fin.cases y (Fin.cases d (Fin.cases P
    (Fin.cases x (Fin.cases A Fin.elim0)))))

def writtenJ (J : DeclName) (A x P d y p : ATm H n) : ATm H n :=
  .app (.app (.app (.app (.app (.app (.const J) A) x) P) d) y) p

variable {S₀ : Setting H L} {J : DeclName} {u v : H}
  (decl : DeclaresEliminator S₀ J u v) (sub : RulesSub S₀.R S.R)
  (facts : FormFacts S.R S.roles) {Γ : Ctx H n} (formed : CtxFormed S.R Γ)
  {A x P d y p z : ATm H n} {T : Tm H n}

include decl sub facts formed

/-- Recover all six annotated arguments and the exact result before
subsumption, without assuming that the path is reflexivity. -/
theorem DeclaresEliminator.written_inv (typing : ATyped S.R Γ (writtenJ J A x P d y p) T) :
    ASubstMor S.R (elimTelescope u v) Γ (pathArguments A x P d y p) ∧
    TypeLe S.R Γ (.app (.app P.erase y.erase) p.erase) T := by
  let σ := pathArguments A x P d y p
  have call : ATyped S.R Γ (writtenCall J (elimTelescope u v) σ) T := typing
  have erased := call.erase
  rw [erase_writtenCall] at erased
  exact ⟨ATyped.writtenCall_inv facts formed _ elimBody (sub.constantType decl.declared) call,
    (Typed.telescope_inv facts formed _ elimBody (sub.constantType decl.declared) erased).2.2⟩

/-- The six judgments of the based rule are necessary and sufficient.
In particular the motive sees the proof as well as the endpoint. The
only latitude in the result type is ordinary subsumption. -/
theorem DeclaresEliminator.written_iff :
    ATyped S.R Γ (writtenJ J A x P d y p) T ↔
      ATyped S.R Γ A (.head u) ∧
      ATyped S.R Γ x A.erase ∧
      ATyped S.R Γ P (motiveType A.erase x.erase v) ∧
      ATyped S.R Γ d (.app (.app P.erase x.erase) (.refl x.erase)) ∧
      ATyped S.R Γ y A.erase ∧
      ATyped S.R Γ p (.id A.erase x.erase y.erase) ∧
      TypeLe S.R Γ (.app (.app P.erase y.erase) p.erase) T := by
  constructor
  · intro typing
    obtain ⟨args, le⟩ := decl.written_inv sub facts formed typing
    exact ⟨args 5, args 4, args 3, args 2, args 1, args 0, le⟩
  · rintro ⟨tA, tx, tP, td, ty, tp, le⟩
    have args : ASubstMor S.R (elimTelescope u v) Γ (pathArguments A x P d y p) := by
      intro i
      refine Fin.cases tp (fun i => ?_) i
      refine Fin.cases ty (fun i => ?_) i
      refine Fin.cases td (fun i => ?_) i
      refine Fin.cases tP (fun i => ?_) i
      refine Fin.cases tx (fun i => ?_) i
      exact Fin.cases tA (fun j => Fin.elim0 j) i
    have head : ATyped S.R Γ (.const J) (liftClosed (elimType u v)) :=
      ATyped.ofTyped (Derivable.mono sub decl.closed)
    exact ATyped.subsume (ATyped.writtenCall_intro (C := elimBody) args head) le

/-- Return the original method, not a reconstruction from its erasure.
Neither endpoint has to be literally the subject of reflexivity. -/
theorem DeclaresEliminator.written_beta
    (typing : ATyped S.R Γ (writtenJ J A x P d y (.refl z)) T) :
    AEqual S.R Γ (writtenJ J A x P d y (.refl z)) d T := by
  obtain ⟨_, _, motive, method, _, _, le⟩ := (decl.written_iff sub facts formed).mp typing
  obtain ⟨ez, ey⟩ := decl.endpoints facts sub formed
    (a := A.erase) (x := x.erase) (f := P.erase) (d := d.erase) (y := y.erase) (z := z.erase)
    typing.erase
  have first := Derivable.appCong (.refl motive.erase) (.symm ey)
  rw [inst0_motiveCod] at first
  have change : TypeEq S.R Γ (.app (.app P.erase x.erase) (.refl x.erase))
      (.app (.app P.erase y.erase) (.refl z.erase)) :=
    ⟨v, sub.isUniverse decl.hv, .appCong first (.reflCong (.symm ez))⟩
  have result := (ATyped.convTypeEq method change).subsume le
  exact ⟨typing, result, .root (sub.computation (decl.rule
    (a₀ := A.erase) (a₁ := x.erase) (a₂ := P.erase) (a₃ := d.erase)
    (a₄ := y.erase) (a₅ := z.erase))) typing.erase result.erase⟩

/-- Inspect the proof, leaving all five other fields in place. If it
exposes reflexivity, the original written method checks at the original
result type, even when that type still mentions the unreduced proof. -/
theorem DeclaresEliminator.written_compute
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    (typing : ATyped S.R Γ (writtenJ J A x P d y p) T)
    (path : ATm.Steps S.R.computation S.R.headEq p (.refl z)) :
    AEqual S.R Γ (writtenJ J A x P d y p) d T := by
  have under : ∀ {q}, ATm.Steps S.R.computation S.R.headEq p q →
      ATm.Steps S.R.computation S.R.headEq (writtenJ J A x P d y p) (writtenJ J A x P d y q) := by
    intro q steps
    induction steps with
    | refl => exact .refl
    | tail _ step ih => exact .tail ih (.congAppArg step)
  have exposed := AEqual.of_steps facts roots heads formed (under path) typing
  exact exposed.trans (decl.written_beta sub facts formed exposed.2.1)

end TypedEquality.Normalization
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
