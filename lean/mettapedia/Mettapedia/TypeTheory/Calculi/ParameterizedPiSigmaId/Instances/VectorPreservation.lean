module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorInversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveTelescopeSpine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativePreservation
import all Init.Prelude

/-!
# Subject reduction with constructor-indexed vectors and formed types

Recover the complete argument telescope from an observed eliminator
call. Invert the constructor at its expected family and use the recovered
length to build the recursive call. In particular no typed substitution,
result typing or equality between the two supplied indices is an input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples
open FormationSensitive TelescopeAbstraction
open VectorComputations (call goal)
open FamilyExamples (u0)

variable {n : ℕ} {Γ : Ctx Tower.Head n}

abbrev Formed {n : ℕ} : Ctx Tower.Head n → Prop := FormationSensitive.ContextFormation rulesElim
abbrev Derives {n : ℕ} : Ctx Tower.Head n → Term n → Term n → Prop := FormationSensitive.Typing rulesElim

theorem regular : UniverseRegularity rulesElim :=
  ⟨towerUniverseRegularity.head_target,towerUniverseRegularity.join_target,
   towerUniverseRegularity.cumulative_target,towerUniverseRegularity.universe_typed⟩

namespace FormedVector

theorem heads : HeadPreservation rulesElim := by
  intro n Γ head next u typed equality
  obtain ⟨newType,nextTyping,sameType,_⟩ :=
    LevelTower.HeadTyping.transport (L := ℕ) typed equality
  obtain ⟨_,uType,isU⟩ := regular.universe_typed (regular.head_target typed)
  exact .conv (.headType nextTyping) (.headType uType) isU (.rel _ _ (.head sameType))

variable {m : ℕ} {Δ : Ctx Tower.Head m} {σ : Sub Tower.Head m n} {a : Term n} {A : Term m}

theorem newest (ok : FormationSensitive.CtxMor rulesElim (.snoc Δ A) Γ (consSub a σ)) :
    Derives Γ a (subst σ A) := by
  simpa only [consSub_zero,Ctx.lookup_snoc_zero,subst_consSub_rename_wk] using ok 0

theorem rest (ok : FormationSensitive.CtxMor rulesElim (.snoc Δ A) Γ (consSub a σ)) :
    FormationSensitive.CtxMor rulesElim Δ Γ σ := ok.dropNewest

def inputs (A P z h k v : Term n) : Sub Tower.Head 6 n :=
  consSub v (consSub k (consSub h (consSub z (consSub P (consSub A Fin.elim0)))))

abbrev result : Term 6 := goal (.var 4) (.var 1) (.var 0)

theorem recover {A P z h k v T : Term n} (context : Formed Γ)
    (source : Derives Γ (call A P z h k v) T) :
    FormationSensitive.CtxMor rulesElim C6 Γ (inputs A P z h k v) ∧
    Derives Γ (call A P z h k v) (goal P k v) ∧
    (∀ x, Derives Γ x (goal P k v) → Derives Γ x T) := by
  have E := DeclarationSpine.ofObservedTelescope (R := rulesElim) (Γ := Γ) C6 result
    (inputs A P z h k v) (name := vecElim) (displayed := T) rfl source
  obtain ⟨env,spine,_,replay⟩ := DeclarationSpine.recoverTelescope regular
    Equations.package.piConversionBoundary context C6 result (inputs A P z h k v)
    (displayed := T) E source
  exact ⟨env,spine.typing,fun x result => replay result⟩

abbrev consCtx : Ctx Tower.Head 4 :=
  .snoc (.snoc (.snoc C1 (.const num)) (.var 1)) (vector (.var 2) (.var 1))

abbrev consResult : Term 4 := vector (.var 3) (.app (.const succ) (.var 2))

def consInputs (B j x xs : Term n) : Sub Tower.Head 4 n :=
  consSub xs (consSub x (consSub j (consSub B Fin.elim0)))

theorem cons_fields {A k B j x xs : Term n} (context : Formed Γ)
    (source : Derives Γ (consOf B j x xs) (vector A k)) :
    Derives Γ j (.const num) ∧ Derives Γ x B ∧ Derives Γ xs (vector B j) := by
  let values := consInputs B j x xs
  have E := DeclarationSpine.ofObservedTelescope (R := rulesElim) (Γ := Γ) consCtx consResult
    values (name := vcons) (displayed := vector A k) rfl source
  obtain ⟨env,_⟩ := DeclarationSpine.recoverTelescope regular
    Equations.package.piConversionBoundary context consCtx consResult values
    (displayed := vector A k) E source
  exact ⟨newest (rest (rest env)),newest (rest env),newest env⟩

theorem feed {f x X : Term n} {B : Term (m+1)}
    (context : Formed Γ) (func : Derives Γ f (subst σ (.pi A B)))
    (argument : Derives Γ x X) (same : Related X (subst σ A)) :
    Derives Γ (.app f x) (subst (consSub x σ) B) := by
  rw [subst_consSub]
  have app : Derives Γ f (.pi (subst σ A) (subst (liftSub σ) B)) := func
  obtain ⟨_,_,formed⟩ := app.regularity regular context
  obtain ⟨_,_,_,domain,u,_⟩ := formed.piFormation
  exact .appElim app (.conv argument domain u same)

theorem nil {A P z h k B T : Term n} (context : Formed Γ)
    (typed : Derives Γ (call A P z h k (nilOf B)) T) : Derives Γ z T := by
  obtain ⟨env,principal,again⟩ := recover context typed
  have scr : Derives Γ (nilOf B) (vector A k) := newest env
  obtain ⟨eq,idx⟩ := nil_alignment scr.toRaw
  have base : Derives Γ z (goal P (.const zero) (nilOf A)) := newest (rest (rest (rest env)))
  exact again z (base.withResultOf principal regular context (goal_congr P idx (related_nil (.symm _ _ eq))))

set_option maxHeartbeats 1300000 in
theorem cons {A P z h k B j x xs T : Term n} (context : Formed Γ)
    (typed : Derives Γ (call A P z h k (consOf B j x xs)) T) :
    Derives Γ (appSpine h [j,x,xs,call A P z h j xs]) T := by
  obtain ⟨env,principal,again⟩ := recover context typed
  have scr : Derives Γ (consOf B j x xs) (vector A k) := newest env
  obtain ⟨eq,idx,_⟩ := cons_alignment scr.toRaw
  obtain ⟨size,item,tail⟩ := cons_fields context scr
  have sameTail : Related (vector B j) (vector A j) :=
    Conv.congApp (Conv.congApp (.refl _) eq) (.refl _)
  let actual := inputs A P z h k (consOf B j x xs)
  have E := DeclarationSpine.ofObservedTelescope (R := rulesElim) (Γ := Γ) C6 result
    actual (name := vecElim) (displayed := T) rfl typed
  have before := DeclarationSpine.applyTelescope C4
    (.pi (.const num) (.pi (vector (.var 4) (.var 0)) result))
    _ E (rest (rest env))
  have callHead := feed context before.typing size (.refl _)
  have recursive := feed context callHead tail sameTail
  have method := newest (rest (rest env))
  have one := feed context method size (.refl _)
  have two := feed context one item eq
  have three := feed context two tail sameTail
  have done := feed context three recursive (.refl _)
  exact again _ (done.withResultOf principal regular context
    (goal_congr P idx (related_cons (.symm _ _ eq) j x xs)))

theorem roots : RootPreservation rulesElim := by
  intro n Γ source target T context typed step
  change VecIota source target at step
  cases step with
  | vnil => exact nil context typed
  | vcons => exact cons context typed

theorem preserves {source result T : Term n}
    (initial : FormationSensitive.Judgment rulesElim Γ source T)
    (steps : Run source result) :
    FormationSensitive.Judgment rulesElim Γ result T :=
  initial.steps_preserve regular Equations.package.piConversionBoundary
    Equations.package.sigmaConversionBoundary heads roots steps

end FormedVector

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
