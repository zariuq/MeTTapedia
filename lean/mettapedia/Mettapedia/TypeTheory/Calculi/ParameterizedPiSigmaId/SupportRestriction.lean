module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyDeclaration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.TheoremDefinitions

/-!
# Restricting the roots of forward computation

A declaration can be dropped if the surviving computations cannot
introduce its name and all initially present heads retain their rules.
The simulation lifts from roots to arbitrary finite reductions. It
does not impose a choice of head theory, calculus of indices or
declaration format.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.SupportRestriction

open Declaration.IndexedFamily
open TypedEquality (deltaComputation)
open TypedEquality.Normalization (RootComputation.union)
open Relation (ReflTransGen)

variable {Head : Type} {n : Nat} {t u : Tm Head n} {c : DeclName} {keep : DeclName → Prop}
    {H : Head → Head → Prop} {A B C D : RootComputation Head}

theorem opening {x : Tm Head n} {b : Tm Head (n+1)}
    (arg : FreeOf c x) (body : FreeOf c b) : FreeOf c (inst0 x b) := by
  apply body.substitute (substitution := subst0 x)
  intro j
  refine Fin.cases arg ?_ j
  exact fun _ => .var _

def Within (keep : DeclName → Prop) (t : Tm Head n) :=
  ∀ c, ¬ keep c → FreeOf c t

/-- Restricting the roots needs only a local simulation at supported
terms. The same condition then works under every binder. -/
theorem move (root : ∀ {k} {x y : Tm Head k},
    A.step x y → Within keep x → B.step x y)
    (step : StepCore A H t u) (initial : Within keep t) : StepCore B H t u := by
  induction step with
  | betaPi => exact .betaPi ..
  | betaSigmaFst => exact .betaSigmaFst ..
  | betaSigmaSnd => exact .betaSigmaSnd ..
  | head h => exact .head h
  | root h => exact .root (root h initial)
  | congPiDom _ ih => exact .congPiDom (ih (by intro c miss; cases initial c miss; assumption))
  | congPiCod _ ih => exact .congPiCod (ih (by intro c miss; cases initial c miss; assumption))
  | congSigmaDom _ ih => exact .congSigmaDom (ih (by intro c miss; cases initial c miss; assumption))
  | congSigmaCod _ ih => exact .congSigmaCod (ih (by intro c miss; cases initial c miss; assumption))
  | congIdTy _ ih => exact .congIdTy (ih (by intro c miss; cases initial c miss; assumption))
  | congIdLeft _ ih => exact .congIdLeft (ih (by intro c miss; cases initial c miss; assumption))
  | congIdRight _ ih => exact .congIdRight (ih (by intro c miss; cases initial c miss; assumption))
  | congLam _ ih => exact .congLam (ih (by intro c miss; cases initial c miss; assumption))
  | congAppFun _ ih => exact .congAppFun (ih (by intro c miss; cases initial c miss; assumption))
  | congAppArg _ ih => exact .congAppArg (ih (by intro c miss; cases initial c miss; assumption))
  | congPairFst _ ih => exact .congPairFst (ih (by intro c miss; cases initial c miss; assumption))
  | congPairSnd _ ih => exact .congPairSnd (ih (by intro c miss; cases initial c miss; assumption))
  | congFst _ ih => exact .congFst (ih (by intro c miss; cases initial c miss; assumption))
  | congSnd _ ih => exact .congSnd (ih (by intro c miss; cases initial c miss; assumption))
  | congRefl _ ih => exact .congRefl (ih (by intro c miss; cases initial c miss; assumption))

theorem preserve (root : ∀ {k} {x y : Tm Head k},
    A.step x y → FreeOf c x → FreeOf c y)
    (step : StepCore A H t u) (free : FreeOf c t) : FreeOf c u := by
  induction step with
  | betaPi =>
    cases free with
    | app f a =>
      cases f with
      | lam b => exact opening a b
  | betaSigmaFst | betaSigmaSnd =>
    cases free
    rename_i fields
    cases fields
    assumption
  | head => exact .head _
  | root h => exact root h free
  | _ =>
    clear root
    cases free
    constructor <;> first | assumption | (apply_assumption; assumption)

/-- For each retained head the two root relations agree locally.
A selected step cannot introduce an absent, unretained constant. -/
structure Restriction (keep : DeclName → Prop) (selected full : RootComputation Head) : Prop where
  roots : ∀ {k} {x y : Tm Head k}, Within keep x → (selected.step x y ↔ full.step x y)
  avoids : ∀ {k} {x y : Tm Head k} {a}, ¬ keep a → selected.step x y →
    FreeOf a x → FreeOf a y

namespace Restriction

theorem union (left : Restriction keep A B) (right : Restriction keep C D) :
    Restriction keep (RootComputation.union A C) (RootComputation.union B D) where
  roots h := or_congr (left.roots h) (right.roots h)
  avoids miss step free := Or.elim step (fun p => left.avoids miss p free)
                                        (fun p => right.avoids miss p free)

/-- The decision to expose a definition is local to the support of
this client. A retained definition must itself respect that support. -/
theorem expose {name : DeclName} {body : Tm Head 0} (closed : Within keep body) :
    Restriction keep (deltaComputation name body) (deltaComputation name body) where
  roots _ := Iff.rfl
  avoids := by
    rintro k x y a miss ⟨_, rfl⟩ _
    exact (closed a miss).rename Fin.elim0

theorem omitName {name : DeclName} (miss : ¬ keep name) (body : Tm Head 0) :
    Restriction keep RootComputation.empty (deltaComputation name body) where
  roots := by
    intro k x y inside
    constructor
    · exact False.elim
    rintro ⟨rfl, _⟩
    cases inside name miss
    contradiction
  avoids := by rintro _ _ _ _ _ dead; exact dead.elim

theorem step (r : Restriction keep A B) (initial : Within keep t) :
    StepCore A H t u ↔ StepCore B H t u :=
  ⟨fun p => move (fun h x => (r.roots x).mp h) p initial,
   fun p => move (fun h x => (r.roots x).mpr h) p initial⟩

theorem stays (r : Restriction keep A B) (initial : Within keep t)
    (s : StepCore A H t u) : Within keep u :=
  fun _ miss => preserve (r.avoids miss) s (initial _ miss)

/-- Agree on forward reachability, not arbitrary conversion zigzags. -/
theorem runs (r : Restriction keep A B) (initial : Within keep t) :
    ReflTransGen (StepCore A H) t u ↔ ReflTransGen (StepCore B H) t u := by
  constructor
  · intro path
    suffices Within keep u ∧ ReflTransGen (StepCore B H) t u from this.2
    induction path with
    | refl => exact ⟨initial, .refl⟩
    | tail _ s ih => exact ⟨r.stays ih.1 s, ih.2.tail ((r.step ih.1).mp s)⟩
  intro path
  suffices Within keep u ∧ ReflTransGen (StepCore A H) t u from this.2
  induction path with
  | refl => exact ⟨initial, .refl⟩
  | tail _ s ih =>
    have next := (r.step ih.1).mpr s
    exact ⟨r.stays ih.1 next, ih.2.tail next⟩

end Restriction
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.SupportRestriction
