module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AppliedSpine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenDomains

/-!
# Moving a beta step past a suffix

Compare certificates for the same visible lambda prefix. A single
contraction lifted through k further applications costs k uses of
operator congruence, in addition to the contraction itself. We count
rule occurrences, not the sizes of instantiated bodies or storage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.PrefixWork

open AppliedSpine
open Mettapedia.TypeTheory.UniverseLevel (LevelOrder)

variable {H : Type} {n : Nat}

/-- A beta step at the demanded operator, with the exact number of
remaining applications crossed. No reduction of an operand. -/
inductive Move : ATm H n → ATm H n → Nat → Prop where
  | bare (b a) : Move (.app (.lamBare b) a) (ATm.inst0 a b) 0
  | written (d b a) : Move (.app (.lamTyped d b) a) (ATm.inst0 a b) 0
  | lift {f g k} (a) : Move f g k → Move (.app f a) (.app g a) (k+1)

inductive Steps : ATm H n → ATm H n → Nat → Nat → Prop where
  | stop (t) : Steps t t 0 0
  | snoc {t u v k c i} : Steps t u k c → Move u v i → Steps t v (k+1) (c+i)

variable {t u : ATm H n} {k c : Nat}

theorem Steps.lift (steps : Steps t u k c) (a : ATm H n) :
    Steps (.app t a) (.app u a) k (c+k) := by
  induction steps with
  | stop => exact .stop _
  | @snoc _ _ k c i _ last ih =>
    rw [show c+i+(k+1) = c+k+(i+1) by omega]
    exact .snoc ih (.lift _ last)

/-- An exact prefix certificate with k binder openings expands to k
ordinary contractions and k(k-1)/2 operator congruences. -/
theorem expand (p : Peel t k u) :
    ∃ c, Steps t u k c ∧ 2*c+k = k*k := by
  induction p with
  | start => exact ⟨0,.stop _,rfl⟩
  | @bare _ k _ x _ ih =>
    obtain ⟨c,path,bound⟩ := ih
    refine ⟨_, .snoc (path.lift x) (.bare _ _), ?_⟩
    rw [Nat.succ_mul k (k+1), Nat.mul_succ k k]
    omega
  | @written _ k _ _ x _ ih =>
    obtain ⟨c,path,bound⟩ := ih
    refine ⟨_, .snoc (path.lift x) (.written _ _ _), ?_⟩
    rw [Nat.succ_mul k (k+1), Nat.mul_succ k k]
    omega

variable {L : Type} [LevelOrder L] {S : Setting H L} {Γ : Ctx H n}

theorem Move.step {R : Rules H} (p : Move t u k) :
    ATm.Step R.computation R.headEq t u := by
  induction p with
  | bare => exact .betaBare _ _
  | written => exact .betaTyped _ _ _
  | lift _ _ ih => exact .congAppFun ih

theorem realization {R : Rules H} (p : Peel t k u) :
    ATm.Steps R.computation R.headEq t u := by
  obtain ⟨_,steps,price⟩ := expand p
  clear p price
  induction steps with
  | stop => exact .refl
  | snoc _ last ih => exact .tail ih (last.step (R := R))

/-- Opening a type under comparison does not enable an untyped
argument, nor does it identify different quotations. -/
theorem target (facts : FormFacts S.R S.roles) (roots : RootPreserving S.R)
    (heads : HeadPreserving S.R) (wf : CtxFormed S.R Γ) {i : H}
    (p : Peel t k u) (formed : ATyped S.R Γ t (.head i)) (level : S.R.isUniverse i)
    (v : ATm H n) : ATyped S.R Γ v t.erase ↔ ATyped S.R Γ v u.erase := by
  have eq := AEqual.of_steps facts roots heads wf (realization (R := S.R) p) formed
  have same : TypeEq S.R Γ t.erase u.erase := ⟨i,level,eq.2.2⟩
  exact ⟨fun h => ATyped.convTypeEq h same, fun h => ATyped.convTypeEq h same.symm⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.PrefixWork
