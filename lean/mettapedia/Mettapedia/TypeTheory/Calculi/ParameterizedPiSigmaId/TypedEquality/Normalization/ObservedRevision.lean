module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ContextualSubstitutionEquality
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenDomains

/-!
# Which dependent observations survive a change of environment?

An interface is a telescope of observations, not necessarily a subset
of the variables of the world. Its slots can be arbitrary computations,
and a later slot can be evidence about an earlier one. Two implementations
can differ away from that interface. We compare computations in a common
target context, not the spelling of their quotation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality.Normalization

open UniverseLevel (LevelOrder)
variable {H L : Type} [LevelOrder L] {S : Setting H L} {R : Rules H}
  {n m k : Nat} {Γ : Ctx H n} {Δ : Ctx H m} {Θ : Ctx H k}

/-- Interpret a telescope of computations in a particular environment. -/
def observe (σ : ATm.ASub H m k) (view : ATm.ASub H n m) : ATm.ASub H n k :=
  fun i => ATm.subst σ (view i)

theorem erase_observe (σ : ATm.ASub H m k) (view : ATm.ASub H n m) :
    ATm.eraseSub (observe σ view) = subComp (ATm.eraseSub σ) (ATm.eraseSub view) := by
  funext i
  exact ATm.erase_subst σ (view i)

theorem observe_typed {σ : ATm.ASub H m k} {view : ATm.ASub H n m}
    (env : ASubstMor R Δ Θ σ) (interface : ASubstMor R Γ Δ view) :
    ASubstMor R Γ Θ (observe σ view) := by
  intro i
  rw [erase_observe, ← subst_subComp]
  exact (interface i).substitute env

/-- All supplied slots agree in the old dependent types. A client's
new type is then convertible to its old type. -/
theorem ATyped.at_equal_inputs {σ τ : ATm.ASub H n k} (valid : CtxFormed S.R Γ)
    (left : ASubstMor S.R Γ Θ σ) (right : ASubstMor S.R Γ Θ τ)
    (same : SubstEq S.R Γ Θ (ATm.eraseSub σ) (ATm.eraseSub τ))
    {t : ATm H n} {T : Tm H n} (typed : ATyped S.R Γ t T) :
    AEqual S.R Θ (ATm.subst σ t) (ATm.subst τ t) (subst (ATm.eraseSub σ) T) := by
  obtain ⟨u, hu, formed⟩ := Typed.isType (S := S) typed.erase valid
  have move : TypeEq S.R Θ (subst (ATm.eraseSub σ) T) (subst (ATm.eraseSub τ) T) :=
    ⟨u, hu, formed.functional same⟩
  refine ⟨typed.substitute left, ATyped.convTypeEq (typed.substitute right) move.symm, ?_⟩
  rw [ATm.erase_subst, ATm.erase_subst]
  exact typed.erase.functional same

/-- Clients may stop after different finite numbers of steps. A saved
answer and a fresh observation are compared at the saved interface;
the result need not be closed or in normal form. -/
def PreservesClients (R : Rules H) (Γ : Ctx H n) (Θ : Ctx H k)
    (before after : ATm.ASub H n k) : Prop :=
  ∀ {t T a b}, ATyped R Γ t T →
    ATm.Steps R.computation R.headEq (ATm.subst before t) a →
    ATm.Steps R.computation R.headEq (ATm.subst after t) b →
    AEqual R Θ a b (subst (ATm.eraseSub before) T)

/-- Slot equality is exactly what comparison of all clients can see.
Necessity uses a variable as a client, not an assumption that all
equations of the ambient environments were preserved. -/
theorem preservesClients_iff (facts : FormFacts S.R S.roles)
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    (valid : CtxFormed S.R Γ) (target : CtxFormed S.R Θ)
    {σ τ : ATm.ASub H n k}
    (left : ASubstMor S.R Γ Θ σ) (right : ASubstMor S.R Γ Θ τ) :
    PreservesClients S.R Γ Θ σ τ ↔
      SubstEq S.R Γ Θ (ATm.eraseSub σ) (ATm.eraseSub τ) := by
  constructor
  · intro stable
    exact ⟨left.erase, fun i => (stable (.var i) .refl .refl).2.2⟩
  · intro same t T a b typed earlier later
    have cross := ATyped.at_equal_inputs (S := S) valid left right same typed
    have old := AEqual.of_steps facts roots heads target earlier cross.1
    have new := AEqual.of_steps facts roots heads target later cross.2.1
    exact (old.symm.trans cross).trans new

/-- Only observations have to agree. The two environments can have
different sizes, with different terms computing the common interface. -/
theorem projected_revision_iff (facts : FormFacts S.R S.roles)
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    (valid : CtxFormed S.R Γ) (target : CtxFormed S.R Θ)
    {m' : Nat} {Δ' : Ctx H m'} {σ : ATm.ASub H m k} {τ : ATm.ASub H m' k}
    {old : ATm.ASub H n m} {new : ATm.ASub H n m'}
    (left : ASubstMor S.R Δ Θ σ) (right : ASubstMor S.R Δ' Θ τ)
    (first : ASubstMor S.R Γ Δ old) (second : ASubstMor S.R Γ Δ' new) :
    PreservesClients S.R Γ Θ (observe σ old) (observe τ new) ↔
      ∀ i, Equal S.R Θ (subst (ATm.eraseSub σ) (old i).erase)
        (subst (ATm.eraseSub τ) (new i).erase)
        (subst (ATm.eraseSub σ) (subst (ATm.eraseSub old) (Ctx.lookup Γ i))) := by
  rw [preservesClients_iff facts roots heads valid target
    (observe_typed left first) (observe_typed right second)]
  have checked := (observe_typed left first).erase
  unfold SubstEq
  rw [and_iff_right checked]
  rw [erase_observe, erase_observe]
  simp only [subComp, ATm.eraseSub_apply, subst_subComp]

end TypedEquality.Normalization
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
