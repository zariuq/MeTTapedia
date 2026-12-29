module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.WrittenDomains

/-!
# Supplying a semantic environment to a term with written domains

Inputs from the environment carry no additional lambda domains. The
annotations in the client, including those under binders, remain and
are themselves instantiated. Successive readings compose literally.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {H : Type} {n m k : Nat}

namespace ATm

def plain (σ : Sub H n m) : ASub H n m := fun i => ofTm (σ i)

def through (σ : Sub H n m) (t : ATm H n) : ATm H m :=
  subst (plain σ) t

theorem plain_erase (σ : Sub H n m) : eraseSub (plain σ) = σ :=
  funext fun i => erase_ofTm (σ i)

theorem erase_through (σ : Sub H n m) (t : ATm H n) :
    (through σ t).erase = Presentation.subst σ t.erase := by
  rw [through, erase_subst, plain_erase]

theorem rename_ofTm (ρ : Ren n m) (t : Tm H n) :
    rename ρ (ofTm t) = ofTm (Presentation.rename ρ t) := by
  induction t generalizing m <;> simp only [ofTm, rename, Presentation.rename, *]

theorem lift_plain (σ : Sub H n m) :
    liftSub (plain σ) = plain (Presentation.liftSub σ) := by
  funext i
  exact Fin.cases rfl (fun j => rename_ofTm wk (σ j)) i

theorem subst_plain (σ : Sub H n m) (t : Tm H n) :
    subst (plain σ) (ofTm t) = ofTm (Presentation.subst σ t) := by
  induction t generalizing m <;>
    simp only [ofTm, subst, Presentation.subst, lift_plain, *]
  rfl

theorem through_comp (τ : Sub H m k) (σ : Sub H n m) (t : ATm H n) :
    through τ (through σ t) = through (subComp τ σ) t := by
  simp only [through, subst_comp]
  exact congrArg (fun env => subst env t) (funext fun i => subst_plain τ (σ i))

end ATm

namespace TypedEquality

variable {Q : Rules H} {Γ : Ctx H n} {Δ : Ctx H m} {σ : Sub H n m}

theorem SubstMor.plain (typed : SubstMor Q Γ Δ σ) : ASubstMor Q Γ Δ (ATm.plain σ) := by
  intro i
  rw [ATm.plain_erase]
  exact ATyped.ofTyped (typed i)

theorem ATyped.through {t : ATm H n} {A : Tm H n} (h : ATyped Q Γ t A)
    (env : SubstMor Q Γ Δ σ) : ATyped Q Δ (ATm.through σ t) (subst σ A) := by
  simpa only [ATm.through, ATm.plain_erase] using h.substitute env.plain

/-- Erase only the annotations supplied by a substitution. In
particular, under a binder the client's written domain stays in force.
This lets a checker use the written form of imported values while
checking the client and then discharge the implementation details. -/
theorem ATyped.forget_inputs {t : ATm H n} {T : Tm H m} {inputs : ATm.ASub H n m}
    (ok : ATyped Q Δ (ATm.subst inputs t) T) :
    ATyped Q Δ (ATm.through (ATm.eraseSub inputs) t) T := by
  induction t generalizing m with
  | var i => exact ATyped.ofTyped ok.erase
  | const | head => exact ok
  | pi A B left right =>
    obtain ⟨_,_,_,da,ha,db,hb,join,le⟩ := ok.generation
    simp only [ATm.through,ATm.subst,ATm.lift_plain,← ATm.erase_liftSub]
    apply ATyped.subsume _ le
    refine .piForm (left da) ha ?_ hb join
    rw [ATm.erase_subst,ATm.plain_erase,← ATm.erase_subst]
    exact right db
  | sigma A B left right =>
    obtain ⟨_,_,_,da,ha,db,hb,join,le⟩ := ok.generation
    simp only [ATm.through,ATm.subst,ATm.lift_plain,← ATm.erase_liftSub]
    apply ATyped.subsume _ le
    refine .sigmaForm (left da) ha ?_ hb join
    rw [ATm.erase_subst,ATm.plain_erase,← ATm.erase_subst]
    exact right db
  | lamBare body ih =>
    obtain ⟨_,_,_,fn,hu,v,le⟩ := ok.generation
    simp only [ATm.through,ATm.subst,ATm.lift_plain,← ATm.erase_liftSub]
    exact ATyped.subsume (.lamBare fn hu (ih v)) le
  | lamTyped W body domain ih =>
    obtain ⟨_,_,_,_,w,hv,agree,fn,hu,v,le⟩ := ok.generation
    simp only [ATm.through,ATm.subst,ATm.lift_plain,← ATm.erase_liftSub]
    refine ATyped.subsume (.lamTyped (domain w) hv ?_ fn hu (ih v)) le
    rw [ATm.erase_subst,ATm.plain_erase,← ATm.erase_subst]
    exact agree
  | app f a left right =>
    obtain ⟨_,_,fn,arg,le⟩ := ok.generation
    have result := ATyped.appElim (left fn) (right arg)
    rw [ATm.erase_through,← ATm.erase_subst] at result
    exact ATyped.subsume result le
  | pair a b left right =>
    obtain ⟨_,_,_,ty,hu,x,y,le⟩ := ok.generation
    refine ATyped.subsume (.pairIntro ty hu (left x) ?_) le
    rw [ATm.erase_subst,ATm.plain_erase,← ATm.erase_subst]
    exact right y
  | fst x ih =>
    obtain ⟨_,_,v,le⟩ := ok.generation
    exact ATyped.subsume (.fstElim (ih v)) le
  | snd x ih =>
    obtain ⟨_,_,v,le⟩ := ok.generation
    have val := ATyped.sndElim (ih v)
    rw [ATm.erase_through,← ATm.erase_subst] at val
    exact ATyped.subsume val le
  | id A x y form first second =>
    obtain ⟨_,ty,hu,l,r,le⟩ := ok.generation
    refine ATyped.subsume (.idForm (form ty) hu ?_ ?_) le <;>
      rw [ATm.erase_subst,ATm.plain_erase,← ATm.erase_subst]
    · exact first l
    · exact second r
  | refl x ih =>
    obtain ⟨_,v,le⟩ := ok.generation
    have val := ATyped.reflIntro (ih v)
    rw [ATm.erase_through,← ATm.erase_subst] at val
    exact ATyped.subsume val le

end TypedEquality
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
