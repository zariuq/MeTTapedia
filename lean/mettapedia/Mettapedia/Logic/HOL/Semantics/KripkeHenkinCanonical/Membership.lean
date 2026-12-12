module

public import Mettapedia.Logic.HOL.Semantics.KripkeHenkin

/-!
# Canonical membership bridges

Same-world membership clauses for presented and supported presented canonical
worlds.  These lemmas provide the local algebraic bridge between deductively
closed theory membership and the formulas read by the Kripke-Henkin packaging
layer, factoring both world variants through common closed-theory and
fresh-parameter extensionality helpers.

## References

- L. Henkin, *Completeness in the Theory of Types*, Journal of Symbolic Logic
  15(2):81–91, 1950.
- S. A. Kripke, *Semantical Analysis of Intuitionistic Logic I*, in *Formal
  Systems and Recursive Functions* (J. N. Crossley & M. A. E. Dummett, eds.),
  North-Holland, 1965.
- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics*, Vol. I,
  North-Holland, 1988.
- J. Lambek and P. J. Scott, *Introduction to Higher Order Categorical Logic*,
  Cambridge University Press, 1986.
-/

@[expose] public section

namespace Mettapedia.Logic.HOL

universe u v w

variable {Base : Type u} {Const : Ty Base → Type v}

open Mettapedia.Logic.HOL.WithParams

namespace KripkeHenkin

/-! ## Shared closed-theory membership helpers -/

section SharedClosed

open ClosedTheorySet

private theorem eq_app_congr_of_closed {T : ClosedTheorySet (WithParams Const)}
    (hclosed : ∀ {φ}, ClosedTheorySet.Provable (Const := WithParams Const) T φ → φ ∈ T)
    {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {s t : ClosedTerm (WithParams Const) σ}
    (hfg : (.eq f g : ClosedFormula (WithParams Const)) ∈ T)
    (hst : (.eq s t : ClosedFormula (WithParams Const)) ∈ T) :
    (.eq (.app f s) (.app g t) : ClosedFormula (WithParams Const)) ∈ T :=
  hclosed <| ClosedTheorySet.provable_eq_trans (Const := WithParams Const)
    (ClosedTheorySet.provable_eq_app (Const := WithParams Const) s
      (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hfg))
    (ClosedTheorySet.provable_eq_appArg (Const := WithParams Const) g
      (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hst))

private theorem eq_funext_of_fresh_param_aux
    {raw carrier : ClosedTheorySet (WithParams Const)} {level : Nat}
    (hmem_iff : ∀ {φ}, φ ∈ carrier ↔ ClosedTheorySet.Provable (Const := WithParams Const) raw φ)
    (hclosed : ∀ {φ}, ClosedTheorySet.Provable (Const := WithParams Const) carrier φ → φ ∈ carrier)
    (havoids : ∀ ψ ∈ raw, ∀ (σ : Ty Base) (m k : Nat), level ≤ m →
      NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) ψ)
    {σ τ : Ty Base} {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {m k : Nat} (hm : level ≤ m)
    (hBody : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ)
      (.eq (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz))
        (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) g) (.var .vz))
        : Formula (WithParams Const) [σ]))
    (hInst :
      (.eq (.app f (.const (param σ (Nat.pair m k))))
        (.app g (.const (param σ (Nat.pair m k)))) : ClosedFormula (WithParams Const)) ∈
        carrier) :
    (.eq f g : ClosedFormula (WithParams Const)) ∈ carrier := by
  let body : Formula (WithParams Const) [σ] :=
    .eq (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz))
      (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) g) (.var .vz))
  have hInstRaw : ClosedTheorySet.Provable (Const := WithParams Const) raw
      (instantiate (Base := Base) (.const (param σ (Nat.pair m k))) body) := by
    convert hmem_iff.mp hInst using 1
    simp [body, instantiate, subst, Subst.single, weaken]
    exact ⟨instantiate_weaken (Base := Base) (Const := WithParams Const)
        (t := (.const (param σ (Nat.pair m k)) : ClosedTerm (WithParams Const) σ)) (u := f),
      instantiate_weaken (Base := Base) (Const := WithParams Const)
        (t := (.const (param σ (Nat.pair m k)) : ClosedTerm (WithParams Const) σ)) (u := g)⟩
  have hAllMem : (.all body : ClosedFormula (WithParams Const)) ∈ carrier :=
    hmem_iff.mpr <| ClosedTheorySet.provable_all_intro_fresh (Const := WithParams Const)
      (T := raw) (c := param σ (Nat.pair m k))
      (fun ψ hψ => havoids ψ hψ σ m k hm) hBody hInstRaw
  exact hclosed <| ClosedTheorySet.provable_eq_funext (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hAllMem)

private theorem eq_funext_aux
    {carrier : ClosedTheorySet (WithParams Const)} (level : Nat)
    {σ τ : Ty Base} {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    (hfresh : ∀ {m k : Nat}, level ≤ m →
      NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ)
        (.eq (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz))
          (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) g) (.var .vz))
          : Formula (WithParams Const) [σ]) →
      (.eq (.app f (.const (param σ (Nat.pair m k))))
        (.app g (.const (param σ (Nat.pair m k)))) : ClosedFormula (WithParams Const)) ∈
        carrier →
      (.eq f g : ClosedFormula (WithParams Const)) ∈ carrier)
    (hpoint :
      ∀ t : ClosedTerm (WithParams Const) σ,
        (.eq (.app f t) (.app g t) : ClosedFormula (WithParams Const)) ∈ carrier) :
    (.eq f g : ClosedFormula (WithParams Const)) ∈ carrier := by
  let body : Formula (WithParams Const) [σ] :=
    .eq (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz))
      (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) g) (.var .vz))
  let m : Nat := level + maxParam body + 1
  exact hfresh (m := m) (k := 0) (by omega)
    (noConstOccurrence_param_of_ge (Nat.pair m 0) body
      (Nat.le_trans (by omega) (Nat.left_le_pair m 0)))
    (hpoint (.const (param σ (Nat.pair m 0))))

end SharedClosed

/-! ## Canonical membership bridges

These same-world clauses are the part of the canonical truth lemma that does not
need a Kripke successor construction.  The implication, negation, and universal
converses are intentionally left to the presented-world successor lemmas.
-/

namespace CanonicalMembership

open ClosedTheorySet

variable {W : ClosedTheorySet.PresentedIntuitionisticWorld Const}

theorem top_mem (W : ClosedTheorySet.PresentedIntuitionisticWorld Const) :
    (.top : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_top (Const := WithParams Const) W.carrier)

theorem bot_not_mem (W : ClosedTheorySet.PresentedIntuitionisticWorld Const) :
    (.bot : ClosedFormula (WithParams Const)) ∉ W.carrier :=
  ClosedTheorySet.IntuitionisticWorld.bot_not_mem (W := W.toIntuitionisticWorld)

theorem and_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : φ ∈ W.carrier) (hψ : ψ ∈ W.carrier) :
    (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_and_intro (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hφ)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hψ))

theorem and_left_mem {φ ψ : ClosedFormula (WithParams Const)}
    (h : (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    φ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_and_left (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem and_right_mem {φ ψ : ClosedFormula (WithParams Const)}
    (h : (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    ψ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_and_right (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem and_iff {φ ψ : ClosedFormula (WithParams Const)} :
    (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier ↔
      φ ∈ W.carrier ∧ ψ ∈ W.carrier :=
  ⟨fun h => ⟨and_left_mem (W := W) h, and_right_mem (W := W) h⟩,
   fun h => and_mem (W := W) h.1 h.2⟩

theorem or_left_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : φ ∈ W.carrier) :
    (.or φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_or_intro_left (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hφ))

theorem or_right_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hψ : ψ ∈ W.carrier) :
    (.or φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_or_intro_right (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hψ))

theorem or_iff {φ ψ : ClosedFormula (WithParams Const)} :
    (.or φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier ↔
      φ ∈ W.carrier ∨ ψ ∈ W.carrier :=
  ⟨W.prime_or, fun h => h.elim (or_left_mem (W := W)) (or_right_mem (W := W))⟩

theorem all_elim_mem {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (t : ClosedTerm (WithParams Const) σ)
    (h : (.all φ : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    instantiate (Base := Base) t φ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_all_elim (Const := WithParams Const) t
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem ex_intro_mem {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (t : ClosedTerm (WithParams Const) σ)
    (h : instantiate (Base := Base) t φ ∈ W.carrier) :
    (.ex φ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_ex_intro (Const := WithParams Const) t
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem ex_iff {σ : Ty Base} {φ : Formula (WithParams Const) [σ]} :
    (.ex φ : ClosedFormula (WithParams Const)) ∈ W.carrier ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        instantiate (Base := Base) t φ ∈ W.carrier :=
  ⟨W.exists_witness, fun ⟨t, ht⟩ => ex_intro_mem (W := W) t ht⟩

theorem imp_mp_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hImp : (.imp φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hφ : φ ∈ W.carrier) :
    ψ ∈ W.carrier :=
  ClosedTheorySet.IntuitionisticWorld.mp (W := W.toIntuitionisticWorld) hImp hφ

theorem provable_eq_prop_intro (T : ClosedTheorySet (WithParams Const))
    {p q : ClosedFormula (WithParams Const)}
    (hpq : ClosedTheorySet.Provable (Const := WithParams Const) T (.imp p q))
    (hqp : ClosedTheorySet.Provable (Const := WithParams Const) T (.imp q p)) :
    ClosedTheorySet.Provable (Const := WithParams Const) T (.eq p q) := by
  rcases hpq with ⟨Γ₁, hΓ₁, d₁⟩
  rcases hqp with ⟨Γ₂, hΓ₂, d₂⟩
  exact ⟨Γ₁ ++ Γ₂,
    fun ξ hξ => (List.mem_append.mp hξ).elim (hΓ₁ ξ) (hΓ₂ ξ),
    ExtDerivation.eqPropI
      (ExtDerivation.mono (fun hξ => List.mem_append.mpr (.inl hξ)) d₁)
      (ExtDerivation.mono (fun hξ => List.mem_append.mpr (.inr hξ)) d₂)⟩

theorem provable_eq_prop_elim_left (T : ClosedTheorySet (WithParams Const))
    {p q : ClosedFormula (WithParams Const)}
    (hpq : ClosedTheorySet.Provable (Const := WithParams Const) T (.eq p q)) :
    ClosedTheorySet.Provable (Const := WithParams Const) T (.imp p q) :=
  let ⟨Γ, hΓ, d⟩ := hpq; ⟨Γ, hΓ, ExtDerivation.eqPropEL d⟩

theorem provable_eq_prop_elim_right (T : ClosedTheorySet (WithParams Const))
    {p q : ClosedFormula (WithParams Const)}
    (hpq : ClosedTheorySet.Provable (Const := WithParams Const) T (.eq p q)) :
    ClosedTheorySet.Provable (Const := WithParams Const) T (.imp q p) :=
  let ⟨Γ, hΓ, d⟩ := hpq; ⟨Γ, hΓ, ExtDerivation.eqPropER d⟩

theorem provable_eq_beta (T : ClosedTheorySet (WithParams Const))
    {σ τ : Ty Base} (t : ClosedTerm (WithParams Const) σ)
    (u : Term (WithParams Const) [σ] τ) :
    ClosedTheorySet.Provable (Const := WithParams Const) T
      (.eq (.app (.lam u) t) (instantiate (Base := Base) t u)) :=
  ⟨[], fun _ h => (by cases h), ExtDerivation.beta t u⟩

theorem provable_eq_eta (T : ClosedTheorySet (WithParams Const))
    {σ τ : Ty Base} (f : ClosedTerm (WithParams Const) (σ ⇒ τ)) :
    ClosedTheorySet.Provable (Const := WithParams Const) T
      (.eq (.lam (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f)
        (.var .vz))) f) :=
  ⟨[], fun _ h => (by cases h), ExtDerivation.eta f⟩

theorem eq_refl_mem {τ : Ty Base} (t : ClosedTerm (WithParams Const) τ) :
    (.eq t t : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_eq_refl (Const := WithParams Const) W.carrier t)

theorem eq_symm_mem {τ : Ty Base} {s t : ClosedTerm (WithParams Const) τ}
    (h : (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq t s : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_eq_symm (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem eq_trans_mem {τ : Ty Base} {r s t : ClosedTerm (WithParams Const) τ}
    (hrs : (.eq r s : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hst : (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq r t : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_eq_trans (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hrs)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hst))

theorem eq_app_congr_mem {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {s t : ClosedTerm (WithParams Const) σ}
    (hfg : (.eq f g : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hst : (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq (.app f s) (.app g t) : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  eq_app_congr_of_closed W.closed hfg hst

theorem eq_funext_mem_of_fresh_param {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {m k : Nat} (hm : W.level ≤ m)
    (hBody : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ)
      (.eq (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz))
        (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) g) (.var .vz))
        : Formula (WithParams Const) [σ]))
    (hInst :
      (.eq (.app f (.const (param σ (Nat.pair m k))))
        (.app g (.const (param σ (Nat.pair m k)))) : ClosedFormula (WithParams Const)) ∈
        W.carrier) :
    (.eq f g : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  eq_funext_of_fresh_param_aux Iff.rfl W.closed W.raw_avoids_future hm hBody hInst

theorem eq_funext_mem {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    (hpoint :
      ∀ t : ClosedTerm (WithParams Const) σ,
        (.eq (.app f t) (.app g t) : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq f g : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  eq_funext_aux W.level (fun hm hBody hInst => eq_funext_mem_of_fresh_param (W := W) hm hBody hInst) hpoint

theorem eq_prop_intro_mem {p q : ClosedFormula (WithParams Const)}
    (hpq : (.imp p q : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hqp : (.imp q p : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq p q : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (provable_eq_prop_intro W.carrier
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hpq)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hqp))

theorem eq_prop_elim_left_mem {p q : ClosedFormula (WithParams Const)}
    (hpq : (.eq p q : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.imp p q : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (provable_eq_prop_elim_left W.carrier
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hpq))

theorem eq_prop_elim_right_mem {p q : ClosedFormula (WithParams Const)}
    (hpq : (.eq p q : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.imp q p : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (provable_eq_prop_elim_right W.carrier
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hpq))

theorem eq_beta_mem {σ τ : Ty Base}
    (t : ClosedTerm (WithParams Const) σ) (u : Term (WithParams Const) [σ] τ) :
    (.eq (.app (.lam u) t) (instantiate (Base := Base) t u)
      : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (provable_eq_beta W.carrier t u)

theorem eq_eta_mem {σ τ : Ty Base} (f : ClosedTerm (WithParams Const) (σ ⇒ τ)) :
    (.eq (.lam (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f)
        (.var .vz))) f : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (provable_eq_eta W.carrier f)

end CanonicalMembership

/-! ## Supported canonical membership bridges -/

namespace SupportedCanonicalMembership

open ClosedTheorySet

variable {W : ClosedTheorySet.SupportedPresentedIntuitionisticWorld Const}

theorem top_mem (W : ClosedTheorySet.SupportedPresentedIntuitionisticWorld Const) :
    (.top : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_top (Const := WithParams Const) W.carrier)

theorem bot_not_mem (W : ClosedTheorySet.SupportedPresentedIntuitionisticWorld Const) :
    (.bot : ClosedFormula (WithParams Const)) ∉ W.carrier :=
  fun hbot => W.consistent (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hbot)

theorem and_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : φ ∈ W.carrier) (hψ : ψ ∈ W.carrier) :
    (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_and_intro (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hφ)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hψ))

theorem and_left_mem {φ ψ : ClosedFormula (WithParams Const)}
    (h : (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    φ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_and_left (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem and_right_mem {φ ψ : ClosedFormula (WithParams Const)}
    (h : (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    ψ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_and_right (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem and_iff {φ ψ : ClosedFormula (WithParams Const)} :
    (.and φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier ↔
      φ ∈ W.carrier ∧ ψ ∈ W.carrier :=
  ⟨fun h => ⟨and_left_mem (W := W) h, and_right_mem (W := W) h⟩,
   fun h => and_mem (W := W) h.1 h.2⟩

theorem or_left_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : φ ∈ W.carrier) :
    (.or φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_or_intro_left (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hφ))

theorem or_right_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hψ : ψ ∈ W.carrier) :
    (.or φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_or_intro_right (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hψ))

theorem or_iff {φ ψ : ClosedFormula (WithParams Const)}
    (hPair :
      ClosedTheorySet.FormulaPairAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (φ, ψ)) :
    (.or φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier ↔
      φ ∈ W.carrier ∨ ψ ∈ W.carrier :=
  ⟨W.supported_prime_or hPair, fun h => h.elim (or_left_mem (W := W)) (or_right_mem (W := W))⟩

theorem all_elim_mem {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (t : ClosedTerm (WithParams Const) σ)
    (h : (.all φ : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    instantiate (Base := Base) t φ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_all_elim (Const := WithParams Const) t
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem ex_intro_mem {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (t : ClosedTerm (WithParams Const) σ)
    (h : instantiate (Base := Base) t φ ∈ W.carrier) :
    (.ex φ : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_ex_intro (Const := WithParams Const) t
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem ex_iff {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hBody :
      ClosedTheorySet.BodyAvoidsParamLayersFromAt
        (Base := Base) (Const := Const) W.level (⟨σ, φ⟩ : Body Const)) :
    (.ex φ : ClosedFormula (WithParams Const)) ∈ W.carrier ↔
      ∃ t : ClosedTerm (WithParams Const) σ,
        instantiate (Base := Base) t φ ∈ W.carrier :=
  ⟨W.supported_exists_witness hBody, fun ⟨t, ht⟩ => ex_intro_mem (W := W) t ht⟩

theorem imp_mp_mem {φ ψ : ClosedFormula (WithParams Const)}
    (hImp : (.imp φ ψ : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hφ : φ ∈ W.carrier) :
    ψ ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_mp (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hImp)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hφ))

theorem eq_refl_mem {τ : Ty Base} (t : ClosedTerm (WithParams Const) τ) :
    (.eq t t : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_eq_refl (Const := WithParams Const) W.carrier t)

theorem eq_symm_mem {τ : Ty Base} {s t : ClosedTerm (WithParams Const) τ}
    (h : (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq t s : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_eq_symm (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) h))

theorem eq_trans_mem {τ : Ty Base} {r s t : ClosedTerm (WithParams Const) τ}
    (hrs : (.eq r s : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hst : (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq r t : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (ClosedTheorySet.provable_eq_trans (Const := WithParams Const)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hrs)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hst))

theorem eq_app_congr_mem {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {s t : ClosedTerm (WithParams Const) σ}
    (hfg : (.eq f g : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hst : (.eq s t : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq (.app f s) (.app g t) : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  eq_app_congr_of_closed W.closed hfg hst

theorem eq_funext_mem_of_fresh_param {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    {m k : Nat} (hm : W.level ≤ m)
    (hBody : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ)
      (.eq (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f) (.var .vz))
        (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) g) (.var .vz))
        : Formula (WithParams Const) [σ]))
    (hInst :
      (.eq (.app f (.const (param σ (Nat.pair m k))))
        (.app g (.const (param σ (Nat.pair m k)))) : ClosedFormula (WithParams Const)) ∈
        W.carrier) :
    (.eq f g : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  eq_funext_of_fresh_param_aux Iff.rfl W.closed W.raw_avoids_future hm hBody hInst

theorem eq_funext_mem {σ τ : Ty Base}
    {f g : ClosedTerm (WithParams Const) (σ ⇒ τ)}
    (hpoint :
      ∀ t : ClosedTerm (WithParams Const) σ,
        (.eq (.app f t) (.app g t) : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq f g : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  eq_funext_aux W.level (fun hm hBody hInst => eq_funext_mem_of_fresh_param (W := W) hm hBody hInst) hpoint

theorem eq_prop_intro_mem {p q : ClosedFormula (WithParams Const)}
    (hpq : (.imp p q : ClosedFormula (WithParams Const)) ∈ W.carrier)
    (hqp : (.imp q p : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.eq p q : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (CanonicalMembership.provable_eq_prop_intro W.carrier
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hpq)
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hqp))

theorem eq_prop_elim_left_mem {p q : ClosedFormula (WithParams Const)}
    (hpq : (.eq p q : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.imp p q : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (CanonicalMembership.provable_eq_prop_elim_left W.carrier
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hpq))

theorem eq_prop_elim_right_mem {p q : ClosedFormula (WithParams Const)}
    (hpq : (.eq p q : ClosedFormula (WithParams Const)) ∈ W.carrier) :
    (.imp q p : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (CanonicalMembership.provable_eq_prop_elim_right W.carrier
    (ClosedTheorySet.provable_of_mem (Const := WithParams Const) hpq))

theorem eq_beta_mem {σ τ : Ty Base}
    (t : ClosedTerm (WithParams Const) σ) (u : Term (WithParams Const) [σ] τ) :
    (.eq (.app (.lam u) t) (instantiate (Base := Base) t u)
      : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (CanonicalMembership.provable_eq_beta W.carrier t u)

theorem eq_eta_mem {σ τ : Ty Base} (f : ClosedTerm (WithParams Const) (σ ⇒ τ)) :
    (.eq (.lam (.app (weaken (Base := Base) (Const := WithParams Const) (σ := σ) f)
        (.var .vz))) f : ClosedFormula (WithParams Const)) ∈ W.carrier :=
  W.closed (CanonicalMembership.provable_eq_eta W.carrier f)

end SupportedCanonicalMembership

end KripkeHenkin

end Mettapedia.Logic.HOL
