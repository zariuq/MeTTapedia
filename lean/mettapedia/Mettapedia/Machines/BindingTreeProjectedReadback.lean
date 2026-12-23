module

public import Mettapedia.Machines.BindingTreeSupport
public import Mettapedia.Machines.ProjectedReadback

/-!
# Binding-tree specialization of projected-key readback caching

Connects `Mettapedia.Machines.BindingTreeSupport` directly to
`Mettapedia.Machines.Projected.Observation` (`ProjectedReadback.lean`):
for any lane map `lane : Lane Nat`, binding tree `t : Term H`, and frame width `n`,
`word lane 0 t` induces a valid `Projected.Observation` for simultaneous binder
opening `fill`, so `Projected.Observation.readWith_eq` gives exact readback cache
soundness on arbitrary binding-tree signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BindingTreeProjectedReadback

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Machines.SupportWord
open Mettapedia.Machines.Projected

variable {H : Type}

/-- Simultaneous binder opening of `t` at frame `ρ : Fin n → Term H`,
    with `ρ ⟨0, _⟩` as the most recent binding (`slots` index `0`). -/
def fillFrame {n : Nat} (t : Term H) (ρ : Fin n → Term H) : Term H :=
  fill ((List.finRange n).map ρ) 0 t

/-- `word lane 0 t` yields a sound `Projected.Observation` for `fillFrame t`. -/
def observation (lane : Lane Nat) (t : Term H) (n : Nat) :
    Observation (Term H) (Term H) n where
  use i := (word lane 0 t).getLsbD (lane i.val).val
  read := fillFrame t
  agrees ρ σ h := by
    unfold fillFrame
    rw [fill, fill, underBinders_zero, underBinders_zero]
    apply agree
    intro i huse
    simp only [slots, List.length_map, List.length_finRange]
    by_cases hi : i < n
    · have hcov : (word lane 0 t).getLsbD (lane i).val = true :=
        covered lane 0 t i (by simpa using huse)
      have hρ := h ⟨i, hi⟩ hcov
      simp [hi, hρ]
    · have hge_ρ : ((List.finRange n).map ρ)[i]? = none :=
        List.getElem?_eq_none (by simp; omega)
      have hge_σ : ((List.finRange n).map σ)[i]? = none :=
        List.getElem?_eq_none (by simp; omega)
      rw [hge_ρ, hge_σ]

/-- Soundness of projected-key readback caching on arbitrary binding trees,
    inherited directly from `Projected.Observation.readWith_eq`. -/
theorem readWith_fillFrame [DecidableEq (Term H)]
    (lane : Lane Nat) (t : Term H) {n : Nat}
    {entry : Option (Row (Term H) (Term H))}
    (hOrigin : (observation lane t n).Origin entry)
    (ρ : Fin n → Term H) :
    (observation lane t n).readWith entry ρ = fillFrame t ρ :=
  (observation lane t n).readWith_eq hOrigin ρ

end Mettapedia.Machines.BindingTreeProjectedReadback
