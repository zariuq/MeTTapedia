module

public import Mettapedia.OSLF.Framework.WMCalculusCountingAutomorphisms

/-!
# Controls for the world-model product interpretation

An honest change of channel names acts nontrivially. Doubling counts is
natural but cannot have a natural inverse. Collapsing evidence to zero
even allows a change of scope membership. Scaling evidence on its own
already fails naturality at the binary extraction constructor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.WMCalculusProducts

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.Syntactic
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.WMCalculusSupportedContextCategory
open Mettapedia.OSLF.Framework.WMCalculusCombinedIntrinsicTransport (CombinedSignature)
open Mettapedia.OSLF.Framework.WMCalculusCombinedConcreteReading
open Mettapedia.OSLF.Framework.WMCalculusCombinedFirstOrderSemantics

variable {State Query Ev Ov Scope State' Query' Ev' Ov' Scope' : Type}
  {Γ : Ctx CombinedSignature} {s : TypeExpr} {t : Term CombinedSignature Γ s}

namespace Counting


/-- Nonzero natural maps necessarily carry the actual scope predicate,
although it was not one of the constructor equations. -/
theorem inScope_iff (f : Endomorphism) (live : multiplier f ≠ 0)
    (k : CountScope) (q : String) :
    countingCombined.inScope (f.app ScopeSort k) (f.app QuerySort q) ↔
      countingCombined.inScope k q :=
  iff_of_eq (congrArg (· = true) (scope f live k q))

def collapse : Endomorphism where
  app := maps (fun _ _ => 0) (fun _ => "") (fun _ => 0) (fun _ => 0) (fun _ _ => true)
  revise _ _ := rfl
  extract _ _ := rfl
  combine _ _ := rfl
  zero := rfl
  merge _ _ := rfl
  factor _ _ _ := rfl
  correct _ _ _ := rfl
  forget _ _ := rfl

theorem collapse_boundary :
    multiplier collapse = 0 ∧
    ¬ Function.Injective (collapse.app QuerySort) ∧
    ∃ (k : CountScope) (q : String),
      countingCombined.inScope (collapse.app ScopeSort k) (collapse.app QuerySort q) ∧
      ¬ countingCombined.inScope k q := by
  refine ⟨rfl, ?_, fun _ => false, "item", rfl, Bool.false_ne_true⟩
  intro h
  have e : ("a" : String) = "b" := h rfl
  contradiction

theorem cannot_scale_evidence_alone :
    ¬ ∃ f : Endomorphism, f.app StateSort = id ∧ f.app QuerySort = id ∧
      f.app EvidenceSort (1 : ℕ) = (2 : ℕ) := by
  rintro ⟨f, states, queries, e⟩
  have eq := state f (fun _ => 1) "item"
  rw [states, queries, multiplier, e] at eq
  contradiction

theorem double_not_iso :
    ¬ ∃ η : environments ≅ environments, η.hom = natural (scale (Equiv.refl _) 2) := by
  rintro ⟨η, eq⟩
  have one := unit_multiplier η
  rw [values, eq, Equiv.symm_apply_apply] at one
  contradiction

theorem double_effect (n : ℕ) :
    (natural (scale (Equiv.refl _) 2)).app (context [EvidenceSort])
      (singleEvidenceEnvironment n) EvidenceSort .zero = 2 * n := rfl

def swap : Equiv.Perm String := Equiv.swap "a" "b"

theorem swap_changes : relabel swap ≠ Iso.refl environments := by
  intro eq
  have e : swap "a" = "a" := by
    have h := congrArg Iso.hom eq
    let x := (Pointwise.singleValues (S := CombinedSignature) Value QuerySort).symm "a"
    exact congrArg (fun f : environments ⟶ environments =>
      f.app (context [QuerySort]) x QuerySort .zero) h
  simp [swap] at e

/-- At the ternary overlap constructor all three positions matter.
No pair of projections suffices to recover the result. -/
theorem factor_needs_three :
    (¬ ∃ f : CountState → String → ℕ, ∀ x y q, f x q = countingCombined.overlapFactor x y q) ∧
    (¬ ∃ f : CountState → String → ℕ, ∀ x y q, f y q = countingCombined.overlapFactor x y q) ∧
    (¬ ∃ f : CountState → CountState → ℕ, ∀ x y q,
      f x y = countingCombined.overlapFactor x y q) := by
  let z : CountState := fun _ => 0
  let u : CountState := fun _ => 1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact Nat.zero_ne_one ((hf u z "").symm.trans (hf u u ""))
  · rintro ⟨f, hf⟩
    exact Nat.zero_ne_one ((hf z u "").symm.trans (hf u u ""))
  · rintro ⟨f, hf⟩
    let p : CountState := fun q => if q = "a" then 1 else 0
    exact Nat.zero_ne_one ((hf p u "b").symm.trans (hf p u "a"))

end Counting

end Mettapedia.OSLF.Framework.WMCalculusProducts

