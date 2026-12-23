module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Admission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedRunControls
public import Mettapedia.GSLT.Dynamics.RegionObservations

/-!
# When a failed threshold test can be reused

A common plan discards a candidate on an old miss and otherwise rechecks
it. Exactness for all threshold observations is equivalent to backwards
refinement. With fewer permitted probes a strictly weaker condition can
suffice. Caching successes as well requires the converse implications.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Reuse

open Mettapedia.GSLT.Dynamics.RegionObservations
open Interface (Frames Execution)
variable {V : Type} [Preorder V]

def probes (allowed : Set V) : Family.{0,0,0} V where
  Question := allowed
  Answer _ := Prop
  read θ x := θ.val ≤ x

theorem reuse_both {V : Type} [PartialOrder V] (before after : V) :
    (probes (Set.univ : Set V)).Equivalent before after ↔ before = after := by
  constructor
  · intro h
    exact le_antisymm (Eq.mp (h ⟨before,Set.mem_univ _⟩) (le_refl before))
      (Eq.mpr (h ⟨after,Set.mem_univ _⟩) (le_refl after))
  · rintro rfl _
    rfl

variable {Obj O S : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} [DecidableEq O] {F : S → Type}
  (A : Execution X O S F) (R : A.Reading V)

def Prunes (allowed : Set V) : Prop :=
  ∀ ⦃s t⦄ (p : A.Path s t) ⦃b⦄ (σ : Hom (A.frame t) b), ∀ θ ∈ allowed,
    (θ ≤ R s (p.pull σ) ∧ θ ≤ R t σ) ↔ θ ≤ R t σ

theorem for_all :
    Prunes A R Set.univ ↔ A.Refines R := by
  constructor
  · intro h s f ok b σ
    let p : A.Path s (A.result f ok) := .cons f ok (.nil _)
    exact ((h p σ (R (A.result f ok) σ) (Set.mem_univ _)).mpr le_rfl).1
  · intro refines s t p b σ θ _
    exact ⟨And.right,fun h => ⟨h.trans (p.read_le refines σ),h⟩⟩

theorem fewer {trusted required : Set V} (h : required ⊆ trusted)
    (ok : Prunes A R trusted) : Prunes A R required :=
  fun _ _ p _ σ θ hh => ok p σ θ (h hh)

theorem one_threshold (θ : V) :
    Prunes A R {θ} ↔
      ∀ ⦃s⦄ (f : F s) (h : A.allows f) ⦃b⦄ (σ : Hom (A.frame (A.result f h)) b),
        θ ≤ R (A.result f h) σ → θ ≤ R s (X.comp σ (A.along f h)) := by
  constructor
  · intro ok s f h b σ yes
    exact ((ok (.cons f h (.nil _)) σ θ rfl).mpr yes).1
  · intro step s t p b σ k mem
    obtain rfl : k = θ := mem
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    induction p with
    | nil => exact h
    | cons f ok rest ih => exact step f ok (rest.pull σ) (ih σ h)

section Controls

open Admission GradedAdmission GradedAdmissionControls GradedRunControls
open Mettapedia.CategoryTheory.FuzzyFrame

theorem cannot_prune :
    ¬ Prunes (execution Examples.X revising) (assessment Examples.X revising) Set.univ :=
  fun ok => feedback_can_raise ((for_all ..).mp ok)

theorem faithful_blur : ∀ a x y, blurred a x y = 1 ↔ Examples.X.E x y := by
  intro a x y
  have diff : half ≠ 1 := by
    intro eq
    have e : (1 / 2 : ℝ) = 1 := congrArg Subtype.val eq
    norm_num at e
  change _ ↔ x = y
  simp [blurred,diff]

theorem five_restored :
    requiredAt Examples.X blurred 1 Examples.boundRequest five ∧
      ¬ requiredAt Examples.X blurred 1 Examples.boundRequest six := by
  refine ⟨((Admission.faithful Examples.X blurred rfl faithful_blur _ _).mpr
    Examples.guardFive_admitted).2.2, fun bad => ?_⟩
  exact Examples.guardSix_refused ((Admission.faithful Examples.X blurred rfl faithful_blur _ _).mp
    ⟨six_ready.1,six_ready.2.1,bad⟩)

end Controls
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Reuse
