module

public import Mettapedia.GSLT.Dynamics.RegionReuse
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Reuse

/-!
# Local admission of saved answers across a run

An observation is compared at the same instantiation of the final frame.
The old observation sees that instantiation pulled back along the entire
path. A policy may keep different answers for different questions. Its
greatest safe extent over arbitrary runs can be calculated using just
single admitted firings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Reuse

open Interface (Frames Execution)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Reuse

variable {Obj O S : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {X : Frames Tm Hom} [DecidableEq O] {F : S → Type}
  (A : Execution X O S F)

structure Comparison where
  start : S
  stop : S
  path : A.Path start stop
  target : Obj
  assignment : Hom (A.frame stop) target

variable {Q : Type} {Reply : Q → Type} (read : A.Reading ((q : Q) → Reply q))

def prior (i : Comparison A) := read i.start (i.path.pull i.assignment)

def present (i : Comparison A) := read i.stop i.assignment

noncomputable def policies (asked : Set Q) (cases : Set (Comparison A)) :=
  available (run (prior A read) (present A read)) (present A read)
    (observe Reply asked) cases

/-- Only observations kept by the policy must be invariant. In particular
a miss-only policy imposes no obligation on a positive answer. -/
theorem local_iff {asked : Set Q} {keep : Set (Sigma Reply)} :
    keep ∈ policies A read asked Set.univ ↔
      ∀ ⦃s⦄ (f : F s) (h : A.allows f) ⦃b⦄ (σ : Hom (A.frame (A.result f h)) b),
      ∀ q ∈ asked, (⟨q, read s (X.comp σ (A.along f h)) q⟩ : Sigma Reply) ∈ keep →
        read (A.result f h) σ q = read s (X.comp σ (A.along f h)) q := by
  unfold policies
  rw [applicable_iff]
  constructor
  · intro admits s f h b σ q hq kept
    exact admits kept hq ⟨s,_,.cons f h (.nil _),b,σ⟩ (Set.mem_univ _) rfl
  · rintro step ⟨q, a⟩ kept hq ⟨s,t,p,b,σ⟩ possible old
    clear possible
    change read s (p.pull σ) q = a at old
    change read t σ q = a
    induction p with
    | nil => exact old
    | @cons s t f h tail ih =>
      apply ih σ
      change read s (X.comp (tail.pull σ) (A.along f h)) q = a at old
      exact (step f h (tail.pull σ) q hq (old.symm ▸ kept)).trans old

section Threshold

variable {V : Type} [Preorder V] (R : A.Reading V)

def tests : A.Reading (V → Prop) := fun s _ σ θ => θ ≤ R s σ

theorem misses_iff (allowed : Set V) :
    misses V ∈ policies A (tests A R) allowed Set.univ ↔ Prunes A R allowed := by
  unfold policies
  rw [prune_iff]
  constructor
  · intro ok s t p b σ θ hθ
    exact ⟨And.right, fun now =>
      ⟨ok ⟨s,t,p,b,σ⟩ (Set.mem_univ _) θ hθ now, now⟩⟩
  · intro ok i _ θ hθ now
    exact ((ok i.path i.assignment θ hθ).mpr now).1

theorem all_misses_iff :
    misses V ∈ policies A (tests A R) Set.univ Set.univ ↔ A.Refines R :=
  (misses_iff A R _).trans (for_all A R)

theorem all_hits_iff :
    hits V ∈ policies A (tests A R) Set.univ Set.univ ↔
      ∀ ⦃s t⦄ (p : A.Path s t) ⦃b⦄ (σ : Hom (A.frame t) b), R s (p.pull σ) ≤ R t σ := by
  unfold policies
  rw [accept_iff]
  constructor
  · intro ok s t p b σ
    exact ok ⟨s,t,p,b,σ⟩ (Set.mem_univ _) _ (Set.mem_univ _) le_rfl
  · intro ok i _ θ _ old
    exact le_trans old (ok i.path i.assignment)

end Threshold

theorem all_replies_iff {V : Type} [PartialOrder V] (R : A.Reading V) :
    Set.univ ∈ policies A (tests A R) Set.univ Set.univ ↔
      ∀ ⦃s t⦄ (p : A.Path s t) ⦃b⦄ (σ : Hom (A.frame t) b), R s (p.pull σ) = R t σ := by
  unfold policies
  rw [both_iff]
  constructor
  · intro ok s t p b σ
    exact (reuse_both ..).mp (fun θ =>
      propext (ok ⟨s,t,p,b,σ⟩ (Set.mem_univ _) _ θ.property))
  · intro ok i _ θ _
    exact iff_of_eq (congrArg (θ ≤ ·) (ok i.path i.assignment))

section Controls

open GradedAdmission GradedAdmissionControls GradedRunControls
open Examples (X consumeFiring)
open Mettapedia.CategoryTheory.FuzzyFrame

noncomputable def feedback : Comparison (execution Examples.X revising) :=
  ⟨uncertain, _, .cons consumeFiring can_revise (.nil _), PUnit.unit, Examples.X.id PUnit.unit⟩

noncomputable def readings := tests (execution Examples.X revising) (assessment Examples.X revising)

theorem feedback_readings (θ : 𝕀) :
    prior _ readings feedback θ = (θ ≤ half) ∧ present _ readings feedback θ = (θ ≤ 1) := by
  let after := consumeFiring.result Examples.X uncertain
  have fresh : 0 ∉ after.present := by decide +kernel
  have eq : revising after = {nearAt half with same := fun _ _ _ => 1} := ite_eq_right fresh
  have old : revising uncertain = nearAt half := ite_eq_left (by decide)
  have now : after.knowledge = [(Examples.c 1, Examples.c 3),(Examples.c 1, Examples.c 1)] := rfl
  constructor
  · change (θ ≤ storeDegree Examples.X (revising uncertain).same (a := PUnit.unit)
      (b := PUnit.unit) (Examples.X.id PUnit.unit) uncertain.knowledge) = _
    rw [old]
    exact congrArg (θ ≤ ·) (other_storeDegree _)
  · change (θ ≤ storeDegree Examples.X (revising after).same (a := PUnit.unit)
      (b := PUnit.unit) (Examples.X.id PUnit.unit) after.knowledge) = _
    rw [eq, now, storeDegree_cons, storeDegree_cons, storeDegree_nil, one_mul, one_mul]

/-- On this actual firing, hits survive at every threshold. All replies
survive at one half. Retaining a miss at one would lose the firing. -/
theorem feedback_separation :
    hits 𝕀 ∈ policies _ readings Set.univ {feedback} ∧
    Set.univ ∈ policies _ readings {half} {feedback} ∧
    misses 𝕀 ∉ policies _ readings {1} {feedback} := by
  unfold policies
  rw [accept_iff, both_iff, prune_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro i (rfl : i = feedback) θ _ _
    rw [(feedback_readings θ).2]
    exact θ.property.2
  · rintro i (rfl : i = feedback) θ (rfl : θ = half)
    rw [(feedback_readings half).1, (feedback_readings half).2]
    exact ⟨fun _ => half.property.2, fun _ => le_rfl⟩
  · intro ok
    have impossible := ok feedback rfl 1 rfl
    rw [(feedback_readings 1).1, (feedback_readings 1).2] at impossible
    have high : (1 : ℝ) ≤ 1 / 2 := impossible le_rfl
    norm_num at high

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Reuse
