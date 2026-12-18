module

public import Mettapedia.GSLT.Termination.Hostings
public import Mettapedia.GSLT.Termination.Filtered
public import Mathlib.Order.ULift

/-!
# The compiled soup program under growth of its reactions

A soup presentation gains reactions stage by stage, with a fixed bag former and similarity
(`GrowingReactions`). Each stage is compiled by the soup compiler and hosted by `soupHosting`.
The source states and the compiled states do not depend on the reactions, so both families form
diagrams whose maps are the identity on states (`sourceDiagram`, `targetDiagram`); the compiled
step only grows because the compiled program only grows (`compile_support_mono`).

The hostings form a stagewise correspondence (`hostings`). Their potential, the total weight of
the values of a state, does not mention the reactions, so transport leaves it unchanged
(`compatibleRank`). Hence **the realized compiled program is termination exact for the realized
soup semantics** (`realization_terminationExact`), for every growing family of admissible
presentations.

The reflective calculus grows this way from no reaction to communication (`rhoReactions`,
`rho_growth_terminationExact`).

The soup semantics has its states in `Type` and the compiled states in `Type 1`; the source is
lifted (`lift`, a bijective step cover, `lift_cover`) and the stages are indexed by `ULift ℕ`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination.GrowingSoup

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Compilation.Hosting.Soup
open Mettapedia.GSLT.Termination.Filtered
open Mettapedia.GSLT.Ultrainfinite (StepCover)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation
  (succ_mono)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax (Program)

/-! ## Lifting a theory one universe up -/

/-- The same theory with its states lifted to `Type 1`. -/
def lift (S : GSLT.{0}) : GSLT.{1} where
  Term := ULift.{1} S.Term
  equations := ⟨fun a b => S.Equiv a.down b.down,
    ⟨fun _ => S.equations.iseqv.refl _, fun same => S.equations.iseqv.symm same,
      fun first second => S.equations.iseqv.trans first second⟩⟩
  rewrites a b := S.Step a.down b.down
  rewrites_resp_left := by
    intro t t' u same step
    obtain ⟨u', step', same'⟩ := S.rewrites_resp_left same step
    exact ⟨⟨u'⟩, step', same'⟩
  rewrites_resp_right := fun step same => S.rewrites_resp_right step same

/-- **Lifting is a bijective step cover**; termination is unchanged. -/
theorem lift_cover (S : GSLT.{0}) : StepCover S (lift S) ULift.up where
  mapStep := fun step => step
  liftStep := fun {_ z} step => ⟨z.down, step, rfl⟩

/-- A weak correspondence from a theory in `Type` read on its lift. -/
def liftedCorrespondence {S : GSLT.{0}} {T : GSLT.{1}} (W : WeakCorrespondence S T) :
    OperationalCorrespondence (lift S) T where
  related a t := W.related a.down t
  readStep := by
    intro a t t' here step
    rcases W.toCorrespondence.readStep here step with same | ⟨b, sourceStep, there⟩
    · exact .inl same
    · exact .inr ⟨⟨b⟩, sourceStep, there⟩
  forward := fun here step => W.toCorrespondence.forward here step

theorem liftedCorrespondence_positive {S : GSLT.{0}} {T : GSLT.{1}} (W : WeakCorrespondence S T) :
    PositiveImplementation (liftedCorrespondence W).related :=
  fun here step => Hostings.WeakCorrespondenceExactness.positive W here step

theorem liftedCorrespondence_ranked {S : GSLT.{0}} {T : GSLT.{1}} (W : WeakCorrespondence S T) :
    RankedReadback (liftedCorrespondence W).toOperationalReadback (fun a t => W.potential a.down t) := by
  intro a t t' here step
  rcases Hostings.WeakCorrespondenceExactness.rankedReadback W here step with silent | ⟨b, sourceStep, there⟩
  · exact .inl silent
  · exact .inr ⟨⟨b⟩, sourceStep, there⟩

/-! ## Stages -/

/-- Stages, in the universe of compiled states. -/
abbrev Stage : Type 1 := ULift.{1} ℕ

instance : IsDirectedOrder Stage :=
  ⟨fun a b => ⟨⟨max a.down b.down⟩, le_max_left a.down b.down, le_max_right a.down b.down⟩⟩

instance : IsFiltered Stage := isFiltered_of_directed_le_nonempty Stage

variable {S : Mettapedia.OSLF.Binding.Signature} (F : BagFormer S) (K : Similarity S)

/-- **Reactions that only grow.** -/
structure GrowingReactions where
  reactionsAt : ℕ → List (Reaction S F.proc)
  grows : ∀ {n m : ℕ}, n ≤ m → ∀ x ∈ reactionsAt n, x ∈ reactionsAt m

variable {F} (R : GrowingReactions F)

/-- The presentation at a stage. -/
def presentation (n : ℕ) : Presentation S where
  former := F
  reactions := R.reactionsAt n
  similarity := K

theorem reacts_mono {n m : ℕ} (le : n ≤ m) {before after : Multiset (presentation K R n).MemberClass}
    (reacts : (presentation K R n).Reacts before after) : (presentation K R m).Reacts before after := by
  cases reacts with
  | mk r member h rest =>
      exact Presentation.Reacts.mk (P := presentation K R m) r (R.grows le r member) h rest

theorem compile_support_mono {n m : ℕ} (le : n ≤ m) :
    (compile (presentation K R n)).support ⊆ (compile (presentation K R m)).support := by
  intro r inside
  rw [Program.mem_support, mem_compile] at inside ⊢
  rcases inside with ⟨x, member, rfl⟩ | structural
  · exact .inl ⟨x, R.grows le x member, rfl⟩
  · exact .inr structural

/-- The soup semantics of the stages, lifted. -/
def sourceDiagram : Stage ⥤ OperationalTheory.{1} where
  obj n := ⟨lift (soupSource (presentation K R n.down))⟩
  map {n m} f :=
    { mapTerm := fun a => ⟨a.down⟩
      mapEquiv := fun same => same
      mapStep := by
        have le : n ≤ m := leOfHom f
        rintro a b ⟨u, w, sameU, sameW, reacts⟩
        exact ⟨u, w, sameU, sameW, reacts_mono K R le reacts⟩ }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

/-- The compiled programs of the stages. -/
def targetDiagram : Stage ⥤ OperationalTheory.{1} where
  obj n := ⟨soupTarget (presentation K R n.down)⟩
  map {n m} f :=
    { mapTerm := id
      mapEquiv := fun same => same
      mapStep := fun step =>
        succ_mono (compile_support_mono K R (show n ≤ m from leOfHom f)) step }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

/-! Reading a state does not mention the reactions. -/

theorem reads_iff {n m : ℕ} {s : SoupState S} {value : ℕ → ClosedTerm S F.proc} :
    (presentation K R n).Reads s value ↔ (presentation K R m).Reads s value :=
  ⟨fun reads => ⟨reads.solvable, reads.determined⟩, fun reads => ⟨reads.solvable, reads.determined⟩⟩

theorem hosts_iff {n m : ℕ} {a : (soupSource (presentation K R n)).Term} {s : SoupState S} :
    (presentation K R n).Hosts a s ↔ (presentation K R m).Hosts a s := by
  constructor
  · rintro ⟨u, same, value, reads, sum⟩
    exact ⟨u, same, value, (reads_iff K R).mp reads, sum⟩
  · rintro ⟨u, same, value, reads, sum⟩
    exact ⟨u, same, value, (reads_iff K R).mpr reads, sum⟩

theorem potential_eq {n m : ℕ} (s : SoupState S) :
    (presentation K R n).potential s = (presentation K R m).potential s := by
  unfold Presentation.potential
  congr 1
  ext w
  exact ⟨fun ⟨value, reads, sum⟩ => ⟨value, (reads_iff K R).mp reads, sum⟩,
    fun ⟨value, reads, sum⟩ => ⟨value, (reads_iff K R).mpr reads, sum⟩⟩

variable (admissible : ∀ n, (presentation K R n).Admissible)

/-- **The hostings of the stages, natural in the stage.** -/
noncomputable def hostings : StagewiseCorrespondence (sourceDiagram K R) (targetDiagram K R) where
  stage n := liftedCorrespondence (soupHosting (presentation K R n.down) (admissible n.down))
  natural := by
    intro j k _ a t here
    have moved : (presentation K R k.down).Hosts a.down t :=
      (hosts_iff K R (n := j.down) (m := k.down)).mp here
    exact moved

/-- **The potential does not change along the stages.** -/
noncomputable def compatibleRank : CompatibleRankedReadback (hostings K R admissible) ℕ where
  rank n a t := (soupHosting (presentation K R n.down) (admissible n.down)).potential a.down t
  ranked n := liftedCorrespondence_ranked _
  transport := by
    intro _ _ _ _ t _
    exact le_of_eq (potential_eq K R t)

/-- **The realized compiled soup program is termination exact** for the realized soup semantics. -/
theorem realization_terminationExact :
    TerminationExact (A := theory (sourceDiagram K R)) (B := theory (targetDiagram K R))
      (hostings K R admissible).Related :=
  (compatibleRank K R admissible).terminationExact fun _ => liftedCorrespondence_positive _

/-- **Every class of a growing soup realization is hosted.** -/
theorem hosts_every_class (x : Term (sourceDiagram K R)) :
    ∃ y, (hostings K R admissible).Related x y := by
  obtain ⟨j, a, rfl⟩ := term_from_stage (sourceDiagram K R) x
  obtain ⟨s, hosted⟩ := hosts_every_state (presentation K R j.down) (admissible j.down) a.down
  exact ⟨inject (targetDiagram K R) j s, j, a, s, rfl, rfl, hosted⟩

theorem realization_termination_iff (x : Term (sourceDiagram K R)) :
    ∃ y, (hostings K R admissible).Related x y ∧
      (WeaklyNormalizing (theory (sourceDiagram K R)) x ↔
        WeaklyNormalizing (theory (targetDiagram K R)) y) ∧
      (StronglyNormalizing (theory (sourceDiagram K R)) x ↔
        StronglyNormalizing (theory (targetDiagram K R)) y) ∧
      (Diverges (theory (sourceDiagram K R)) x ↔ Diverges (theory (targetDiagram K R)) y) := by
  obtain ⟨y, hosted⟩ := hosts_every_class K R admissible x
  have exact := realization_terminationExact K R admissible
  exact ⟨y, hosted, exact.weak hosted, exact.strong hosted, exact.diverges_iff hosted⟩

/-! ## The reflective calculus gains communication -/

section Rho

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
  (sig)

/-- No reaction at stage zero, communication from stage one on. -/
def rhoReactions : GrowingReactions rhoFormer where
  reactionsAt n := if n = 0 then [] else [rhoComm]
  grows := by
    intro n m le x member
    by_cases zero : n = 0
    · simp [zero] at member
    · have : m ≠ 0 := by omega
      simpa [zero, this] using member

theorem rho_admissible (n : ℕ) : (presentation rhoSimilarity rhoReactions n).Admissible := by
  by_cases zero : n = 0
  · subst zero
    exact { inhabited := rhoTyped_admissible.inhabited
            members_alike := rhoTyped_admissible.members_alike
            weight_alike := rhoTyped_admissible.weight_alike
            heat_determined := rhoTyped_admissible.heat_determined
            takes_members := fun x member => by
              simp only [presentation, rhoReactions, ite_true] at member
              cases member
            determined := fun x member => by
              simp only [presentation, rhoReactions, ite_true] at member
              cases member }
  · have same : presentation rhoSimilarity rhoReactions n = rhoTyped := by
      simp [presentation, rhoReactions, zero, rhoTyped]
    rw [same]
    exact rhoTyped_admissible

/-- At stage zero no soup reacts: every source state is normal there. -/
theorem rho_stage_zero_normal (a : (soupSource (presentation rhoSimilarity rhoReactions 0)).Term) :
    (soupSource (presentation rhoSimilarity rhoReactions 0)).IsNormalForm a := by
  have noReaction : ∀ {m m' : Multiset (presentation rhoSimilarity rhoReactions 0).MemberClass},
      ¬ (presentation rhoSimilarity rhoReactions 0).Reacts m m' := by
    intro m m' reacts
    cases reacts with
    | mk r member h rest =>
        simp only [presentation, rhoReactions, ite_true] at member
        cases member
  rintro ⟨b, u, w, _, _, reacts⟩
  exact noReaction reacts

/-- **The reflective calculus, growing from no reaction to communication, compiled stage by stage:
the realized compiled program is termination exact.** -/
theorem rho_growth_terminationExact :
    TerminationExact (A := theory (sourceDiagram rhoSimilarity rhoReactions))
      (B := theory (targetDiagram rhoSimilarity rhoReactions))
      (hostings rhoSimilarity rhoReactions rho_admissible).Related :=
  realization_terminationExact rhoSimilarity rhoReactions rho_admissible

end Rho

#print axioms lift_cover
#print axioms compile_support_mono
#print axioms realization_terminationExact
#print axioms realization_termination_iff
#print axioms rho_admissible
#print axioms rho_growth_terminationExact

end Mettapedia.GSLT.Termination.GrowingSoup
