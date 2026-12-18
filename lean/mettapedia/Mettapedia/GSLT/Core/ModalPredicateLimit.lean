module

public import Mettapedia.GSLT.Core.IndModal
public import Mettapedia.GSLT.Core.NonemptyColimits
public import Mettapedia.GSLT.Core.OperationalColimitExecutions
public import Mettapedia.GSLT.Core.SemanticCoverage
public import Mettapedia.OSLF.NativeTypes.Semantics.BuchiTransport

/-!
# Native modal predicates on a growing language

A predicate of the realized system is precisely a family of stage
predicates compatible with interpretation. Arbitrary joins and meets
are taken stage by stage. Under the two local lifting laws the same
holds for diamond and its right adjoint. This is a limit in the
category of modal predicate theories, including its action on maps.
Positive fixed-point formulas restrict to the representing stages when
all transition maps lift incoming and outgoing steps. Arbitrary growth
preserves existential recurrence forward. In the converse direction
an entire run may have to advance through unboundedly many stages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalColimits

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
  (ModalPredicateTheory ModallyCoveredTheory oslfModalFunctor oslfModalObject)

universe u

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ ModallyCoveredTheory.{u})

def predicates : Cone (D.op ⋙ oslfModalFunctor) :=
  oslfModalFunctor.mapCone (modalCocone D).op

namespace Predicates

variable (s : Cone (D.op ⋙ oslfModalFunctor))

/-- The cocone identifies a point and each of its later images. The
cone equation says their tests coincide. -/
def test (p : Set s.pt.State) : Term (underlying D) → Prop :=
  Quot.lift (fun t : StageTerm (underlying D) =>
    Quotient.mk (D.obj t.1).theory.equations t.2 ∈ (s.π.app (op t.1)).mapPred p) (by
      rintro _ _ ⟨f,x⟩
      rename_i i j
      exact congrArg (fun m : s.pt ⟶ oslfModalObject (D.obj i).theory =>
        Quotient.mk (D.obj i).theory.equations x ∈ m.mapPred p)
        (s.w f.op).symm)

omit [IsFiltered J] in
theorem invariant (p : Set s.pt.State) {x y : Term (underlying D)}
    (h : Equivalent (underlying D) x y) : test D s p x = test D s p y := by
  induction h with
  | rel x y m =>
    cases m with
    | stage i same =>
      exact congrArg (fun x => x ∈ (s.π.app (op i)).mapPred p) (Quotient.sound same)
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

def assemble (p : Set s.pt.State) : Set (predicates D).pt.State :=
  Set.ofPred <| Quotient.lift (s := (theory (underlying D)).equations)
    (test D s p) (fun _ _ h => invariant D s p h)

theorem restrict_assemble (i : Jᵒᵖ) (p : Set s.pt.State) :
    ((predicates D).π.app i).mapPred (assemble D s p) = (s.π.app i).mapPred p := by
  apply Set.ext
  intro x
  induction x using Quotient.inductionOn
  rfl

theorem separate {P Q : Set (predicates D).pt.State}
    (h : ∀ i, ((predicates D).π.app i).mapPred P = ((predicates D).π.app i).mapPred Q) :
    P = Q := by
  apply Set.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ y =>
    obtain ⟨i,a,rfl⟩ := term_from_stage (underlying D) y
    exact iff_of_eq (congrArg (fun W => Quotient.mk _ a ∈ W) (h (op i)))

def lift : s.pt ⟶ (predicates D).pt where
  mapPred :=
    { toFun := assemble D s
      map_sInf' := by
        intro ps
        apply separate
        intro i
        rw [restrict_assemble, map_sInf, map_sInf, Set.image_image]
        simp only [restrict_assemble]
      map_sSup' := by
        intro ps
        apply separate
        intro i
        rw [restrict_assemble, map_sSup, map_sSup, Set.image_image]
        simp only [restrict_assemble] }
  map_diamond := by
    intro p
    apply separate
    intro i
    exact (restrict_assemble D s i _).trans (((s.π.app i).map_diamond p).trans
      ((congrArg _ (restrict_assemble D s i p).symm).trans
        (((predicates D).π.app i).map_diamond _).symm))
  map_box := by
    intro p
    apply separate
    intro i
    exact (restrict_assemble D s i _).trans (((s.π.app i).map_box p).trans
      ((congrArg _ (restrict_assemble D s i p).symm).trans
        (((predicates D).π.app i).map_box _).symm))

end Predicates

def predicatesIsLimit : IsLimit (predicates D) where
  lift := Predicates.lift D
  fac s i := ModalPredicateTheory.Hom.ext (CompleteLatticeHom.ext (Predicates.restrict_assemble D s i))
  uniq := by
    intro s f h
    apply ModalPredicateTheory.Hom.ext
    apply CompleteLatticeHom.ext
    intro p
    apply Predicates.separate
    intro i
    exact (congrArg (fun m => ModalPredicateTheory.Hom.mapPred m p) (h i)).trans
      (Predicates.restrict_assemble D s i p).symm

/-- The categorical statement holds for every realization of this
filtered diagram. -/
theorem modal_preserves : PreservesLimit D.op oslfModalFunctor :=
  preservesLimit_of_preserves_limit_cone (modalIsColimit D).op (predicatesIsLimit D)

#print axioms predicatesIsLimit
#print axioms modal_preserves

end Mettapedia.GSLT.IndexedOperational.OperationalColimits

namespace Mettapedia.GSLT.IndexedOperational

open _root_.CategoryTheory
open Mettapedia.GSLT.ObservationSpans
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (gsltSpan gsltSpan_edge_iff_step EquationPredicate)
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor (ModalTranslation ModallyCoveredTheory)
open Mettapedia.OSLF.NativeTypes.Semantics.ModalFormula
open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary (fixedPointsPositive)

universe u

variable {S T : GSLT.{u}}

/-- Move the endpoints of a primitive step. The span here observes states.
It makes no assertion about the number of derivations between two states. -/
def OperationalTranslation.span (f : OperationalTranslation S T) :
    SpanMap (gsltSpan S) (gsltSpan T) where
  states := f.mapTerm
  events e := ⟨_, _, f.mapStep e.step⟩
  source_comm _ := rfl
  target_comm _ := rfl

theorem CoveredTranslation.sourceLifts (f : CoveredTranslation S T) :
    f.toOperational.span.SourceLifts := by
  rintro x ⟨a, b, h⟩ (rfl : a = f.mapTerm x)
  obtain ⟨z, step, same⟩ := f.cover.liftStep h
  exact ⟨⟨x, z, step⟩, rfl, same⟩

/-- Outgoing lifts already suffice for existential recurrence. The paths in
this statement can be nonperiodic, even when the accepting test is fixed. -/
theorem CoveredTranslation.recurrence_iff (f : CoveredTranslation S T)
    (P : Set T.Term) (x : S.Term) :
    satisfies (transitionSystem (gsltSpan T)) (fun _ => P) (Formula.buchi .future) (f.mapTerm x) ↔
      BuchiPath (transitionSystem (gsltSpan S)) .future (f.mapTerm ⁻¹' P) x :=
  (satisfies_buchi_iff_path _ _ _ _).trans
    (OSLF.NativeTypes.Semantics.BuchiTransport.path_pullback f.toOperational.span f.sourceLifts P x)

/-- Ordinary extensions can add successors. A recurrent run still maps
to a recurrent run when the accepting predicate is pulled back. -/
theorem OperationalTranslation.recurrence (f : OperationalTranslation S T)
    (P : Set T.Term) (x : S.Term) :
    satisfies (transitionSystem (gsltSpan S)) (fun _ => f.mapTerm ⁻¹' P)
        (Formula.buchi .future) x →
      satisfies (transitionSystem (gsltSpan T)) (fun _ => P)
        (Formula.buchi .future) (f.mapTerm x) := by
  rw [satisfies_buchi_iff_path, satisfies_buchi_iff_path]
  exact OSLF.NativeTypes.Semantics.BuchiTransport.path_preserved f.span P x

/-- A path replacing one action may use several target steps.
Grouping nonempty paths preserves recurrence in both directions. -/
theorem NonemptyPaths.recurrence_iff (S : GSLT.{u}) (P : Set S.Term) (x : S.Term) :
    satisfies (transitionSystem (gsltSpan (positive S))) (fun _ => P)
        (Formula.buchi .future) x ↔
      satisfies (transitionSystem (gsltSpan S)) (fun _ => P) (Formula.buchi .future) x := by
  constructor
  · erw [satisfies_buchi_iff_path, satisfies_buchi_iff_path]
    rintro ⟨run, start, steps, visits⟩
    have segments (i : ℕ) : Relation.TransGen S.Step (run i) (run (i + 1)) :=
      (gsltSpan_edge_iff_step (positive S) _ _).mp (steps i)
    obtain ⟨path, times, inc, zero, same, edges⟩ := NonemptyObservations.refine_stream run segments
    refine ⟨path, by rw [← zero, same, start],
      fun i => (gsltSpan_edge_iff_step S _ _).mpr (edges i), ?_⟩
    intro n
    obtain ⟨i, after, hit⟩ := visits n
    exact ⟨times i, after.trans (inc.id_le i), by rw [same]; exact hit⟩
  · exact OperationalTranslation.recurrence (NonemptyPaths.single.app ⟨S⟩) P x

/-- To lift a recurrent observation modulo equations it suffices to
cover successor classes. Acceptance must be constant on each class. -/
theorem SemanticCoveredTranslation.recurrence_iff (f : SemanticCoveredTranslation S T)
    (P : EquationPredicate T) (x : S.Term) :
    satisfies (transitionSystem (gsltSpan T)) (fun _ => Set.ofPred P.val)
        (Formula.buchi .future) (f.mapTerm x) ↔
      BuchiPath (transitionSystem (gsltSpan S)) .future
        (f.mapTerm ⁻¹' Set.ofPred P.val) x := by
  let Q := Set.ofPred (onClasses P).val
  exact (satisfies_buchi_iff_path _ _ _ _).trans
    (((quotientProjection T).recurrence_iff Q (f.mapTerm x)).symm.trans
      (f.project.recurrence_iff Q x))

/-- A map lifting both endpoints transports all positive fixed-point
formulas, including those mixing past and future. -/
theorem modal_satisfaction (f : ModalTranslation S T) {n : ℕ} (φ : Formula Traversal n)
    (positive : fixedPointsPositive φ = true) (ρ : Env T.Term n) (x : S.Term) :
    satisfies (transitionSystem (gsltSpan T)) ρ φ (f.mapTerm x) ↔
      satisfies (transitionSystem (gsltSpan S)) (pullEnvironment f.mapTerm ρ) φ x := by
  let m := f.toCoveredTranslation.toOperational.span
  have incoming : m.TargetLifts := by
    rintro x ⟨a, b, h⟩ (rfl : b = f.mapTerm x)
    obtain ⟨z, step, same⟩ := f.liftIncoming h
    exact ⟨⟨z, x, step⟩, rfl, same⟩
  exact satisfies_pullback m φ
    (CoversFormula.of_lifts f.toCoveredTranslation.sourceLifts incoming φ) positive ρ x

namespace OperationalColimits

/-- For unrestricted filtered growth, each visit may require a new
stage. The execution records a route and an actual proof of firing
at every step. Moving to a later stage alone cannot count as a visit. -/
theorem recurrent_execution_iff {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J]
    (D : J ⥤ OperationalTheory.{u}) (E : ∀ i, ProofRelevant.StepEvidence (D.obj i).theory)
    (P : Set (Term D)) (x : StageTerm D) :
    satisfies (transitionSystem (gsltSpan (theory D))) (fun _ => P)
        (Formula.buchi .future) (project D x) ↔
      ∃ run : Execution D E, run.state 0 = x ∧
        ∀ n, ∃ i ≥ n, project D (run.state i) ∈ P := by
  refine ((projectCover D).recurrence_iff P x).trans ?_
  constructor
  · rintro ⟨path, start, steps, visits⟩
    obtain ⟨run, rfl⟩ := (Execution.exists_iff D E path).mpr
      (fun i => (gsltSpan_edge_iff_step (advancing D) _ _).mp (steps i))
    exact ⟨run, start, visits⟩
  · rintro ⟨run, start, visits⟩
    have steps := (Execution.exists_iff D E run.state).mp ⟨run, rfl⟩
    exact ⟨run.state, start, fun i => (gsltSpan_edge_iff_step (advancing D) _ _).mpr (steps i), visits⟩

/-- A formula at a point of the filtered colimit holds exactly when it
holds at any representing stage with its restricted valuation. -/
theorem satisfaction_at_stage {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ ModallyCoveredTheory.{u}) (i : J) {n : ℕ} (φ : Formula Traversal n)
    (positive : fixedPointsPositive φ = true) (ρ : Env (Term (underlying D)) n)
    (x : (D.obj i).theory.Term) :
    satisfies (transitionSystem (gsltSpan (theory (underlying D)))) ρ φ
        (inject (underlying D) i x) ↔
      satisfies (transitionSystem (gsltSpan (D.obj i).theory))
        (pullEnvironment (inject (underlying D) i) ρ) φ x :=
  modal_satisfaction ((modalCocone D).ι.app i) φ positive ρ x

end OperationalColimits

end Mettapedia.GSLT.IndexedOperational
