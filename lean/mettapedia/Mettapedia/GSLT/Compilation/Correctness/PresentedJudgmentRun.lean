module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentRun
public import Mettapedia.GSLT.Compilation.Correctness.FilteredObservations
public import Mettapedia.GSLT.Compilation.Correctness.RealizedObservations
public import Mettapedia.GSLT.Compilation.Correctness.ComparisonOfInterpretations

/-!
# One search for maps, open sequents and computations

All observations in a request share a finite set of origins. An origin
has a single continuation regardless of how many times or in which
kind of observation it occurs. The search verifies the index equations,
the interpreted templates, the proof graphs and the requested reductions
at a common stage.

The comparison domains must have finite generators. The stage languages
can have infinitely many rules. They may change sorts, identify terms
and interpret operations by expressions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open ContextualPresentation (DecidableNames FiniteGenerators)
open PresentedRoutes.Presentation (Pair)
open IndexedOperational.OperationalColimits (Test inject)
open JudgmentReduction.Realization (computation observation_iff)
open FilteredSequents (atStage continueStage atLimit_iff)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram)

variable {I : Type} [SmallCategory I]

abbrev LocalFact (F : I ⥤ JudgmentReduction) (S : Finset I) :=
  Σ i : S, (F.obj i.val).language.Fact

abbrev LocalTerm (F : I ⥤ JudgmentReduction) (S : Finset I) :=
  Σ i : S, (F.obj i.val).State

structure Request (F : I ⥤ JudgmentReduction) (S : Finset I) where
  comparisons : Nat
  pair : Fin comparisons → Pair F S
  basis : ∀ i, FiniteGenerators (pair i).domain.language
  sequents : Nat
  hypotheses : Fin sequents → List (LocalFact F S)
  conclusion : Fin sequents → LocalFact F S
  observations : Nat
  first : Fin observations → LocalTerm F S
  last : Fin observations → LocalTerm F S
  query : Fin observations → Test

namespace Request

variable {F : I ⥤ JudgmentReduction} {S : Finset I} (q : Request F S)
  (p : ∀ i, (F.obj i).Reader)
  (names : ∀ i, DecidableNames (F.obj i).language)
  (k : I) (r : ∀ i ∈ S, i ⟶ k)

def term (x : LocalTerm F S) := (F.map (r _ x.1.property)).value x.2

def fact (j : LocalFact F S) := (F.map (r _ j.1.property)).hom.judgment j.2

def compatible :=
  (List.finRange q.comparisons).all fun i =>
    let a := q.pair i
    letI : DecidableEq (a.domain.language ⟶ (F.obj k).language) :=
      ContextualPresentation.compare _ _ (q.basis i) (names k)
    decide ((a.first ≫ F.map (r _ a.left.property)).hom =
      (a.second ≫ F.map (r _ a.right.property)).hom)

theorem compatible_iff : q.compatible names k r = true ↔ ∀ i, (q.pair i).matchesAt k r := by
  simp only [compatible,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  exact forall_congr' fun i => ⟨Translation.ext,congrArg Translation.hom⟩

def trial (n : Nat) :=
  q.compatible names k r &&
    (p k).plan.batch (fun i => (q.hypotheses i).map (fact (F := F) k r))
      (fun i => fact k r (q.conclusion i)) n.unpair.1 &&
    (p k).batch (fun i => term k r (q.first i)) (fun i => term k r (q.last i)) q.query n.unpair.2

def replayed : Prop :=
  (∀ i, (q.pair i).matchesAt k r) ∧
  (∀ i, ContextualPresentation.Open.Witness (F.obj k).language
    ((q.hypotheses i).map (fact (F := F) k r)) (fact k r (q.conclusion i))) ∧
  ∀ i, (q.query i).holds (F.obj k).program (term k r (q.first i)) (term k r (q.last i))

theorem trial_iff : (∃ d, q.trial p names k r d = true) ↔ q.replayed k r := by
  unfold trial replayed
  simp only [Bool.and_eq_true,compatible_iff]
  constructor
  · rintro ⟨d,⟨eq,a⟩,b⟩
    exact ⟨eq,((p k).plan.batch_iff _ _).mp ⟨_,a⟩,((p k).batch_iff _ _ _).mp ⟨_,b⟩⟩
  · rintro ⟨eq,a,b⟩
    obtain ⟨m,hu⟩ := ((p k).plan.batch_iff _ _).mpr a
    obtain ⟨n,hv⟩ := ((p k).batch_iff _ _ _).mpr b
    exact ⟨Nat.pair m n, by rw [Nat.unpair_pair]; exact ⟨⟨eq,hu⟩,hv⟩⟩

open FilteredObservations (observed later limit)

variable [DecidableEq I] (P : PresentedRoutes.Presentation I)
  (free : P.Free) (certs : P.Supported) (h : P.Respects F)

def search (origins : List I) (ne : origins ≠ []) (gens : List Nat)
    (request : Request F origins.toFinset) :=
  P.search origins ne gens (request.trial p names)

theorem search_iff (origins : List I) (ne : origins ≠ []) (gens : List Nat)
    (request : Request F origins.toFinset) :
    (∃ n, search p names P origins ne gens request n = true) ↔
      P.Inside origins.toFinset gens ∧
        ∃ k w r, P.Certified origins.toFinset gens k w r ∧ request.replayed k r := by
  refine (P.search_iff _ _ _ _).trans ?_
  exact and_congr_right (fun _ => exists_congr fun k => exists_congr fun w =>
    exists_congr fun u => and_congr_right fun _ => request.trial_iff p names k u)

/-- The source semantics uses the actual ind-maps, derivations in the
realized inference system and moves generated from its selected heads. -/
def holds : Prop :=
  let X := P.diagram free certs F h
  let Y := mapDiagram forgetReduction X
  let site (i : S) := P.project.obj i.val
  let value (x : LocalTerm F S) := inject (computation X) (site x.1) x.2
  (∀ i, (q.pair i).agrees free certs h) ∧
  (∀ i, ContextualPresentation.Provable Y (fun j : LocalFact F S => site j.1)
    (fun j => j.2) (q.hypotheses i) (q.conclusion i)) ∧
  ∀ i, (q.query i).holds (JudgmentReduction.Realization.ambient X)
    (value (q.first i)) (value (q.last i))

theorem cone_iff {gens : List Nat} (good : P.Inside S gens) :
    q.holds P free certs h ↔
      ∃ k w r, P.Certified S gens k w r ∧ q.replayed k r := by
  let X := P.diagram free certs F h
  let _ := P.filtered free certs
  let D := X.F ⋙ forgetReduction ⋙ ContextualPresentation.source
  let O := computation X
  let site (i : S) := P.project.obj i.val
  let labels : ∀ a : LocalFact F S, (D.obj (site a.1)).Judgment := fun a => (a.2,())
  let Q : Fin q.comparisons ⊕ Fin q.sequents ⊕ Fin q.observations →
      (k : Quotient P.relation) → (∀ i : S, site i ⟶ k) → Prop
    | .inl j => (q.pair j).joined free certs h
    | .inr (.inl e) => atStage D site Sigma.fst labels (q.hypotheses e) (q.conclusion e)
    | .inr (.inr i) => observed O site (a := (q.first i).1) (b := (q.last i).1)
        (q.first i).2 (q.last i).2 (q.query i)
  have survives : ∀ e {k l} (u : ∀ i : S, site i ⟶ k) (t : k ⟶ l),
      Q e k u → Q e l (fun i => u i ≫ t) := by
    rintro (j | e | i) k l u t
    · exact (q.pair j).later free certs h u t
    · exact continueStage D site Sigma.fst labels (q.hypotheses e) (q.conclusion e) u t
    · exact later O site (a := (q.first i).1) (b := (q.last i).1)
        (q.first i).2 (q.last i).2 (q.query i) u t
  refine Iff.trans ?_ ((P.one_cone free certs good Q survives).trans ?_)
  · constructor
    · rintro ⟨eq,proof,obs⟩ (j|e|i)
      · exact ((q.pair j).agrees_iff free certs h).mp (eq j)
      · exact (atLimit_iff D site Sigma.fst labels (q.hypotheses e) (q.conclusion e)).mp (proof e)
      · exact (limit O site (a := (q.first i).1) (b := (q.last i).1)
          (q.first i).2 (q.last i).2 (q.query i)).mp ((observation_iff X _ _ _).mp (obs i))
    · intro ok
      refine ⟨fun j => ((q.pair j).agrees_iff free certs h).mpr (ok (.inl j)),
        fun e => (atLimit_iff D site Sigma.fst labels (q.hypotheses e)
          (q.conclusion e)).mpr (ok (.inr (.inl e))),fun i => ?_⟩
      exact (observation_iff X _ _ _).mpr ((limit O site (a := (q.first i).1) (b := (q.last i).1)
        (q.first i).2 (q.last i).2 (q.query i)).mpr (ok (.inr (.inr i))))
  · refine exists_congr fun k => exists_congr fun _ => exists_congr fun u =>
      and_congr_right (fun _ => ?_)
    have witness (e : Fin q.sequents) :
        Q (.inr (.inl e)) (P.project.obj k) (fun i => P.project.map (u _ i.property)) ↔
          ContextualPresentation.Open.Witness (F.obj k).language
            ((q.hypotheses e).map (fact (F := F) k u)) (fact k u (q.conclusion e)) := by
      rw [ContextualPresentation.Open.witness_iff]
      unfold ContextualPresentation.Open.inputs
      rw [List.map_map]
      exact Iff.rfl
    constructor
    · intro all
      exact ⟨fun j => all (.inl j),fun e => (witness e).mp (all (.inr (.inl e))),
        fun i => all (.inr (.inr i))⟩
    · rintro ⟨same,proof,obs⟩ (j|e|i)
      · exact same j
      · exact (witness e).mpr (proof e)
      · exact obs i

/-- For well-formed requests a single successful trial is equivalent to
all three families of source observations. -/
theorem colimit_iff (origins : List I) (ne : origins ≠ []) (gens : List Nat)
    (good : P.Inside origins.toFinset gens) (request : Request F origins.toFinset) :
    (∃ n, search p names P origins ne gens request n = true) ↔
      request.holds P free certs h :=
  (search_iff p names P origins ne gens request).trans
    ((and_iff_right good).trans (request.cone_iff P free certs h good).symm)

#print axioms cone_iff
#print axioms colimit_iff

#print axioms search_iff

end Request
end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction
