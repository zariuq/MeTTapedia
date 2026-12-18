module

public import Mettapedia.GSLT.Compilation.Correctness.ComparisonOfInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.OpenPresentationSearch

/-!
# Comparing interpretations and replaying open inferences together

A trial must place all the receiving languages at one stage, prove the
requested equalities of index routes, compare the actual composite
templates and validate each proof graph at that same stage. The
generators of each comparison domain are finite. The indexing category,
the number of rules and the target syntax need not be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open PresentedRoutes.Presentation (Pair)
open FilteredSequents (atStage atLimit_iff continueStage)

universe v

variable {I : Type} [SmallCategory I] [DecidableEq I]
  (P : PresentedRoutes.Presentation I) (free : P.Free) (certs : P.Supported)
  (F : I ⥤ ContextualPresentation) (h : P.Respects F)
  (supply : ∀ i, Enumeration (F.obj i))
  (target : ∀ i, DecidableNames (F.obj i))
  (origins : List I) (ne : origins ≠ []) (gens : List Nat)
  (good : P.Inside origins.toFinset gens)
  {V : Type v} {m n : Nat} (origin : V → ↥origins.toFinset)
  (facts : ∀ v, (F.obj (origin v).val).Fact)
  (ps : Fin m → List V) (x : Fin m → V)
  (pairs : Fin n → Pair F origins.toFinset)
  (bases : ∀ j, FiniteGenerators (pairs j).domain)

def compareAt (k : I) (r : ∀ i ∈ origins.toFinset, i ⟶ k) : Bool :=
  (List.finRange n).all fun j =>
    let p := pairs j
    letI : DecidableEq (p.domain ⟶ F.obj k) := compare p.domain (F.obj k) (bases j) (target k)
    decide (p.first ≫ F.map (r _ p.left.property) = p.second ≫ F.map (r _ p.right.property))

theorem compareAt_iff (k : I) (r : ∀ i ∈ origins.toFinset, i ⟶ k) :
    compareAt F target origins pairs bases k r = true ↔ ∀ j, (pairs j).matchesAt k r := by
  simp [compareAt,Pair.matchesAt]

def joint : Nat → Bool :=
  P.search origins ne gens fun k r n =>
    compareAt F target origins pairs bases k r &&
      (supply k).batch (fun e => (ps e).map (moved F origin facts k r))
        (fun e => moved F origin facts k r (x e)) n

include good in
theorem joint_iff :
    (∃ i, joint P F supply target origins ne gens origin facts ps x pairs bases i = true) ↔
      ∃ k w r, P.Certified origins.toFinset gens k w r ∧
        (∀ j, (pairs j).matchesAt k r) ∧ Replayed F origin facts ps x k r := by
  unfold joint
  refine (P.search_iff _ _ _ _).trans ((and_iff_right good).trans ?_)
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun r =>
    and_congr_right (fun _ => ?_)
  simp only [Bool.and_eq_true,compareAt_iff,exists_and_left]
  exact and_congr_right (fun _ => (supply k).batch_iff _ _)

/-- The generators named in the input describe equations of index
arrows. The pairs describe equality of language maps. A proof of one
kind cannot stand in for the other. -/
theorem cone_iff {S : Finset I} {gens : List Nat} (good : P.Inside S gens)
    (origin : V → S) (facts : ∀ v, (F.obj (origin v).val).Fact)
    (pairs : Fin n → Pair F S) :
    let Y := P.diagram free certs F h
    ((∀ j, (pairs j).agrees free certs h) ∧
      ∀ e, Provable Y (fun v => P.project.obj (origin v).val) facts (ps e) (x e)) ↔
    ∃ k w r, P.Certified S gens k w r ∧
      (∀ j, (pairs j).matchesAt k r) ∧ Replayed F origin facts ps x k r := by
  intro Y
  let _ := P.filtered free certs
  let D := Y.F ⋙ source
  let point (i : S) := P.project.obj i.val
  let labels : ∀ v, (D.obj (point (origin v))).Judgment := fun v => (facts v,())
  let Q : Fin n ⊕ Fin m → (k : Quotient P.relation) → (∀ i : S, point i ⟶ k) → Prop
    | .inl j => (pairs j).joined free certs h
    | .inr e => atStage D point origin labels (ps e) (x e)
  have survives : ∀ e {k l} (u : ∀ i : S, point i ⟶ k) (t : k ⟶ l),
      Q e k u → Q e l (fun i => u i ≫ t) := by
    rintro (j | e) k l u t
    · exact (pairs j).later free certs h u t
    · exact continueStage D point origin labels (ps e) (x e) u t
  refine Iff.trans ?_ ((P.one_cone free certs good Q survives).trans ?_)
  · constructor
    · rintro ⟨eq,proof⟩ (j|e)
      · exact ((pairs j).agrees_iff free certs h).mp (eq j)
      · exact (atLimit_iff D point origin labels (ps e) (x e)).mp (proof e)
    · intro ok
      exact ⟨fun j => ((pairs j).agrees_iff free certs h).mpr (ok (.inl j)),
        fun e => (atLimit_iff D point origin labels (ps e) (x e)).mpr (ok (.inr e))⟩
  · refine exists_congr fun k => exists_congr fun _ => exists_congr fun r =>
      and_congr_right (fun _ => ?_)
    have localTrace (e : Fin m) :
        Q (.inr e) (P.project.obj k) (fun i => P.project.map (r _ i.property)) ↔
          Open.Witness (F.obj k) ((ps e).map (moved F origin facts k r))
            (moved F origin facts k r (x e)) := by
      rw [Open.witness_iff]
      unfold Open.inputs
      rw [List.map_map]
      exact Iff.rfl
    constructor
    · intro all
      exact ⟨fun j => all (.inl j),fun e => (localTrace e).mp (all (.inr e))⟩
    · rintro ⟨same,runs⟩ (j|e)
      · exact same j
      · exact (localTrace e).mpr (runs e)

include good in
/-- A common rank exists exactly for simultaneous positive observations
of the colimit and agreement of the chosen maps into its ind-object. -/
theorem joint_colimit_iff :
    let Y := P.diagram free certs F h
    (∃ i, joint P F supply target origins ne gens origin facts ps x pairs bases i = true) ↔
      (∀ j, (pairs j).agrees free certs h) ∧
      ∀ e, Provable Y (fun v => P.project.obj (origin v).val) facts (ps e) (x e) := by
  intro Y
  exact (joint_iff P F supply target origins ne gens good origin facts ps x pairs bases).trans
    (cone_iff P free certs F h ps x good origin facts pairs).symm

#print axioms joint_iff
#print axioms cone_iff
#print axioms joint_colimit_iff

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
