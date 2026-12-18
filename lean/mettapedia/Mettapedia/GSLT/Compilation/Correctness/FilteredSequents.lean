module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedComparisons
public import Mettapedia.GSLT.Compilation.Correctness.IndJudgments

/-!
# Finite sequents in a filtered inference theory

The inverse image of a set of hypotheses can grow at a later stage:
a new judgment may acquire the same colimit image as a hypothesis.
A finite proof uses only finitely many of these identifications. They
can all be witnessed after one further transport, so that the local
proof uses precisely the images of the original list of hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FilteredSequents

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open InferenceTheory (ambient inject along judgments)

universe u v w

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ InferenceTheory.{u})

theorem map_hypotheses {A B : InferenceTheory.{u}} (f : A ⟶ B) (Γ : List A.Judgment)
    {x : A.Judgment} (proof : A.Derives (· ∈ Γ) x) :
    B.Derives (· ∈ Γ.map f.map) (f.map x) :=
  f.derives (fun _ h => .hyp (List.mem_map_of_mem h)) proof

private theorem eventually_same {i : J} (x y : (D.obj i).Judgment)
    (same : inject D i x = inject D i y) :
    ∃ (j : J) (u : i ⟶ j), (D.map u).map x = (D.map u).map y := by
  obtain ⟨k,p,q,h⟩ :=
    (Types.FilteredColimit.colimit_eq_iff (D ⋙ judgments)
      (i := i) (j := i) (xi := x) (xj := y)).mp same
  obtain ⟨j,r,paths⟩ := IsFilteredOrEmpty.cocone_maps p q
  change (D.map p).map x = (D.map q).map y at h
  refine ⟨j,p ≫ r,?_⟩
  calc
    _ = (D.map (q ≫ r)).map y := by
      rw [D.map_comp,D.map_comp]
      exact congrArg (D.map r).map h
    _ = _ := by rw [paths]

omit [IsFiltered J] in
private theorem member_later {i j k : J} (Γ : List (D.obj i).Judgment) (x : (D.obj i).Judgment)
    (u : i ⟶ j) (p : j ⟶ k) (member : (D.map u).map x ∈ Γ.map (D.map u).map) :
    (D.map (u ≫ p)).map x ∈ Γ.map (D.map (u ≫ p)).map := by
  obtain ⟨y,mem,eq⟩ := List.mem_map.mp member
  refine List.mem_map.mpr ⟨y,mem,?_⟩
  rw [D.map_comp]
  exact congrArg (D.map p).map eq

theorem members {i : J} (Γ : List (D.obj i).Judgment) :
    ∀ xs : List (D.obj i).Judgment,
    (∀ x ∈ xs, inject D i x ∈ Γ.map (inject D i)) →
      ∃ (j : J) (u : i ⟶ j), ∀ x ∈ xs, (D.map u).map x ∈ Γ.map (D.map u).map
  | [],_ => ⟨i,𝟙 _,by simp⟩
  | x::xs,all => by
    obtain ⟨y,mem,same⟩ := List.mem_map.mp (all x (.head _))
    obtain ⟨j,p,eq⟩ := eventually_same D y x same
    obtain ⟨k,q,rest⟩ := members Γ xs fun z hz => all z (List.mem_cons_of_mem _ hz)
    obtain ⟨l,u,v,diamond⟩ := IsFiltered.span p q
    refine ⟨l,p ≫ u,?_⟩
    rw [List.forall_mem_cons]
    refine ⟨member_later D Γ x p u (List.mem_map.mpr ⟨y,mem,eq⟩),?_⟩
    rw [diamond]
    exact fun z hz => member_later D Γ z q v (rest z hz)

/-- Equality of colimit hypotheses is no longer needed at the stage
where the proof is replayed. Each assumption is a transported member. -/
theorem later {i : J} (Γ : List (D.obj i).Judgment) (x : (D.obj i).Judgment) :
    (ambient D).Derives (· ∈ Γ.map (inject D i)) (inject D i x) ↔
      ∃ (j : J) (u : i ⟶ j),
        (D.obj j).Derives (· ∈ Γ.map (D.map u).map) ((D.map u).map x) := by
  constructor
  · intro yes
    obtain ⟨j,u,proof⟩ := (InferenceTheory.derives_iff D _ x).mp yes
    obtain ⟨xs,used,localProof⟩ := ((D.obj j).finite_hypotheses _ _).mp proof
    have unchanged : (Γ.map (D.map u).map).map (inject D j) = Γ.map (inject D i) := by
      rw [List.map_map]
      exact congrArg (fun f => Γ.map f) (funext fun y => along D u y)
    obtain ⟨k,p,moved⟩ := members D (Γ.map (D.map u).map) xs
      (fun y hy => unchanged.symm ▸ used y hy)
    refine ⟨k,u ≫ p,?_⟩
    rw [D.map_comp]
    exact (D.map p).derives (Δ := fun z => z ∈ Γ.map (D.map u ≫ D.map p).map)
      (fun y hy => .hyp (by simpa only [List.map_map] using! moved y hy)) localProof
  · rintro ⟨j,u,proof⟩
    rw [← along D u x]
    apply (InferenceTheory.inclusion D j).derives _ proof
    intro y mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    exact .hyp (List.mem_map.mpr ⟨z,hz,(along D u z).symm⟩)

section Families

variable {A : Type w} {V : Type v} (origin : A → J) (source : V → A)
  (term : ∀ v, (D.obj (origin (source v))).Judgment) (premises : List V) (root : V)

noncomputable def atLimit (v : V) := inject D (origin (source v)) (term v)

def image {k : J} (legs : ∀ i, origin i ⟶ k) (v : V) :=
  (D.map (legs (source v))).map (term v)

def atStage (k : J) (legs : ∀ i, origin i ⟶ k) : Prop :=
  (D.obj k).Derives (· ∈ premises.map (image D origin source term legs))
    (image D origin source term legs root)

omit [IsFiltered J] in
theorem continueStage {k l : J} (u : ∀ i, origin i ⟶ k) (f : k ⟶ l)
    (p : atStage D origin source term premises root k u) :
    atStage D origin source term premises root l (fun i => u i ≫ f) := by
  have move (v) : image D origin source term (fun i => u i ≫ f) v =
      (D.map f).map (image D origin source term u v) := by
    unfold image
    rw [D.map_comp]
    rfl
  unfold atStage
  rw [move,funext move]
  have result := map_hypotheses (D.map f) _ p
  simpa only [List.map_map] using! result

theorem atLimit_iff [Finite A] :
    (ambient D).Derives (· ∈ premises.map (atLimit D origin source term))
        (atLimit D origin source term root) ↔
      ∃ k legs, atStage D origin source term premises root k legs := by
  let _ := Fintype.ofFinite A
  have compare (k : J) (legs : ∀ i, origin i ⟶ k) :
      (ambient D).Derives (· ∈ premises.map (atLimit D origin source term))
          (atLimit D origin source term root) ↔
        (ambient D).Derives (· ∈ (premises.map (image D origin source term legs)).map (inject D k))
          (inject D k (image D origin source term legs root)) := by
    have same : inject D k ∘ image D origin source term legs = atLimit D origin source term :=
      funext fun v => along D (legs (source v)) (term v)
    rw [List.map_map,same]
    exact Iff.of_eq (congrArg ((ambient D).Derives _) (congrFun same root).symm)
  constructor
  · intro yes
    obtain ⟨k,u,_⟩ := Mettapedia.CategoryTheory.IndDiagram.routes_for_fragment origin []
    obtain ⟨l,p,proof⟩ := (later D _ _).mp ((compare k u).mp yes)
    refine ⟨l,fun i => u i ≫ p,?_⟩
    have move (v) : image D origin source term (fun i => u i ≫ p) v =
        (D.map p).map (image D origin source term u v) := by
      unfold image
      rw [D.map_comp]
      rfl
    unfold atStage
    rw [move,funext move]
    simpa only [List.map_map] using! proof
  · rintro ⟨k,u,proof⟩
    exact (compare k u).mpr (map_hypotheses (InferenceTheory.inclusion D k) _ proof)

end Families

/-- All the local hypotheses and conclusions, including repeated uses of
the same input, move through a single cone. Each sequent may initially
have been witnessed at a different stage. -/
theorem simultaneous {I : Type u} [SmallCategory I] [DecidableEq I]
    (P : PresentedRoutes.Presentation I) (free : P.Free) (certs : P.Supported)
    (D : Quotient P.relation ⥤ InferenceTheory.{u})
    {S : Finset I} {gens : List Nat} (good : P.Inside S gens)
    {V : Type v} {E : Type w} [Finite E] (origin : V → S)
    (term : ∀ v, (D.obj (P.project.obj (origin v).val)).Judgment)
    (premises : E → List V) (root : E → V) :
    let _ := P.filtered free certs
    (∀ e, (ambient D).Derives
      (· ∈ (premises e).map (fun v => inject D (P.project.obj (origin v).val) (term v)))
      (inject D (P.project.obj (origin (root e)).val) (term (root e)))) ↔
    ∃ k w r, P.Certified S gens k w r ∧
      ∀ e, (D.obj (P.project.obj k)).Derives
        (· ∈ (premises e).map (fun v => (D.map (P.project.map (r _ (origin v).property))).map
          (term v)))
        ((D.map (P.project.map (r _ (origin (root e)).property))).map (term (root e))) := by
  intro filtered
  let point (i : S) := P.project.obj i.val
  refine (forall_congr' fun e => atLimit_iff D point origin term (premises e) (root e)).trans ?_
  exact P.one_cone free certs good (fun e => atStage D point origin term (premises e) (root e))
    fun e => continueStage D point origin term (premises e) (root e)

#print axioms later
#print axioms simultaneous

end Mettapedia.GSLT.Compilation.Correctness.FilteredSequents
