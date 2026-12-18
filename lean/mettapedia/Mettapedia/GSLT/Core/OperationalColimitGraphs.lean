module

public import Mettapedia.GSLT.Core.OperationalColimitPathReflection

/-!
# Simultaneous evidence in a filtered diagram

A computation can branch, revisit a previous term or compare results
of several subcomputations. To realize a finite graph at one stage we
must transport each *origin* by a single route, even when it supplies
several different vertices of that graph. Filteredness supplies the
common stage and equalizes all parallel routes.

This works for any finite list of stage relations stable under forward
maps. Equality, declared equations, primitive contractions and paths
may occur together. Neither the indexing category nor its hom sets
need be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.OperationalColimits

open _root_.CategoryTheory

universe u v w

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- Jointly satisfy a finite family of eventual properties at the end
of one arrow. The individual properties may require different arrows. -/
theorem common_route {E : Type v} [Finite E] (i : J)
    (P : E → ∀ j : J, (i ⟶ j) → Prop)
    (stable : ∀ e {j k : J} (f : i ⟶ j) (g : j ⟶ k), P e j f → P e k (f ≫ g))
    (each : ∀ e, ∃ j f, P e j f) : ∃ j f, ∀ e, P e j f := by
  classical
  have gather (es : Finset E) : ∃ j f, ∀ e ∈ es, P e j f := by
    induction es using Finset.induction_on with
    | empty => exact ⟨i, 𝟙 _, by simp⟩
    | @insert e es _ ih =>
      obtain ⟨j,f,before⟩ := ih
      obtain ⟨k,g,now⟩ := each e
      obtain ⟨l,u,v,square⟩ := IsFiltered.span f g
      refine ⟨l,f ≫ u,?_⟩
      intro p m
      rcases Finset.mem_insert.mp m with rfl | m
      · rw [square]
        exact stable _ _ _ now
      · exact stable _ _ _ (before p m)
  let _ := Fintype.ofFinite E
  obtain ⟨j,f,h⟩ := gather Finset.univ
  exact ⟨j,f,fun e => h e (Finset.mem_univ e)⟩

variable (D : J ⥤ OperationalTheory.{u})

/-- The vertex and edge types need not make a tree. The relation for
an edge can depend on the edge. -/
theorem finite_graph {V : Type v} {E : Type w} [Finite V] [Finite E]
    (atSite : V → J) (x : ∀ v, (D.obj (atSite v)).theory.Term)
    (src dst : E → V) (R : E → StageRelation D)
    (forward : ∀ e {i j : J} (f : i ⟶ j) {s t : (D.obj i).theory.Term},
      R e i s t → R e j ((D.map f).mapTerm s) ((D.map f).mapTerm t)) :
    (∀ e, HasStageRelation D (R e) (inject D _ (x (src e))) (inject D _ (x (dst e)))) ↔
      ∃ (j : J) (leg : ∀ i, i ∈ Set.range atSite → (i ⟶ j)), ∀ e, R e j
        ((D.map (leg _ (Set.mem_range_self (src e)))).mapTerm (x (src e)))
        ((D.map (leg _ (Set.mem_range_self (dst e)))).mapTerm (x (dst e))) := by
  classical
  constructor
  · intro facts
    let stages := (Set.finite_range atSite).toFinset
    obtain ⟨m, reach⟩ := IsFiltered.sup_objs_exists stages
    let enter (i : J) (h : i ∈ Set.range atSite) : i ⟶ m :=
      (reach (X := i) (by simpa [stages] using h)).some
    let y (v : V) := (D.map (enter _ (Set.mem_range_self v))).mapTerm (x v)
    have represents (v : V) : inject D m (y v) = inject D (atSite v) (x v) :=
      (inject_along D (enter _ (Set.mem_range_self v)) _).symm
    let P (e : E) (i : J) (f : m ⟶ i) :=
      R e i ((D.map f).mapTerm (y (src e))) ((D.map f).mapTerm (y (dst e)))
    have stable : ∀ e {i j : J} (f : m ⟶ i) (g : i ⟶ j), P e i f → P e j (f ≫ g) := by
      intro e i j f g ready
      unfold P
      rw [D.map_comp]
      exact forward e g ready
    obtain ⟨j, f, all⟩ := common_route m P stable (fun e => by
      apply (stage_relation_same_route_iff D (R e) (forward e) (y (src e)) (y (dst e))).mp
      rw [represents, represents]
      exact facts e)
    refine ⟨j,fun i h => enter i h ≫ f,fun e => ?_⟩
    rw [D.map_comp, D.map_comp]
    exact all e
  · rintro ⟨j,leg,h⟩ e
    exact ⟨j, _, _, (inject_along D (leg _ (Set.mem_range_self (src e))) _).symm,
      (inject_along D (leg _ (Set.mem_range_self (dst e))) _).symm, h e⟩

/-- The closure convention allows the final result to be any
representative of the reached equation class. -/
theorem closure_iff_has_stage {x y : Term D} :
    (theory D).closure.Step x y ↔
      HasStageRelation D (fun i => (D.obj i).theory.closure.Step) x y := by
  constructor
  · rintro ⟨z,p,e⟩
    exact stage_relations_compose D
      (fun i => (D.obj i).theory.MultiStep)
      (fun i => (D.obj i).theory.Equiv)
      (fun i => (D.obj i).theory.closure.Step)
      (fun {_ _} f {_ _} h => carryPath (D.map f) h)
      (fun {_ _} f {_ _} h => (D.map f).mapEquiv h)
      (fun _ {_ _ _} route eq => ⟨_,route,eq⟩)
      ((multiStep_iff_has_stage_path D).mp p)
      ((equivalent_iff_has_stage_equation D).mp e)
  · rintro ⟨i,a,b,rfl,rfl,z,p,e⟩
    exact ⟨_,carryPath (inclusion D i) p,(inclusion D i).mapEquiv e⟩

/-- The positive tests that may label edges of a computation graph. -/
inductive Test where
  | same
  | equivalent
  | contraction
  | reach
  | modulo

def Test.holds (S : GSLT.{u}) (x y : S.Term) : Test → Prop
  | .same => x = y
  | .equivalent => S.Equiv x y
  | .contraction => S.Step x y
  | .reach => S.MultiStep x y
  | .modulo => S.closure.Step x y

theorem Test.carry {S T : GSLT.{u}} (f : OperationalTranslation S T) {x y : S.Term}
    (c : Test) : c.holds S x y → c.holds T (f.mapTerm x) (f.mapTerm y) := by
  cases c with
  | same => exact congrArg f.mapTerm
  | equivalent => exact f.mapEquiv
  | contraction => exact f.mapStep
  | reach => exact carryPath f
  | modulo =>
    rintro ⟨z,p,e⟩
    exact ⟨_,carryPath f p,f.mapEquiv e⟩

theorem Test.local_iff {x y : Term D} (c : Test) :
    c.holds (theory D) x y ↔
      HasStageRelation D (fun i a b => c.holds (D.obj i).theory a b) x y := by
  cases c with
  | same =>
    constructor
    · rintro (rfl : x = y)
      obtain ⟨i,a,rfl⟩ := term_from_stage D x
      exact ⟨i,a,a,rfl,rfl,rfl⟩
    · rintro ⟨i,a,b,rfl,rfl,h⟩
      exact congrArg (inject D i) h
  | equivalent => exact equivalent_iff_has_stage_equation D
  | contraction => exact reduction_iff_has_stage_reduction D
  | reach => exact multiStep_iff_has_stage_path D
  | modulo => exact closure_iff_has_stage D

theorem simultaneous {V : Type v} {E : Type w} [Finite V] [Finite E]
    (atSite : V → J) (x : ∀ v, (D.obj (atSite v)).theory.Term)
    (src dst : E → V) (tests : E → Test) :
    (∀ e, (tests e).holds (theory D) (inject D _ (x (src e))) (inject D _ (x (dst e)))) ↔
      ∃ (j : J) (leg : ∀ i, i ∈ Set.range atSite → (i ⟶ j)), ∀ e, (tests e).holds (D.obj j).theory
        ((D.map (leg _ (Set.mem_range_self (src e)))).mapTerm (x (src e)))
        ((D.map (leg _ (Set.mem_range_self (dst e)))).mapTerm (x (dst e))) :=
  (forall_congr' (fun e => (tests e).local_iff D)).trans
    (finite_graph D atSite x src dst _ (fun e {_ _} f {_ _} => (tests e).carry (D.map f)))

end Mettapedia.GSLT.IndexedOperational.OperationalColimits
