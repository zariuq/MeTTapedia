module

public import Mettapedia.GSLT.Compilation.Correctness.ConeExecution

/-!
# Listed representatives of ind-morphisms

Representatives can be proposed independently at each object. At a
finite support, enumerate their ranks together with the words used to
postcompose their images. Additional finite requirements may always
be met when they are stable under further transport.

Only the joint equations of the requested support are checked. The
global assertion about a morphism requires a compatible family over
all objects. Equality of routes in the index category is stronger than
equality of their interpretations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives

open _root_.CategoryTheory
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)
open Control.ListedStageRoutes (StageArrow listed readRoute)
open ConeExecution (words)

universe u v w

def ranks : (n : Nat) → Nat → Fin n → Nat
  | 0,_ => Fin.elim0
  | 1,k => fun _ => k
  | n + 2,k => Fin.cases (diagonal k).1 (ranks (n + 1) (diagonal k).2)

theorem ranks_onto : ∀ n, Function.Surjective (ranks n)
  | 0 => fun _ => ⟨0,funext fun i => Fin.elim0 i⟩
  | 1 => fun v => ⟨v 0,funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
  | n+2 => fun v => by
    obtain ⟨j,h⟩ := ranks_onto (n+1) (fun i => v i.succ)
    obtain ⟨k,eq⟩ := exists_diagonal_eq (v 0) j
    refine ⟨k,funext fun i => ?_⟩
    refine Fin.cases ?_ (fun t => ?_) i
    · simp [ranks,eq]
    · simp [ranks,eq,h]

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- Jointly compare two candidate families at the same finite support. -/
theorem align {A : Type w} [Fintype A] (t : A → J) {p q : J}
    (l : ∀ a, t a ⟶ p) (r : ∀ a, t a ⟶ q) :
    ∃ k, ∃ u : p ⟶ k, ∃ v : q ⟶ k, ∀ a, l a ≫ u = r a ≫ v := by
  classical
  have aux (s : Finset A) :
      ∃ k, ∃ u : p ⟶ k, ∃ v : q ⟶ k, ∀ a ∈ s, l a ≫ u = r a ≫ v := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨k,u,v,_⟩ := IsFilteredOrEmpty.cocone_objs p q
      exact ⟨k,u,v,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨k,u,v,agree⟩ := ih
      obtain ⟨j,w,eq⟩ := IsFilteredOrEmpty.cocone_maps (l a ≫ u) (r a ≫ v)
      refine ⟨j,u ≫ w,v ≫ w,fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | m
      · simpa using eq
      · simpa using congrArg (· ≫ w) (agree _ m)
  obtain ⟨k,u,v,h⟩ := aux Finset.univ
  exact ⟨k,u,v,fun a => h a (Finset.mem_univ _)⟩



/-- Adjoin a finite diagram to a previously selected witness. The new
route from its origin continues the original route. -/
theorem extend_leg {A : Type w} [Fintype A] (t : A → J)
    {i : A} {j : J} (p : t i ⟶ j) :
    ∃ k, ∃ u : ∀ a, t a ⟶ k, ∃ q : j ⟶ k, p ≫ q = u i := by
  obtain ⟨l,v,_⟩ := IndDiagram.routes_for_fragment t []
  obtain ⟨m,left,right,_⟩ := IsFilteredOrEmpty.cocone_objs j l
  obtain ⟨k,q,eq⟩ := IsFilteredOrEmpty.cocone_maps (p ≫ left) (v i ≫ right)
  exact ⟨k,fun a => v a ≫ right ≫ q,left ≫ q,by simpa using eq⟩

/-- Finite questions can be solved independently. A later choice of
the same continuation for every occurrence of an object reconciles
their witnesses, even if the original routes disagree. -/
theorem together {A : Type w} [Fintype A] {E : Type*} [Finite E]
    (t : A → J) (Q : E → (k : J) → (∀ i, t i ⟶ k) → Prop)
    (stable : ∀ e {k l} (u : ∀ i, t i ⟶ k) (p : k ⟶ l),
      Q e k u → Q e l (fun i => u i ≫ p))
    (each : ∀ e, ∃ k u, Q e k u) : ∃ k u, ∀ e, Q e k u := by
  classical
  have aux (s : Finset E) : ∃ k u, ∀ e ∈ s, Q e k u := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨k,u,_⟩ := IndDiagram.routes_for_fragment t []
      exact ⟨k,u,by simp⟩
    | @insert e s _ ih =>
      obtain ⟨k,u,he⟩ := each e
      obtain ⟨l,v,other⟩ := ih
      obtain ⟨j,p,q,eq⟩ := align t u v
      refine ⟨j,fun i => v i ≫ q,fun f m => ?_⟩
      rcases Finset.mem_insert.mp m with rfl | rest
      · rw [← funext eq]
        exact stable _ _ p he
      · exact stable _ _ q (other f rest)
  let _ := Fintype.ofFinite E
  obtain ⟨j,u,h⟩ := aux Finset.univ
  exact ⟨j,u,fun e => h e (Finset.mem_univ e)⟩


/-- A rank can have no candidate, or several alternatives at one stage. -/
abbrev Listing {C : Type v} [Category.{u} C] (X Y : IndDiagram C) :=
  (i : X.I) → Nat → List (Σ j : Y.I, X.F.obj i ⟶ Y.F.obj j)

section
variable {C : Type v} [Category.{u} C] {X Y : IndDiagram C} [DecidableEq Y.I]
  {m n : Nat} (s : Fin m → X.I) (t : Fin n → Y.I)
  (edges : List (Σ i j : Fin m, s i ⟶ s j)) (links : List (Σ i j : Fin n, t i ⟶ t j))
  (target : Fin m → Fin n) (a : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (target i)))
  (supplier : Listing X Y) (arrows : Nat → Option (StageArrow Y.I))

/-- The diagonal first selects independently supplied maps and then
a word per receiver object. Arrows of the receiver commute as actual
index arrows. The squares from the source commute after interpretation. -/
structure Trial (rank : Nat) (k : Y.I) (u : ∀ j, t j ⟶ k) : Prop where
  supplied : ∀ i, ⟨t (target i),a i⟩ ∈ supplier (s i) (ranks m (diagonal rank).1 i)
  selected : ∀ j, readRoute arrows (t j) (words n (diagonal rank).2 j) = some ⟨k,u j⟩
  coherent : ∀ e ∈ links, e.2.2 ≫ u e.2.1 = u e.1
  squares : ∀ e ∈ edges, X.F.map e.2.2 ≫ a e.2.1 ≫ Y.F.map (u (target e.2.1)) =
    a e.1 ≫ Y.F.map (u (target e.1))

variable {arrows}
  (generates : ∀ {i j : Y.I} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
  {f : X.value ⟶ Y.value} (rep : ∀ i, Represents f (s i) (t (target i)) (a i))
  (offered : ∀ i, ∃ q, ⟨t (target i),a i⟩ ∈ supplier (s i) q)

include generates rep offered in
/-- Additional positive tests and the commuting requirements can be
witnessed at the very same rank. No cocone on the selected source
objects and no single global stage bound are required. -/
theorem joint_iff (P : (k : Y.I) → (∀ j, t j ⟶ k) → Prop)
    (stable : ∀ {k l} (u : ∀ j, t j ⟶ k) (p : k ⟶ l),
      P k u → P l (fun i => u i ≫ p)) :
    (∃ k u, P k u) ↔
      ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧ P k u := by
  constructor
  · rintro ⟨k,u,ok⟩
    obtain ⟨l,v,compatible,commutes⟩ := IndDiagram.common_stage s t edges links target a rep
    obtain ⟨j,p,q,same⟩ := align t u v
    obtain ⟨r,rr⟩ := ConeExecution.listed_routes generates t (fun i => v i ≫ q)
    choose chosen present using offered
    obtain ⟨b,hb⟩ := ranks_onto m chosen
    obtain ⟨rank,number⟩ := exists_diagonal_eq b r
    have eq : (fun i => u i ≫ p) = (fun i => v i ≫ q) := funext same
    have done := stable u p ok
    rw [eq] at done
    refine ⟨rank,j,_,⟨?_,?_,?_,?_⟩,done⟩
    · simpa only [number,hb] using present
    · simpa only [number] using rr
    · intro e mem
      simpa only [Category.assoc] using congrArg (· ≫ q) (compatible e mem)
    · intro e mem
      simpa only [Functor.map_comp,Category.assoc] using
        congrArg (· ≫ Y.F.map q) (commutes e mem)
  · rintro ⟨_,_,_,_,ok⟩
    exact ⟨_,_,ok⟩


include generates rep offered in
/-- A single rank handles every query in a finite family. This also
covers empty families, when one wants just the commuting witnesses. -/
theorem family_iff {E : Type*} [Finite E] (Q : E → (k : Y.I) → (∀ j, t j ⟶ k) → Prop)
    (stable : ∀ e {k l} (u : ∀ j, t j ⟶ k) (p : k ⟶ l),
      Q e k u → Q e l (fun i => u i ≫ p)) :
    (∀ e, ∃ k u, Q e k u) ↔
      ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧ ∀ e, Q e k u := by
  rw [← joint_iff s t edges links target a supplier generates rep offered
    (fun k u => ∀ e, Q e k u) (fun u p h e => stable e u p (h e))]
  exact ⟨together t Q stable,fun ⟨_,_,h⟩ e => ⟨_,_,h e⟩⟩


include generates rep offered in
/-- Equality on a finite support can require a later target stage,
possibly after maps that identify terms. A single tuple of target
words suffices for all supported objects and all their squares. This
asserts equality only after restriction to the indicated objects. -/
theorem equal_on_support {g : X.value ⟶ Y.value} (second : Fin m → Fin n)
    (b : ∀ i, X.F.obj (s i) ⟶ Y.F.obj (t (second i)))
    (other : ∀ i, Represents g (s i) (t (second i)) (b i)) :
    (∀ i, X.ι (s i) ≫ f = X.ι (s i) ≫ g) ↔
      ∃ rank k u, Trial s t edges links target a supplier arrows rank k u ∧
        (∀ i, a i ≫ Y.F.map (u (target i)) = b i ≫ Y.F.map (u (second i))) ∧
        (∀ e ∈ edges, X.F.map e.2.2 ≫ b e.2.1 ≫ Y.F.map (u (second e.2.1)) =
          b e.1 ≫ Y.F.map (u (second e.1))) := by
  constructor
  · intro same
    let agree (i : Fin m) (k : Y.I) (u : ∀ j, t j ⟶ k) :=
      a i ≫ Y.F.map (u (target i)) = b i ≫ Y.F.map (u (second i))
    have stable (i) {k l} (u : ∀ j, t j ⟶ k) (p : k ⟶ l) (h : agree i k u) :
        agree i l (fun j => u j ≫ p) := by
      unfold agree at *
      simpa only [Functor.map_comp,Category.assoc] using congrArg (· ≫ Y.F.map p) h
    have find (i : Fin m) : ∃ k u, agree i k u := by
      have secondRep : Represents f (s i) (t (second i)) (b i) := (other i).trans (same i).symm
      obtain ⟨k,u,_⟩ := IndDiagram.routes_for_fragment t []
      obtain ⟨l,w,eq⟩ := ((rep i).post (u (target i))).equalize (secondRep.post (u (second i)))
      refine ⟨l,fun j => u j ≫ w,?_⟩
      simpa only [agree,Functor.map_comp,Category.assoc] using eq
    obtain ⟨rank,k,u,trial,seen⟩ :=
      (family_iff s t edges links target a supplier generates rep offered agree stable).mp find
    refine ⟨rank,k,u,trial,seen,?_⟩
    intro e mem
    unfold agree at seen
    rw [← seen,← seen]
    exact trial.squares _ mem
  · rintro ⟨_,_,u,_,same,_⟩ i
    have l := (rep i).post (u (target i))
    have r := (other i).post (u (second i))
    rw [same] at l
    exact Eq.trans (Eq.symm l) r


end



section Generators

variable {C : Type v} [Category.{u} C] {X Y : IndDiagram C} [DecidableEq Y.I]
  (stage : X.I → Y.I) (leg : ∀ i, X.F.obj i ⟶ Y.F.obj (stage i))
  (source : Nat → Option (StageArrow X.I)) (receiver : Nat → Option (StageArrow Y.I))

/-- Each generator is checked using a finite pair of continuation
words. Legs arriving at the same object share a continuation. -/
def Square {i j : X.I} (e : i ⟶ j) : Prop :=
  ∃ k, ∃ p : stage j ⟶ k, ∃ q : stage i ⟶ k, ∃ w v,
    readRoute receiver (stage j) w = some ⟨k,p⟩ ∧
    readRoute receiver (stage i) v = some ⟨k,q⟩ ∧
    (∀ h : stage j = stage i, eqToHom h ≫ q = p) ∧
    (X.F.map e ≫ leg j) ≫ Y.F.map p = leg i ≫ Y.F.map q

/-- All the local generator tests suffice for the existence and
uniqueness of the actual ind-morphism, provided the same representatives
are used across supports. In particular there is no finiteness condition
on the source graph. -/
theorem unique_iff_generators
    (fromSource : ∀ {i j : X.I} (e : i ⟶ j), (listed source).multiplicativeClosure e)
    (fromTarget : ∀ {i j : Y.I} (e : i ⟶ j), (listed receiver).multiplicativeClosure e) :
    (∃! f : X.value ⟶ Y.value, ∀ i, Represents f i (stage i) (leg i)) ↔
      ∀ {i j} (e : i ⟶ j), listed source e → Square stage leg receiver e := by
  constructor
  · rintro ⟨f,rep,_⟩ i j e _
    obtain ⟨k,p,q,square⟩ := ((rep i).iff _).mp ((rep j).pre e)
    have common : ∃ l, ∃ u : k ⟶ l, ∀ h : stage j = stage i, eqToHom h ≫ q ≫ u = p ≫ u := by
      by_cases h : stage j = stage i
      · obtain ⟨l,u,eq⟩ := IsFilteredOrEmpty.cocone_maps (eqToHom h ≫ q) p
        exact ⟨l,u,fun _ => by simpa using eq⟩
      · exact ⟨k,𝟙 _,fun eq => (h eq).elim⟩
    obtain ⟨l,u,h⟩ := common
    obtain ⟨w,uw⟩ := Control.ListedStageRoutes.generated_reads (fromTarget (p ≫ u))
    obtain ⟨v,uv⟩ := Control.ListedStageRoutes.generated_reads (fromTarget (q ≫ u))
    exact ⟨l,p ≫ u,q ≫ u,w,v,uw,uv,h,by
      simpa only [Functor.map_comp, Category.assoc] using congrArg (· ≫ Y.F.map u) square⟩
  · intro test
    let atSource (i) := Ind.yoneda.map (leg i) ≫ Y.ι (stage i)
    have natural {i j} (e : i ⟶ j) :
        Ind.yoneda.map (X.F.map e) ≫ atSource j = atSource i := by
      induction fromSource e with
      | of edge mem =>
        obtain ⟨k,p,q,_,_,_,_,_,eq⟩ := test edge mem
        exact (by simpa only [Functor.map_comp,Category.assoc,atSource] using
          (Y.eq_iff _ _).mpr ⟨k,p,q,eq⟩)
      | id => simp
      | comp_of left right _ member ih =>
        obtain ⟨k,p,q,_,_,_,_,_,eq⟩ := test right member
        rw [Functor.map_comp,Functor.map_comp,Category.assoc]
        rw [← ih]
        exact congrArg (Ind.yoneda.map (X.F.map left) ≫ ·) (by
          simpa only [Functor.map_comp,Category.assoc,atSource] using
            (Y.eq_iff _ _).mpr ⟨k,p,q,eq⟩)
    let family : IndDiagram.Family X Y :=
      ⟨stage,leg,fun e => (Y.eq_iff _ _).mp (by
        rw [Functor.map_comp,Category.assoc]
        exact natural e)⟩
    exact ⟨family.hom,family.rep,fun _ h => ((family.hom_eq_iff _).mpr h).symm⟩

end Generators

end Mettapedia.GSLT.Compilation.Correctness.ListedRepresentatives
