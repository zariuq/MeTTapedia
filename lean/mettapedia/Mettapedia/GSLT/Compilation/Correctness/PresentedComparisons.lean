module

public import Mettapedia.GSLT.Compilation.Correctness.PresentedSearch

/-!
# Comparing stage maps in a presented ind-object

A map into an ind-object can have several representatives. Comparing the
representatives at their first common stage can fail. The search revisits
the comparison after every finite extension of the routes and their
equational certificates. All queries share exactly one continuation
from each receiving origin.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u v w

variable {J : Type u} [SmallCategory J] [DecidableEq J] (P : Presentation J)
  (free : P.Free) (certs : P.Supported) {S : Finset J} {edges : List Nat}
  (good : P.Inside S edges)

include free certs good in
/-- A finite family of observations stable under further transport
admits a common certified support. In particular two occurrences of a
single object have the same continuation. -/
theorem one_cone {E : Type w} [Finite E]
    (Q : E → (k : Quotient P.relation) → (∀ i : S, P.project.obj i.val ⟶ k) → Prop)
    (stable : ∀ e {k l} (u : ∀ i : S, P.project.obj i.val ⟶ k) (p : k ⟶ l),
      Q e k u → Q e l (fun i => u i ≫ p)) :
    (∀ e, ∃ k u, Q e k u) ↔
      ∃ k w r, P.Certified S edges k w r ∧
        ∀ e, Q e (P.project.obj k) (fun i => P.project.map (r i.val i.property)) := by
  constructor
  · intro each
    let _ := P.filtered free certs
    obtain ⟨k,u,ok⟩ :=
      ListedRepresentatives.together (fun i : S => P.project.obj i.val) Q stable each
    obtain ⟨l,w,r,p,cert,agrees⟩ := P.align free certs good
      (fun i : S => i.val) (fun i => i.property) u
    refine ⟨l,w,r,cert,fun e => ?_⟩
    rw [← funext agrees]
    exact stable e u p (ok e)
  · rintro ⟨_,_,_,_,run⟩ e
    exact ⟨_,_,run e⟩

variable {C : Type v} [Category.{u} C] (F : J ⥤ C) (h : P.Respects F)

/-- A cospan of representatives with a common domain. Its legs can
arrive at different objects of the finite support. -/
structure Pair (S : Finset J) where
  domain : C
  left : S
  right : S
  first : domain ⟶ F.obj left.val
  second : domain ⟶ F.obj right.val

namespace Pair

variable {P F} (p : Pair F S)

/-- The comparison after chosen routes, before forming any colimit. -/
def matchesAt (k : J) (r : ∀ i ∈ S, i ⟶ k) : Prop :=
  p.first ≫ F.map (r _ p.left.property) = p.second ≫ F.map (r _ p.right.property)

/-- The same comparison independent of any chosen continuation. -/
def agrees (free : P.Free) (certs : P.Supported) (h : P.Respects F) : Prop :=
  let D := P.diagram free certs F h
  Ind.yoneda.map p.first ≫ D.ι (P.project.obj p.left.val) =
    Ind.yoneda.map p.second ≫ D.ι (P.project.obj p.right.val)

def joined (free : P.Free) (certs : P.Supported) (h : P.Respects F)
    (k : Quotient P.relation) (r : ∀ i : S, P.project.obj i.val ⟶ k) : Prop :=
  let D := P.diagram free certs F h
  p.first ≫ D.F.map (r p.left) = p.second ≫ D.F.map (r p.right)

private theorem advance (D : IndDiagram C) {x : C} {i j k l : D.I}
    {f : x ⟶ D.F.obj i} {g : x ⟶ D.F.obj j}
    {r : i ⟶ k} {s : j ⟶ k} (u : k ⟶ l)
    (ok : f ≫ D.F.map r = g ≫ D.F.map s) :
    f ≫ D.F.map (r ≫ u) = g ≫ D.F.map (s ≫ u) := by
  simpa only [Functor.map_comp,Category.assoc] using congrArg (· ≫ D.F.map u) ok

theorem extend (D : IndDiagram C) {V : Type w} [Fintype V] (t : V → D.I)
    (a b : V) {x : C} (f : x ⟶ D.F.obj (t a)) (g : x ⟶ D.F.obj (t b))
    (eq : Ind.yoneda.map f ≫ D.ι (t a) = Ind.yoneda.map g ≫ D.ι (t b)) :
    ∃ (k : D.I) (r : ∀ i, t i ⟶ k), f ≫ D.F.map (r a) = g ≫ D.F.map (r b) := by
  obtain ⟨k,v,_⟩ := IndDiagram.routes_for_fragment t []
  have now : Ind.yoneda.map (f ≫ D.F.map (v a)) ≫ D.ι k =
      Ind.yoneda.map (g ≫ D.F.map (v b)) ≫ D.ι k := by
    simpa only [Functor.map_comp,Category.assoc,IndDiagram.ι_naturality] using eq
  obtain ⟨l,u,w,same⟩ := (D.eq_iff _ _).mp now
  obtain ⟨m,c,merge⟩ := IsFilteredOrEmpty.cocone_maps u w
  refine ⟨m,fun i => v i ≫ u ≫ c,?_⟩
  calc
    _ = g ≫ D.F.map (v b ≫ w ≫ c) := by
      simpa only [Functor.map_comp,Category.assoc] using congrArg (· ≫ D.F.map c) same
    _ = _ := by rw [merge]

theorem later {k l : Quotient P.relation} (r : ∀ i : S, P.project.obj i.val ⟶ k) (u : k ⟶ l)
    (ok : p.joined free certs h k r) : p.joined free certs h l (fun i => r i ≫ u) :=
  advance (P.diagram free certs F h) (x := p.domain)
    (i := P.project.obj p.left.val) (j := P.project.obj p.right.val) (k := k) (l := l)
    (r := r p.left) (s := r p.right)
    (f := p.first) (g := p.second) u ok

/-- Two arbitrary witnessing legs can be forced to use the selected
joint routes, even when both representatives start at the same object. -/
theorem agrees_iff :
    p.agrees free certs h ↔ ∃ k r, p.joined free certs h k r := by
  let D := P.diagram free certs F h
  let t (i : S) := P.project.obj i.val
  constructor
  · exact extend D t p.left p.right p.first p.second
  · rintro ⟨_,r,ok⟩
    exact (D.eq_iff (j := t p.left) (k := t p.right) p.first p.second).mpr
      ⟨_,r p.left,r p.right,ok⟩

end Pair

include free certs good h in
theorem comparisons {E : Type w} [Finite E] (p : E → Pair F S) :
    (∀ e, (p e).agrees free certs h) ↔
      ∃ k w r, P.Certified S edges k w r ∧ ∀ e, (p e).matchesAt k r := by
  refine (forall_congr' fun e => (p e).agrees_iff free certs h).trans ?_
  exact P.one_cone free certs good (fun e => (p e).joined free certs h)
    (fun e => (p e).later free certs h)

#print axioms comparisons

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Presentation
