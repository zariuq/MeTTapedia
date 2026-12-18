module

public import Mettapedia.CategoryTheory.IndLaxRelActions

/-!
# Single-valued transport from local choices in filtered diagrams

A partial action need only be populated at each source element on
some representative, which can depend on that element. Then the
images of a class are unique just when two answers to the same
stage question agree after some transition. A chosen source
transition need not lift all alternatives.

For composition, uniqueness for the second map lets us redo it
where the first map arrived. Uniqueness for the composite gives
the reverse inclusion if both maps are populated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor.Presentation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe v u

variable {C : Type u} [Category.{v} C] {R : LaxRelFunctor.{v} C}
variable {X Y Z : IndDiagram C}
variable (P : Presentation R X) (Q : Presentation R Y) (S : Presentation R Z)

def Populated (f : X.value ⟶ Y.value) : Prop :=
  ∀ (i : X.I) (x : R.obj (X.F.obj i)),
    ∃ (j : Y.I) (a : X.F.obj i ⟶ Y.F.obj j) (y : R.obj (Y.F.obj j)),
      Represents f i j a ∧ R.rel a x y

/-- Only one leg at a time, with both operands given at the same stage.
The later transition can depend on the input and both of its images. -/
def LocalAgreement (f : X.value ⟶ Y.value) : Prop :=
  ∀ ⦃i : X.I⦄ ⦃j : Y.I⦄ ⦃a : X.F.obj i ⟶ Y.F.obj j⦄, Represents f i j a →
    ∀ ⦃x : R.obj (X.F.obj i)⦄ ⦃y z : R.obj (Y.F.obj j)⦄, R.rel a x y → R.rel a x z →
      ∃ (k : Y.I) (t : j ⟶ k), Q.step t y = Q.step t z

variable {P Q S} {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}

theorem Populated.total (ready : Populated (R := R) f) (p : P.Evidence) :
    ∃ q, P.Act Q f p q := by
  obtain ⟨i,x,rfl⟩ := P.exists_ι p
  obtain ⟨j,a,y,h,r⟩ := ready i x
  exact ⟨_,i,j,a,x,y,h,rfl,rfl,r⟩

theorem LocalAgreement.legs (h : Q.LocalAgreement f)
    {i : X.I} {j k : Y.I} {a : X.F.obj i ⟶ Y.F.obj j} {b : X.F.obj i ⟶ Y.F.obj k}
    (ha : Represents f i j a) (hb : Represents f i k b)
    {x : R.obj (X.F.obj i)} {y : R.obj (Y.F.obj j)} {z : R.obj (Y.F.obj k)}
    (first : R.rel a x y) (second : R.rel b x z) : Q.ι j y = Q.ι k z := by
  obtain ⟨l,u,v,e⟩ := (hb.iff a).mp ha
  have one := R.rel_comp _ _ first (Q.rel_step u y)
  have two := R.rel_comp _ _ second (Q.rel_step v z)
  rw [← e] at two
  obtain ⟨m,t,same⟩ := h (represents_transition ha u) one two
  rw [← Q.ι_step u,← Q.ι_step v,← Q.ι_step t,← Q.ι_step t (Q.step v z),same]

theorem LocalAgreement.unique (h : Q.LocalAgreement f) (ready : Populated (R := R) f)
    {p : P.Evidence} {q r : Q.Evidence} (first : P.Act Q f p q) (second : P.Act Q f p r) :
    q = r := by
  obtain ⟨i,j,a,x,y,ha,rfl,rfl,one⟩ := first
  obtain ⟨i',k,b,x',z,hb,same,rfl,two⟩ := second
  obtain ⟨l,u,v,e⟩ := (P.ι_eq_iff x x').mp same.symm
  obtain ⟨m,c,w,hc,third⟩ := ready l (P.step u x)
  refine (h.legs ha (represents_before hc u) one (R.rel_comp _ _ (P.rel_step u x) third)).trans ?_
  rw [e] at third
  exact (h.legs hb (represents_before hc v) two (R.rel_comp _ _ (P.rel_step v x') third)).symm

theorem local_iff (P : Presentation R X) (Q : Presentation R Y) (ready : Populated (R := R) f) :
    Q.LocalAgreement f ↔ ∀ p, ∃! q, P.Act Q f p q := by
  constructor
  · intro h p
    obtain ⟨q,hq⟩ := ready.total (Q := Q) p
    exact ⟨q,hq,fun _ other => h.unique ready other hq⟩
  · intro all i j a ha x y z hy hz
    obtain ⟨q,_,only⟩ := all (P.ι i x)
    have one := only (Q.ι j y) ⟨i,j,a,x,y,ha,rfl,rfl,hy⟩
    have two := only (Q.ι j z) ⟨i,j,a,x,z,ha,rfl,rfl,hz⟩
    obtain ⟨k,u,v,e⟩ := (Q.ι_eq_iff y z).mp (one.trans two.symm)
    let w := IsFiltered.coeqHom u v
    refine ⟨_,u ≫ w,?_⟩
    calc
      _ = Q.step w (Q.step u y) := Q.step_comp _ _ _
      _ = Q.step (v ≫ w) z := by rw [e,Q.step_comp]
      _ = _ := by rw [show u ≫ w = v ≫ w from IsFiltered.coeq_condition u v]

#print axioms local_iff

/-- Start the second map at the actual receiving record of the first.
Every chosen second image is thereby a legal composite image. -/
theorem Populated.continueAt (ready : Populated (R := R) g) (S : Presentation R Z)
    {p : P.Evidence} {q : Q.Evidence} (first : P.Act Q f p q) :
    ∃ r, Q.Act S g q r ∧ P.Act S (f ≫ g) p r := by
  obtain ⟨i,j,a,x,y,ha,rfl,rfl,one⟩ := first
  obtain ⟨k,b,z,hb,two⟩ := ready j y
  exact ⟨S.ι k z,⟨j,k,b,y,z,hb,rfl,rfl,two⟩,
    ⟨i,k,a ≫ b,x,z,ha.comp hb,rfl,rfl,R.rel_comp _ _ one two⟩⟩

theorem LocalAgreement.compose (agree : S.LocalAgreement g) (ready : Populated (R := R) g)
    {p : P.Evidence} {q : Q.Evidence} {r : S.Evidence}
    (first : P.Act Q f p q) (second : Q.Act S g q r) : P.Act S (f ≫ g) p r := by
  obtain ⟨_,next,composite⟩ := ready.continueAt S first
  rwa [← agree.unique ready next second]

theorem Populated.comp (first : Populated (R := R) f) (second : Populated (R := R) g) :
    Populated (R := R) (f ≫ g) := by
  intro i x
  obtain ⟨j,a,y,ha,one⟩ := first i x
  obtain ⟨k,b,z,hb,two⟩ := second j y
  exact ⟨k,_,_,ha.comp hb,R.rel_comp _ _ one two⟩

/-- No condition on competing proofs of the first map or on how its
images factor through transitions of the middle diagram. -/
theorem local_comp_iff (P : Presentation R X) (Q : Presentation R Y)
    (first : Populated (R := R) f) (second : Populated (R := R) g)
    (last : S.LocalAgreement g) (direct : S.LocalAgreement (f ≫ g))
    (p : P.Evidence) (r : S.Evidence) :
    P.Act S (f ≫ g) p r ↔ ∃ q, P.Act Q f p q ∧ Q.Act S g q r := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := first.total (Q := Q) p
    obtain ⟨t,ht,prod⟩ := second.continueAt S hq
    exact ⟨q,hq,direct.unique (first.comp second) prod h ▸ ht⟩
  · rintro ⟨_,hq,hr⟩
    exact last.compose second hq hr

#print axioms local_comp_iff

end Mettapedia.CategoryTheory.LaxRelFunctor.Presentation
