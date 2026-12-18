module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringDescent

/-!
# Point tests read at a finite stage

A query written at one stage names points there. Both the subject
and these comparison points travel along the same route. A later
equation can identify distinct names, so local comparison at one
stage need not give the restriction of the final valuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage.FiringDescent

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.HennessyMilner (PosFormula)
open ModalReceipts (Question point)

noncomputable section

universe u

variable {Atom : Type u} {n : Nat} (X : IndDiagram (SharedStage n))

section Positive

/-- Only the forward implication is needed on literals. A map can
identify comparison points while preserving each positive test. -/
theorem move_points {S T : GSLT.{0}} (f : OperationalTranslation S T)
    (p : PosFormula Atom Unit) (labels : Atom → S.Term) (x : S.Term)
    (yes : (logic (fun a => point S (labels a))).psat p x) :
    (logic (fun a => point T (f.mapTerm (labels a)))).psat p (f.mapTerm x) := by
  induction p generalizing x with
  | top => trivial
  | bot => exact False.elim yes
  | atom a => exact f.mapEquiv yes
  | conj p q left right => exact ⟨left x yes.1,right x yes.2⟩
  | disj p q left right => exact Or.imp (left x) (right x) yes
  | dia label p ih =>
    cases label
    obtain ⟨y,step,hp⟩ := yes
    exact ⟨_,f.mapStep step,ih y hp⟩

abbrev here (i : X.I) (a : Atom → (X.F.obj i).State) :=
  logic (fun l => point (X.F.obj i).toGSLT (a l))

abbrev realized (i : X.I) (a : Atom → (X.F.obj i).State) :=
  logic (fun l => point (system X) (present X i (a l)))

theorem later_points {i j : X.I} (f : i ⟶ j) (p : PosFormula Atom Unit)
    (a : Atom → (X.F.obj i).State) (x : (X.F.obj i).State) (yes : (here X i a).psat p x) :
    (here X j (fun l => (X.F.map f).mapState (a l))).psat p ((X.F.map f).mapState x) :=
  move_points ((sharedOperational n).map (X.F.map f)) p a x yes

theorem labels_along {i j : X.I} (f : i ⟶ j) (a : Atom → (X.F.obj i).State) :
    (fun l => point (system X) (present X i (a l))) =
      (fun l => point (system X) (present X j ((X.F.map f).mapState (a l)))) :=
  funext fun l => congrArg (point (system X)) (along X f (a l))

theorem labels_comp {i j k : X.I} (f : i ⟶ j) (g : j ⟶ k) (a : Atom → (X.F.obj i).State) :
    (fun l => (X.F.map (f ≫ g)).mapState (a l)) =
      (fun l => (X.F.map g).mapState ((X.F.map f).mapState (a l))) := by
  funext l
  erw [X.F.map_comp,Hom.mapState_comp]

/-- A positive answer is witnessed using the actual comparison
procedures of one later stage. No test against the colimit is needed
at that stage. -/
theorem eventual_points (p : PosFormula Atom Unit) {i : X.I}
    (a : Atom → (X.F.obj i).State) (x : (X.F.obj i).State) :
    (realized X i a).psat p (present X i x) ↔
      ∃ (j : X.I) (f : i ⟶ j),
        (here X j (fun l => (X.F.map f).mapState (a l))).psat p ((X.F.map f).mapState x) := by
  constructor
  · intro yes
    induction p generalizing i x with
    | top => exact ⟨i,𝟙 _,trivial⟩
    | bot => exact False.elim yes
    | atom l =>
      obtain ⟨j,f,eq⟩ := (comparison_iff X x (a l)).mp yes
      exact ⟨j,f,(Movement.conversion_iff ..).mp eq⟩
    | conj p q left right =>
      obtain ⟨j,f,hp⟩ := left a x yes.1
      obtain ⟨k,g,hq⟩ := right a x yes.2
      obtain ⟨l,u,v,square⟩ := IsFiltered.span f g
      refine ⟨l,f ≫ u,?_⟩
      constructor
      · erw [labels_comp X f u a,X.F.map_comp,Hom.mapState_comp]
        exact later_points X u p _ _ hp
      · erw [square,labels_comp X g v a,X.F.map_comp,Hom.mapState_comp]
        exact later_points X v q _ _ hq
    | disj p q left right =>
      rcases yes with h|h
      · obtain ⟨j,f,t⟩ := left a x h
        exact ⟨j,f,.inl t⟩
      · obtain ⟨j,f,t⟩ := right a x h
        exact ⟨j,f,.inr t⟩
    | dia label p ih =>
      cases label
      obtain ⟨y,step,hp⟩ := yes
      obtain ⟨j,f,e,head,rfl⟩ := (step_iff X x y).mp step
      unfold realized at hp
      rw [labels_along X f a] at hp
      obtain ⟨k,g,h⟩ := ih (fun l => (X.F.map f).mapState (a l)) e.target hp
      refine ⟨k,f ≫ g,?_⟩
      erw [labels_comp X f g a,X.F.map_comp,Hom.mapState_comp,← head]
      exact ⟨_,(X.F.map g).mapStep ((Movement.covers ..).mp ⟨e,rfl⟩),h⟩
  · rintro ⟨j,f,yes⟩
    have result := move_points (includeAt X j) p _ _ yes
    rw [along X f x]
    unfold realized
    rw [labels_along X f a]
    exact result

/-- Finitely many queries can name different comparison points. They
are all witnessed along one route out of their common input stage. -/
theorem simultaneous_points {E : Type*} [Finite E] {i : X.I}
    (a : E → Atom → (X.F.obj i).State) (x : E → (X.F.obj i).State)
    (p : E → PosFormula Atom Unit) :
    (∀ e, (realized X i (a e)).psat (p e) (present X i (x e))) ↔
      ∃ (j : X.I) (f : i ⟶ j), ∀ e,
        (here X j (fun l => (X.F.map f).mapState (a e l))).psat (p e) ((X.F.map f).mapState (x e)) := by
  constructor
  · intro yes
    refine OperationalColimits.common_route i (fun e j f =>
      (here X j (fun l => (X.F.map f).mapState (a e l))).psat (p e)
        ((X.F.map f).mapState (x e))) ?_
      (fun e => (eventual_points X (p e) (a e) (x e)).mp (yes e))
    intro e j k f g h
    erw [labels_comp X f g (a e),X.F.map_comp,Hom.mapState_comp]
    exact later_points X g _ _ _ h
  · rintro ⟨j,f,h⟩ e
    exact (eventual_points X (p e) (a e) (x e)).mpr ⟨j,f,h e⟩

#print axioms simultaneous_points

end Positive

/-- A point test made locally is a restriction of the final test
exactly when no later arrow identifies a new pair of points. -/
theorem reflect_points_iff (i : X.I) :
    Function.Injective (includeAt X i).equationMap.onClasses ↔
      ∀ x y (j : X.I) (f : i ⟶ j), Nonempty (Movement.CheckedConversion
        ((X.F.map f).mapState x) ((X.F.map f).mapState y)) →
          (X.F.obj i).toGSLT.Equiv x y := by
  rw [← ModalReceipts.point_pullback_iff]
  constructor
  · intro test x y j f h
    change point (X.F.obj i).toGSLT y x
    erw [← test y]
    exact (comparison_iff X x y).mpr ⟨j,f,h⟩
  · intro reflects y
    apply Subtype.ext
    funext x
    apply propext
    change (system X).Equiv (present X i x) (present X i y) ↔ (X.F.obj i).toGSLT.Equiv x y
    refine ⟨fun h => ?_, (includeAt X i).mapEquiv⟩
    obtain ⟨j,f,proof⟩ := (comparison_iff X x y).mp h
    exact reflects x y j f proof

/-- Covering the successor classes suffices for the modalities. For
literal points read by the stage itself, the full Boolean logic also
requires reflection of equations. This is necessary already for atoms. -/
theorem local_points_iff {i : X.I} (lift : Lifts X i) :
    (∀ (p : Question (X.F.obj i).State) (x : (X.F.obj i).State),
      (realized X i id).sat p (present X i x) ↔ (here X i id).sat p x) ↔
        Function.Injective (includeAt X i).equationMap.onClasses := by
  rw [← ModalReceipts.point_pullback_iff]
  constructor
  · intro exactAt y
    exact Subtype.ext (funext fun x => propext (exactAt (.atom y) x))
  · intro points p x
    let V := fun y => point (system X) (present X i y)
    have agree : restrict X V i = point (X.F.obj i).toGSLT := funext points
    have result := native_iff X lift V p x
    rw [agree] at result
    exact result

theorem terminal_points {i : X.I} (last : IsTerminal i)
    (p : Question (X.F.obj i).State) (x : (X.F.obj i).State) :
    (realized X i id).sat p (present X i x) ↔ (here X i id).sat p x := by
  refine (local_points_iff X (terminal X last)).mpr ((reflect_points_iff X i).mpr ?_) p x
  intro a b j f proof
  let g := last.from j
  have retrace (z : (X.F.obj i).State) :
      (X.F.map g).mapState ((X.F.map f).mapState z) = z := by
    have eq : (X.F.map (f ≫ g)).mapState z = z := by
      rw [last.hom_ext (f ≫ g) (𝟙 _),X.F.map_id]
      exact Hom.mapState_id _ _
    erw [X.F.map_comp,Hom.mapState_comp] at eq
    exact eq
  have back := (X.F.map g).mapEquiv ((Movement.conversion_iff ..).mp proof)
  rw [retrace,retrace] at back
  exact back

/-- A later identification refutes the proposed negative literal,
independently of whether any new outgoing step was added. -/
theorem lost_negative {i j : X.I} (f : i ⟶ j) {x y : (X.F.obj i).State}
    (different : ¬ (X.F.obj i).toGSLT.Equiv x y)
    (same : Nonempty (Movement.CheckedConversion
      ((X.F.map f).mapState x) ((X.F.map f).mapState y))) :
    (here X i id).sat (.neg (.atom y)) x ∧
      ¬ (realized X i id).sat (.neg (.atom y)) (present X i x) :=
  ⟨different,fun no => no ((comparison_iff X x y).mpr ⟨j,f,same⟩)⟩

#print axioms move_points
#print axioms reflect_points_iff
#print axioms local_points_iff
#print axioms terminal_points
#print axioms lost_negative
#print axioms eventual_points

end

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage.FiringDescent
