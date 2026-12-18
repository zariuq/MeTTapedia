module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringModal
public import Mettapedia.CategoryTheory.IndExtensionColimits
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Descent of observations on the filtered realization of typed firings

The extension to the ind-category and the explicit operational colimit
are compared by their canonical isomorphism. The stage inputs and the
equations of the realization are identified separately. Filteredness
allows parallel arrows and does not require injectivity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage.FiringDescent

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.HennessyMilner (SystemTranslation PosFormula)
open OperationalColimits (realization inclusion inject_along term_from_stage
  StageTerm equivalent_iff_has_stage_equation stage_relation_same_route_iff
  reduction_from_stage_iff)
open ModalReceipts (Question point)

noncomputable section

universe u

variable {n : Nat} (X : IndDiagram (SharedStage n))

abbrev interpretation (n : Nat) : Ind (SharedStage n) ⥤ OperationalTheory :=
  IndDiagram.extend (sharedOperational n) (realization _)

abbrev system := ((interpretation n).obj X.value).theory

def comparison : (interpretation n).obj X.value ≅ ⟨indAmbient X⟩ :=
  IndDiagram.extendIso (sharedOperational n) (realization _) X

/-- Apply the extension to the actual presentation leg. -/
abbrev includeAt (i : X.I) : OperationalTranslation (X.F.obj i).toGSLT (system X) :=
  IndDiagram.point (sharedOperational n) (realization _) (X.ι i)

abbrev present (i : X.I) (x : (X.F.obj i).State) := (includeAt X i).mapTerm x

/-- Align an arbitrary user presentation with the one used by the
extension. No particular factorization of its stage maps is required. -/
theorem present_eq (i : X.I) (x : (X.F.obj i).State) :
    present X i x = (comparison X).inv.mapTerm (Movement.point X i x) := by
  obtain ⟨j,a,h⟩ := IndDiagram.factor_leg (X.ι i)
  have rep : IndDiagram.Represents (IndDiagram.presentationIso X.value).inv i j a := by
    unfold IndDiagram.Represents
    rw [← h,IndDiagram.leg,Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have equal := (IndDiagram.point_eq (sharedOperational n) (realization _) h).trans
    (IndDiagram.ι_descend (sharedOperational n) (realization _ X)
      (realization _ (IndDiagram.ofInd X.value)) rep).symm
  exact congrArg (fun f => f.mapTerm x) equal

theorem read_present (i : X.I) (x : (X.F.obj i).State) :
    (comparison X).hom.mapTerm (present X i x) = Movement.point X i x := by
  rw [present_eq]
  exact OperationalTheory.inverse (comparison X).symm _

theorem represented (x : (system X).Term) :
    ∃ i a, present X i a = x := by
  obtain ⟨i,a,h⟩ := term_from_stage (X.F ⋙ sharedOperational n) ((comparison X).hom.mapTerm x)
  exact ⟨i,a,(present_eq X i a).trans ((congrArg (comparison X).inv.mapTerm h).trans
    (OperationalTheory.inverse (comparison X) x))⟩

theorem along {i j : X.I} (f : i ⟶ j) (x : (X.F.obj i).State) :
    present X i x = present X j ((X.F.map f).mapState x) := by
  rw [present_eq,present_eq]
  exact congrArg (comparison X).inv.mapTerm (inject_along (X.F ⋙ sharedOperational n) f x)

/-- For maps of ind-objects the pullback of a test can therefore be
calculated at any representing leg. -/
theorem mapped {Y : IndDiagram (SharedStage n)} {f : X.value ⟶ Y.value}
    {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}
    (h : IndDiagram.Represents f i j a) (x : (X.F.obj i).State) :
    ((interpretation n).map f).mapTerm (present X i x) = present Y j (a.mapState x) := by
  have act := IndDiagram.point_map (sharedOperational n) (realization _) (X.ι i) f
  rw [← h,← IndDiagram.map_point] at act
  exact congrArg (fun m => m.mapTerm x) act

/-- The extension of the *events* and the extension of the operational
system give the same steps. Both endpoints are compared at the chosen
presentation, retaining the actual event in the witness. -/
theorem event_iff (x y : (system X).Term) :
    (system X).Step x y ↔
    ∃ e : (Movement.extension n).obj X.value,
      (Movement.span n).boundary X ((Movement.identify X).hom e) =
        ((comparison X).hom.mapTerm x,(comparison X).hom.mapTerm y) := by
  constructor
  · intro step
    obtain ⟨⟨event,ends⟩⟩ := (ModalReceipts.events X).witness ((comparison X).hom.mapStep step)
    refine ⟨(Movement.identify X).inv event,?_⟩
    rw [show (Movement.identify X).hom ((Movement.identify X).inv event) = event from
      ConcreteCategory.congr_hom (Movement.identify X).inv_hom_id event]
    exact ends
  · rintro ⟨e,ends⟩
    have observed := (ModalReceipts.events X).erase ⟨(Movement.identify X).hom e,ends⟩
    have back := (comparison X).inv.mapStep observed
    rw [OperationalTheory.inverse,OperationalTheory.inverse] at back
    exact back

/-- A single arrow suffices to compare two names from the same stage.
The equation at its end has replayable object and index certificates. -/
theorem comparison_iff {i : X.I} (x y : (X.F.obj i).State) :
    (system X).Equiv (present X i x) (present X i y) ↔
      ∃ j, ∃ f : i ⟶ j, Nonempty (Movement.CheckedConversion
        ((X.F.map f).mapState x) ((X.F.map f).mapState y)) := by
  constructor
  · intro eq
    have observed := (comparison X).hom.mapEquiv eq
    rw [read_present,read_present] at observed
    let D := X.F ⋙ sharedOperational n
    obtain ⟨j,f,h⟩ := (stage_relation_same_route_iff D (fun k => (D.obj k).theory.Equiv)
      (fun {_ _} a {_ _} => (D.map a).mapEquiv) x y).mp
      ((equivalent_iff_has_stage_equation D).mp observed)
    exact ⟨j,f,(Movement.conversion_iff ..).mpr h⟩
  · rintro ⟨j,f,⟨c⟩⟩
    rw [along X f x,along X f y]
    exact (includeAt X j).mapEquiv ((Movement.conversion_iff ..).mp ⟨c⟩)

/-- The realized step relation is generated by actual movements at
future images of this very input. -/
theorem step_iff {i : X.I} (x : (X.F.obj i).State) (y : (system X).Term) :
    (system X).Step (present X i x) y ↔
      ∃ j, ∃ f : i ⟶ j, ∃ e : Movement (X.F.obj j),
        e.source = (X.F.map f).mapState x ∧ present X j e.target = y := by
  constructor
  · intro step
    have observed := (comparison X).hom.mapStep step
    rw [read_present] at observed
    obtain ⟨j,f,z,fire,same⟩ := (reduction_from_stage_iff
      (X.F ⋙ sharedOperational n) (site := i) x _).mp observed
    obtain ⟨e,ends⟩ := (Movement.covers ..).mpr fire
    obtain ⟨src,rfl⟩ := Prod.mk.inj ends
    exact ⟨j,f,e,src,(present_eq X j _).trans ((congrArg (comparison X).inv.mapTerm same).trans
      (OperationalTheory.inverse (comparison X) y))⟩
  · rintro ⟨j,f,e,src,rfl⟩
    rw [along X f x,← src]
    exact (includeAt X j).mapStep ((Movement.covers ..).mp ⟨e,rfl⟩)

section Predicates

variable (P : ∀ i, (X.F.obj i).State → Prop)

/-- It suffices to compare successful finite conversion packets and
individual diagram arrows. -/
structure Coherent : Prop where
  converts : ∀ i x y (p : Movement.ConversionPacket (X.F.obj i)) k,
    p.verify x y k → (P i x ↔ P i y)
  moves : ∀ {i j} (f : i ⟶ j) x, P i x ↔ P j ((X.F.map f).mapState x)

def assemble (h : Coherent X P) : EquationPredicate (indAmbient X) where
  val := Quot.lift (fun t : StageTerm (X.F ⋙ sharedOperational n) => P t.1 t.2) (by
    rintro _ _ ⟨f,x⟩
    exact propext (h.moves f x))
  property := by
    intro x y eq
    obtain ⟨i,a,b,rfl,rfl,same⟩ := (equivalent_iff_has_stage_equation
      (X.F ⋙ sharedOperational n)).mp eq
    obtain ⟨p,k,later⟩ := (Movement.packet_iff ..).mp same
    exact h.converts i a b p k (later k le_rfl)

def descend (h : Coherent X P) : EquationPredicate (system X) :=
  (comparison X).hom.equationMap.pullback (assemble X P h)

theorem read_descend (h : Coherent X P) (i : X.I) (x : (X.F.obj i).State) :
    descend X P h (present X i x) ↔ P i x := by
  change assemble X P h ((comparison X).hom.mapTerm (present X i x)) ↔ _
  rw [read_present]
  rfl

theorem descends_iff :
    (∃! Q : EquationPredicate (system X), ∀ i x, Q (present X i x) ↔ P i x) ↔
      Coherent X P := by
  constructor
  · rintro ⟨Q,read,_⟩
    constructor
    · intro i x y p k ok
      exact (read i x).symm.trans ((Q.property ((includeAt X i).mapEquiv
        (Movement.ConversionPacket.sound ok))).trans (read i y))
    · intro i j f x
      rw [← read,← read,along X f]
  · intro h
    refine ⟨descend X P h,read_descend X P h,?_⟩
    intro Q read
    apply Subtype.ext
    funext y
    obtain ⟨i,x,rfl⟩ := represented X y
    exact propext ((read i x).trans (read_descend X P h i x).symm)

end Predicates

/-- No compatible test can separate two representatives precisely
when their images eventually agree modulo a checked conversion. The
two origins may be different and the arrows need not be injective. -/
theorem indistinguishable_iff {i j : X.I} (x : (X.F.obj i).State) (y : (X.F.obj j).State) :
    (∀ P, Coherent X P → (P i x ↔ P j y)) ↔
      ∃ (k : X.I) (a : i ⟶ k) (b : j ⟶ k),
        Nonempty (Movement.CheckedConversion ((X.F.map a).mapState x) ((X.F.map b).mapState y)) := by
  constructor
  · intro same
    let V := point (system X) (present X j y)
    let P := fun i x => V (present X i x)
    have coherent : Coherent X P := by
      apply (descends_iff X P).mp
      refine ⟨V,fun _ _ => Iff.rfl,?_⟩
      intro Q h
      apply Subtype.ext
      funext t
      obtain ⟨l,z,rfl⟩ := represented X t
      exact propext (h l z)
    have eq : (system X).Equiv (present X i x) (present X j y) :=
      (same P coherent).mpr ((system X).equations.iseqv.refl _)
    let a := IsFiltered.leftToMax i j
    let b := IsFiltered.rightToMax i j
    rw [along X a,along X b y] at eq
    obtain ⟨k,g,checked⟩ := (comparison_iff X _ _).mp eq
    refine ⟨k,a ≫ g,b ≫ g,?_⟩
    erw [X.F.map_comp,X.F.map_comp,Hom.mapState_comp,Hom.mapState_comp]
    exact checked
  · rintro ⟨k,a,b,⟨packet⟩⟩ P h
    exact (h.moves a x).trans ((h.converts k _ _ packet.packet _ (packet.verified _ le_rfl)).trans
      (h.moves b y).symm)

section Positive

variable {Atom : Type u} (V : Atom → EquationPredicate (system X))

abbrev restrict (i : X.I) (a : Atom) :=
  (includeAt X i).equationMap.pullback (V a)

private theorem forward {S T : GSLT.{0}} (f : OperationalTranslation S T)
    {A : Atom → EquationPredicate S} {B : Atom → EquationPredicate T}
    (read : ∀ a x, A a x ↔ B a (f.mapTerm x)) (p : PosFormula Atom Unit) (x : S.Term)
    (yes : (logic A).psat p x) : (logic B).psat p (f.mapTerm x) := by
  let m : SystemTranslation (logic A) (logic B) :=
    ⟨f.mapTerm,id,id,f.mapEquiv,read,fun h => f.mapStep h⟩
  have moved := m.psat_map p yes
  change (logic B).psat (p.map id id) (f.mapTerm x) at moved
  erw [PosFormula.map_id] at moved
  exact moved

theorem later {i j : X.I} (f : i ⟶ j) (p : PosFormula Atom Unit) (x : (X.F.obj i).State)
    (yes : (logic (restrict X V i)).psat p x) :
    (logic (restrict X V j)).psat p ((X.F.map f).mapState x) :=
  forward ((sharedOperational n).map (X.F.map f)) (A := restrict X V i) (B := restrict X V j)
    (fun a z => iff_of_eq (congrArg (V a).val (along X f z))) p x yes

/-- Finite positive tests localize at one later stage. For a conjunction
the two routes out of the named input must agree after transport. -/
theorem eventual (p : PosFormula Atom Unit) {i : X.I} (x : (X.F.obj i).State) :
    (logic V).psat p (present X i x) ↔
      ∃ j, ∃ f : i ⟶ j, (logic (restrict X V j)).psat p ((X.F.map f).mapState x) := by
  constructor
  · intro yes
    induction p generalizing i x with
    | top => exact ⟨i,𝟙 _,trivial⟩
    | bot => exact False.elim yes
    | atom a =>
      refine ⟨i,𝟙 _,?_⟩
      rw [X.F.map_id]
      change (restrict X V i a) ((Hom.id _).mapState x)
      rw [Hom.mapState_id]
      exact yes
    | conj p q left right =>
      obtain ⟨j,f,hp⟩ := left x yes.1
      obtain ⟨k,g,hq⟩ := right x yes.2
      obtain ⟨l,u,v,square⟩ := IsFiltered.span f g
      refine ⟨l,f ≫ u,?_⟩
      constructor
      · erw [X.F.map_comp,Hom.mapState_comp]
        exact later X V u p _ hp
      · erw [square,X.F.map_comp,Hom.mapState_comp]
        exact later X V v q _ hq
    | disj p q left right =>
      rcases yes with a|b
      · obtain ⟨j,f,h⟩ := left x a
        exact ⟨j,f,.inl h⟩
      · obtain ⟨j,f,h⟩ := right x b
        exact ⟨j,f,.inr h⟩
    | dia label p ih =>
      cases label
      obtain ⟨y,step,hp⟩ := yes
      obtain ⟨j,f,e,head,rfl⟩ := (step_iff X x y).mp step
      obtain ⟨k,g,h⟩ := ih e.target hp
      refine ⟨k,f ≫ g,?_⟩
      erw [X.F.map_comp,Hom.mapState_comp,← head]
      exact ⟨_,(X.F.map g).mapStep ((Movement.covers ..).mp ⟨e,rfl⟩),h⟩
  · rintro ⟨j,f,yes⟩
    rw [along X f x]
    exact forward (includeAt X j) (A := restrict X V j) (B := V) (fun _ _ => Iff.rfl) p _ yes

/-- A finite family of successful positive tests on named states of
one stage can be witnessed using one arrow, even if the individual
observations were discovered along different parallel arrows. -/
theorem simultaneous {E : Type*} [Finite E] {i : X.I} (x : E → (X.F.obj i).State)
    (p : E → PosFormula Atom Unit) :
    (∀ e, (logic V).psat (p e) (present X i (x e))) ↔
      ∃ (j : X.I) (f : i ⟶ j), ∀ e,
        (logic (restrict X V j)).psat (p e) ((X.F.map f).mapState (x e)) := by
  constructor
  · intro yes
    refine OperationalColimits.common_route i
      (fun e j f => (logic (restrict X V j)).psat (p e) ((X.F.map f).mapState (x e))) ?_
      (fun e => (eventual X V (p e) (x e)).mp (yes e))
    intro e j k f g h
    erw [X.F.map_comp,Hom.mapState_comp]
    exact later X V g _ _ h
  · rintro ⟨j,f,h⟩ e
    exact (eventual X V (p e) (x e)).mpr ⟨j,f,h e⟩

/-- For an individual positive formula, consistency of its stage
answers ensures that they already agree with the generated native
predicate. No lifting hypothesis is needed here. -/
theorem positive_descent_iff (p : PosFormula Atom Unit) :
    (∃ P : EquationPredicate (system X), ∀ i x,
      P (present X i x) ↔ (logic (restrict X V i)).psat p x) ↔
    ∀ i x, (gsltOSLF (system X)).satisfies (S := ()) (present X i x)
        (positiveFormulaNativeType (logic V) p).pred ↔
      (logic (restrict X V i)).psat p x := by
  constructor
  · rintro ⟨P,h⟩ i x
    refine ⟨fun yes => (h i x).mp ?_,fun yes =>
      forward (includeAt X i) (A := restrict X V i) (B := V) (fun _ _ => Iff.rfl) p x yes⟩
    obtain ⟨j,f,later⟩ := (eventual X V p x).mp yes
    rw [along X f]
    exact (h j _).mpr later
  · exact fun read => ⟨(positiveFormulaNativeType (logic V) p).pred,read⟩

end Positive

/-- Every future movement out of an image has a movement at the
original stage. Its result need only agree with the future result after
one further arrow and a checked conversion. Quantification includes all
source states, so recursive modal questions inherit the same lift. -/
def Lifts (i : X.I) : Prop :=
  ∀ x {j : X.I} (f : i ⟶ j) (e : Movement (X.F.obj j)),
    e.source = (X.F.map f).mapState x →
    ∃ r : Movement (X.F.obj i), r.source = x ∧
      ∃ k, ∃ g : j ⟶ k, Nonempty (Movement.CheckedConversion
        ((X.F.map (f ≫ g)).mapState r.target) ((X.F.map g).mapState e.target))

theorem lifts_iff (i : X.I) : Lifts X i ↔ (includeAt X i).CoversClasses := by
  constructor
  · intro lift x y step
    obtain ⟨j,f,e,head,rfl⟩ := (step_iff X x y).mp step
    obtain ⟨r,h,k,g,eq⟩ := lift x f e head
    refine ⟨r.target,(Movement.covers ..).mp ⟨r,Prod.ext h rfl⟩,?_⟩
    change (system X).Equiv (present X i r.target) _
    rw [along X f r.target]
    apply (comparison_iff X _ _).mpr
    erw [X.F.map_comp,Hom.mapState_comp] at eq
    exact ⟨k,g,eq⟩
  · intro cover x j f e head
    have step := (step_iff X x (present X j e.target)).mpr ⟨j,f,e,head,rfl⟩
    obtain ⟨z,move,same⟩ := cover x _ step
    obtain ⟨r,ends⟩ := (Movement.covers ..).mpr move
    obtain ⟨first,rfl⟩ := Prod.mk.inj ends
    change (system X).Equiv (present X i r.target) _ at same
    rw [along X f r.target] at same
    obtain ⟨k,g,eq⟩ := (comparison_iff X _ _).mp same
    refine ⟨r,first,k,g,?_⟩
    erw [X.F.map_comp,Hom.mapState_comp]
    exact eq

theorem terminal {i : X.I} (final : IsTerminal i) : Lifts X i := by
  intro x j f e head
  let g := final.from j
  have retrace (z : (X.F.obj i).State) : (X.F.map (f ≫ g)).mapState z = z := by
    rw [final.hom_ext (f ≫ g) (𝟙 _),X.F.map_id]
    exact Hom.mapState_id _ _
  refine ⟨e.map (X.F.map g),?_,i,g,?_⟩
  · change (X.F.map g).mapState e.source = _
    rw [head]
    have same := retrace x
    erw [X.F.map_comp,Hom.mapState_comp] at same
    exact same
  · rw [retrace]
    exact (Movement.conversion_iff ..).mpr ((X.F.obj i).equiv_iseqv.refl _)

/-- Arbitrary invariant atoms, Boolean nesting and outgoing modalities
are exact at a covered stage. This includes future universal tests via
the dual diamond. The incoming adjoint has a separate lifting law. -/
theorem native_iff {i : X.I} (lift : Lifts X i) {Atom : Type u}
    (V : Atom → EquationPredicate (system X)) (p : Question Atom) (x : (X.F.obj i).State) :
    (gsltOSLF (system X)).satisfies (S := ()) (present X i x)
        (formulaNativeType (logic V) p).pred ↔
      (gsltOSLF (X.F.obj i).toGSLT).satisfies (S := ()) x
        (formulaNativeType (logic (restrict X V i)) p).pred :=
  ((includeAt X i).covered ((lifts_iff X i).mp lift)).modal V p x

/-- It already suffices that the stage diamonds of single target
classes can be read consistently at the realization. Each class must
be available as a test for this converse. -/
theorem lifts_of_points
    (glue : ∀ y, ∃ P : EquationPredicate (system X), ∀ i x,
      P (present X i x) ↔ (logic (restrict X (point (system X)) i)).sat (.dia () (.atom y)) x) :
    ∀ i, Lifts X i := by
  intro i
  apply (lifts_iff X i).mpr
  intro x y step
  obtain ⟨j,f,e,head,rfl⟩ := (step_iff X x y).mp step
  obtain ⟨P,read⟩ := glue (present X j e.target)
  apply (read i x).mp
  rw [along X f x,← head]
  exact (read j e.source).mpr ⟨e.target,(Movement.covers ..).mp ⟨e,rfl⟩,
    (system X).equations.iseqv.refl _⟩

/-- Exact descent of the full finite future language. Only existence
of a consistent reading is used in the forward implication. The reverse
implication identifies the unique reading with the generated native type. -/
theorem full_descent_iff :
    (∀ p : Question (system X).Term, ∃! P : EquationPredicate (system X), ∀ i x,
      P (present X i x) ↔ (logic (restrict X (point (system X)) i)).sat p x) ↔
      ∀ i, Lifts X i := by
  constructor
  · intro all
    exact lifts_of_points X fun y => (all (.dia () (.atom y))).exists
  · intro cover p
    let V := point (system X)
    refine ⟨(formulaNativeType (logic V) p).pred,fun i x => native_iff X (cover i) V p x,?_⟩
    intro P read
    apply Subtype.ext
    funext y
    obtain ⟨i,x,rfl⟩ := represented X y
    exact propext ((read i x).trans (native_iff X (cover i) V p x).symm)

#print axioms full_descent_iff
#print axioms native_iff
#print axioms terminal
#print axioms mapped
#print axioms event_iff
#print axioms indistinguishable_iff
#print axioms positive_descent_iff
#print axioms simultaneous
#print axioms eventual
#print axioms present_eq
#print axioms comparison_iff
#print axioms step_iff
#print axioms descends_iff

end

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage.FiringDescent
