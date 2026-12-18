module

public import Mettapedia.CategoryTheory.IndLocalAgreement
public import Mettapedia.GSLT.Core.OperationalColimitGraphs
public import Mettapedia.GSLT.Compilation.Correctness.DependentProofActions

/-!
# Proof choices over arbitrary maps of growing dependent languages

Within each language diagram, transitions act on checked logs. A map
between the underlying diagrams need not choose any such action.
Every public representative translates every submitted log, and the
judgment always commutes with the public map. Local agreement characterizes
when the proof class is determined as well.

Pointwise agreement can use different later stages for different
records. Lifting a map to a morphism between the proof diagrams
requires a simultaneous comparison of all records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents mapHom)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Populated)

namespace Choices

def readings : LaxRelFunctor.{0} Public.Stage where
  obj A := RecordAt ⟨A⟩
  rel {A B} a x y :=
    ∃ d : RecordAt ⟨A⟩ → RecordAt ⟨B⟩, Realized (A := ⟨A⟩) (B := ⟨B⟩) a d ∧ d x = y
  rel_id A _ := ⟨id,.empty ⟨A⟩,rfl⟩
  rel_comp := by
    rintro A B C a b x y z ⟨d,h,rfl⟩ ⟨e,k,rfl⟩
    exact ⟨_,h.comp k,rfl⟩

noncomputable abbrev base (D : IndDiagram Stage) := IndDiagram.mapDiagram forget D

def chosen (D : IndDiagram Stage) : readings.Presentation (base D) where
  step u := (D.F.map u).send
  step_id i x := by
    change (D.F.map (𝟙 i)).send x = x
    rw [D.F.map_id]
    rfl
  step_comp u v x := by
    change (D.F.map (u ≫ v)).send x = _
    rw [D.F.map_comp]
    rfl
  rel_step u x := ⟨_,(D.F.map u).legal,rfl⟩

variable {D E F : IndDiagram Stage}

noncomputable abbrev Map (D E : IndDiagram Stage) := (base D).value ⟶ (base E).value

abbrev Carries (f : Map D E) (x : Evidence D) (y : Evidence E) : Prop :=
  (chosen D).Act (chosen E) f x y

theorem populated (f : Map D E) : Populated (R := readings) f := by
  intro i x
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  obtain ⟨d⟩ := has_plan a.property
  exact ⟨j,a,_,h,_,.expand d,rfl⟩

theorem total (f : Map D E) (x : Evidence D) : ∃ y, Carries f x y :=
  (populated f).total (P := chosen D) (Q := chosen E) x

theorem commutes {f : Map D E} {x : Evidence D} {y : Evidence E} (h : Carries f x y) :
    observe E y = (InferenceTheory.transport (mapHom Public.systems f)).map (observe D x) := by
  obtain ⟨i,j,a,p,q,ha,rfl,rfl,d,leg,rfl⟩ := h
  let b : D.F.obj i ⟶ E.F.obj j := ⟨a,d,leg⟩
  change observe E (put E j (b.send p)) = (InferenceTheory.transport (mapHom Public.systems f)).map (observe D (put D i p))
  erw [observe_at j (b.send p),statement_map]
  exact (InferenceTheory.transport_inject (ha.map Public.systems) (statement p)).symm.trans
      (congrArg (InferenceTheory.transport (mapHom Public.systems f)).map (observe_at i p).symm)

theorem carries_lift (a : D.value ⟶ E.value) (x : Evidence D) :
    Carries (mapHom forget a) x (transport a x) := by
  obtain ⟨i,x,rfl⟩ := Types.jointly_surjective _ (colimit.isColimit (D.F ⋙ logs)) x
  obtain ⟨j,b,h⟩ := IndDiagram.exists_rep a i
  exact ⟨i,j,_,x,b.send x,h.map forget,rfl,(from_leg h x).symm,_,b.legal,rfl⟩

#print axioms commutes
#print axioms carries_lift

/-- Local comparison uses one public representative and the two
chosen actions on exactly the same checked input. -/
def Pointwise (f : Map D E) : Prop :=
  ∀ ⦃i : D.I⦄ ⦃j : E.I⦄ (a b : D.F.obj i ⟶ E.F.obj j),
    Represents f i j a.base → a.base = b.base →
    ∀ x : RecordAt (D.F.obj i), ∃ (l : E.I) (u : j ⟶ l),
      (E.F.map u).send (a.send x) = (E.F.map u).send (b.send x)

theorem local_agreement (f : Map D E) :
    Pointwise f ↔ (chosen E).LocalAgreement f := by
  constructor
  · rintro ok i j a leg x y z ⟨d,h,rfl⟩ ⟨e,k,rfl⟩
    exact ok ⟨a,d,h⟩ ⟨a,e,k⟩ leg rfl x
  · rintro ok i j ⟨a,d,h⟩ ⟨b,e,k⟩ leg same x
    change a = b at same
    subst b
    exact ok leg ⟨d,h,rfl⟩ ⟨e,k,rfl⟩

theorem pointwise_iff (f : Map D E) :
    Pointwise f ↔ ∀ x : Evidence D, ∃! y, Carries f x y :=
  (local_agreement f).trans
    (LaxRelFunctor.Presentation.local_iff (chosen D) (chosen E) (populated f))

theorem compose (f : Map D E) (g : Map E F) (last : Pointwise g) (direct : Pointwise (f ≫ g))
    (p : Evidence D) (r : Evidence F) :
    Carries (f ≫ g) p r ↔ ∃ q, Carries f p q ∧ Carries g q r :=
  LaxRelFunctor.Presentation.local_comp_iff (chosen D) (chosen E) (populated f) (populated g)
    ((local_agreement g).mp last) ((local_agreement _).mp direct) p r

/-- Two lifts can differ on complete tables, yet give the same answer
on every submitted proof. -/
theorem lift_independent {a b : D.value ⟶ E.value}
    (same : mapHom forget a = mapHom forget b) (ok : Pointwise (mapHom forget b)) :
    transport a = transport b := by
  funext p
  have one := carries_lift a p
  rw [same] at one
  exact ((pointwise_iff _).mp ok p).unique one (carries_lift b p)

#print axioms compose
#print axioms lift_independent

/-- A common transition for every input at the source stage. -/
def Uniform (f : Map D E) : Prop :=
  ∀ ⦃i : D.I⦄ ⦃j : E.I⦄ (a b : D.F.obj i ⟶ E.F.obj j),
    Represents f i j a.base → a.base = b.base →
    ∃ (l : E.I) (u : j ⟶ l), ∀ x : RecordAt (D.F.obj i),
      (E.F.map u).send (a.send x) = (E.F.map u).send (b.send x)

theorem Uniform.pointwise {f : Map D E} (ok : Uniform f) : Pointwise f := by
  intro i j a b h e x
  obtain ⟨l,u,all⟩ := ok a b h e
  exact ⟨l,u,all x⟩

theorem Uniform.compare {f : Map D E} (ok : Uniform f) {i : D.I} {j k : E.I}
    {a : D.F.obj i ⟶ E.F.obj j} {b : D.F.obj i ⟶ E.F.obj k}
    (ha : Represents f i j a.base) (hb : Represents f i k b.base) :
    E.EventuallyEqual a b := by
  obtain ⟨l,u,v,e⟩ := (hb.iff _).mp ha
  obtain ⟨m,w,all⟩ := ok (a ≫ E.F.map u) (b ≫ E.F.map v)
    (LaxRelFunctor.represents_transition ha u) e
  have same : (a ≫ E.F.map u) ≫ E.F.map w = (b ≫ E.F.map v) ≫ E.F.map w :=
    Arrow.ext (congrArg (· ≫ (E.F.map w).base) e) (funext all)
  refine ⟨m,u ≫ w,v ≫ w,?_⟩
  rw [E.F.map_comp,E.F.map_comp,← Category.assoc,← Category.assoc]
  exact same

/-- A lift that works for every local choice of receiving proof. -/
def Universal (f : Map D E) (g : D.value ⟶ E.value) : Prop :=
  ∀ ⦃i : D.I⦄ ⦃j : E.I⦄ (a : D.F.obj i ⟶ E.F.obj j),
    Represents f i j a.base → Represents g i j a

theorem choose_leg (f : Map D E) (i : D.I) :
    ∃ (j : E.I) (a : D.F.obj i ⟶ E.F.obj j), Represents f i j a.base := by
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  obtain ⟨d⟩ := has_plan a.property
  exact ⟨j,⟨a,_,.expand d⟩,h⟩

theorem Universal.lifts_map {f : Map D E} {g : D.value ⟶ E.value}
    (ok : Universal f g) : mapHom forget g = f := by
  apply IndDiagram.hom_ext
  intro i
  obtain ⟨j,a,h⟩ := choose_leg f i
  exact ((ok a h).map forget).symm.trans h

theorem Universal.unique {f : Map D E} {g : D.value ⟶ E.value}
    (ok : Universal f g) {b : D.value ⟶ E.value} (other : mapHom forget b = f) : b = g := by
  apply IndDiagram.hom_ext
  intro i
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep b i
  have leg := h.map forget
  rw [other] at leg
  exact h.symm.trans (ok a leg)

theorem Uniform.lift {f : Map D E} (ok : Uniform f) :
    ∃! g : D.value ⟶ E.value, Universal f g := by
  choose j a rep using choose_leg f
  let family : IndDiagram.Family D E := {
    stage := j
    leg := a
    commutes := by
      intro i k u
      exact ok.compare (LaxRelFunctor.represents_before (rep k) u) (rep i) }
  have universal : Universal f family.hom := by
    intro i k b hb
    exact ((family.rep i).iff b).mpr (ok.compare hb (rep i))
  exact ⟨family.hom,universal,fun _ other => universal.unique other.lifts_map⟩

theorem uniform_iff (f : Map D E) :
    Uniform f ↔ ∃! g : D.value ⟶ E.value, Universal f g := by
  refine ⟨Uniform.lift,?_⟩
  rintro ⟨g,ok,_⟩ i j a b ha same
  have hb : Represents f i j b.base := same ▸ ha
  obtain ⟨l,u,v,e⟩ := ((ok b hb).iff _).mp (ok a ha)
  let t := IsFiltered.coeqHom u v
  refine ⟨_,u ≫ t,?_⟩
  have move : a ≫ E.F.map (u ≫ t) = b ≫ E.F.map (u ≫ t) := by
    rw [E.F.map_comp,← Category.assoc,e,Category.assoc,← E.F.map_comp,← E.F.map_comp,
      show u ≫ t = v ≫ t from IsFiltered.coeq_condition u v]
  exact fun x => congrArg (fun z : D.F.obj i ⟶ _ => z.send x) move

#print axioms uniform_iff
#print axioms Universal.unique

open IndexedOperational.OperationalColimits (common_route)

/-- On every finite workload the pointwise condition already gives
one arrow for the entire batch, including equal and repeated inputs. -/
theorem Pointwise.batch {f : Map D E} (ok : Pointwise f) {i : D.I} {j : E.I}
    (a b : D.F.obj i ⟶ E.F.obj j) (leg : Represents f i j a.base)
    (same : a.base = b.base) {V : Type*} [Finite V] (x : V → RecordAt (D.F.obj i)) :
    ∃ (l : E.I) (u : j ⟶ l), ∀ v, (E.F.map u).send (a.send (x v)) =
      (E.F.map u).send (b.send (x v)) := by
  refine common_route j (fun v _ u =>
    (E.F.map u).send (a.send (x v)) = (E.F.map u).send (b.send (x v))) ?_ (fun v => ok a b leg same (x v))
  intro v l m u w h
  rw [E.F.map_comp]
  exact congrArg (E.F.map w).send h

theorem finite_iff (f : Map D E) (small : ∀ i, Finite (RecordAt (D.F.obj i))) :
    Pointwise f ↔ Uniform f := by
  refine ⟨?_,Uniform.pointwise⟩
  intro ok i j a b h same
  let _ := small i
  exact ok.batch a b h same id

#print axioms Pointwise.batch
#print axioms finite_iff

end Choices

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft
