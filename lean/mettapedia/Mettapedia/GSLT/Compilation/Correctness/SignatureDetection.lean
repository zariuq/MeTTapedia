module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureNetworks
public import Mettapedia.CategoryTheory.FiniteGenerators
public import Mettapedia.GSLT.Compilation.Correctness.LocalMaps

/-!
# Detecting maps between filtered languages on open applications

Each source constructor is tested once at its declared arity. Equality
of its two images may first hold after taking different routes into
different target stages. Filteredness brings the finite list of
comparisons for one source stage to a single stage. This proves equality
of maps of ind-objects from their action on the realized generators.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Control (Alphabet genericApplication)
open IndexedOperational.OperationalColimits
  (carrierDiagram inject transport transport_inject inject_eq_iff_eventually_equal)

abbrev Declaration (A : Object) := Fin (vocabulary A).length

def generator (A : Object) (i : Declaration A) : Expression A :=
  ⟨_,Alphabet.formal _ (List.get_mem (vocabulary A) i)⟩

theorem Support.value {A B : Object} {f : A ⟶ B} (a : Support f) (x : Expression A) :
    a.proof.val.term x.val = (f.hom.mapTerm x).val := by
  rw [a.restricts]
  rfl

theorem Support.detects {A B : Object} {f g : A ⟶ B} (a : Support f) (b : Support g)
    (test : ∀ i, f.hom.mapTerm (generator A i) = g.hom.mapTerm (generator A i)) :
    f = g := by
  refine (a.compare_iff b).mp (List.all_eq_true.mpr (fun z hz => ?_))
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  exact beq_iff_eq.mpr ((a.value (generator A i)).trans
    ((congrArg (fun x : Expression B => x.val) (test i)).trans (b.value _).symm))

variable {X Y : IndDiagram Object}

/-- Every transition of this presentation interprets the given source
declarations, with their occurrences. -/
def Interpreted (Y : IndDiagram Object) :=
  ∀ ⦃j k⦄ (p : j ⟶ k), Nonempty (Support (Y.F.map p))

def Represented (f : X.value ⟶ Y.value) :=
  ∀ i, ∃ j, ∃ leg : X.F.obj i ⟶ Y.F.obj j,
    IndDiagram.Represents f i j leg ∧ Nonempty (Support leg)

theorem eventually {A : Object} {j k : Y.I} {f : A ⟶ Y.F.obj j} {g : A ⟶ Y.F.obj k}
    (target : Interpreted Y) (a : Support f) (b : Support g)
    (same : ∀ i, inject (Y.F ⋙ emitted) j (f.hom.mapTerm (generator A i)) =
      inject (Y.F ⋙ emitted) k (g.hom.mapTerm (generator A i))) :
    Y.EventuallyEqual f g := by
  let D := Y.F ⋙ emitted
  let x (i : Declaration A) : (carrierDiagram D).obj j := f.hom.mapTerm (generator A i)
  let y (i : Declaration A) : (carrierDiagram D).obj k := g.hom.mapTerm (generator A i)
  have identified (i) : colimit.ι (carrierDiagram D) j (x i) =
      colimit.ι (carrierDiagram D) k (y i) :=
    (Types.FilteredColimit.colimit_eq_iff _).mpr
      ((inject_eq_iff_eventually_equal D _ _).mp (same i))
  obtain ⟨l,first,last,equal⟩ := IndDiagram.joinEqualities (carrierDiagram D) x y identified
  obtain ⟨left⟩ := target first
  obtain ⟨right⟩ := target last
  exact ⟨l,first,last,(a.compose left).detects (b.compose right) equal⟩

theorem eventual_iff {A : Object} {j k : Y.I} {f : A ⟶ Y.F.obj j} {g : A ⟶ Y.F.obj k}
    (target : Interpreted Y) (a : Support f) (b : Support g) :
    Y.EventuallyEqual f g ↔ ∀ i, inject (Y.F ⋙ emitted) j (a.execute (generator A i)) =
      inject (Y.F ⋙ emitted) k (b.execute (generator A i)) := by
  constructor
  · rintro ⟨l,u,v,e⟩ i
    refine (inject_eq_iff_eventually_equal _ _ _).mpr ⟨l,u,v,?_⟩
    have same := congrArg (fun r : A ⟶ Y.F.obj l => r.hom.mapTerm (generator A i)) e
    rw [a.execution,b.execution]
    exact same
  · intro test
    apply eventually target a b
    intro i
    have hit := test i
    rw [a.execution,b.execution] at hit
    exact hit

noncomputable def imageAt (f : X.value ⟶ Y.value)
    (i : X.I) (p : Declaration (X.F.obj i)) :=
  (transport emitted f).mapTerm (inject (X.F ⋙ emitted) i (generator _ p))

theorem images_iff {f g : X.value ⟶ Y.value}
    (target : Interpreted Y) (first : Represented f) (last : Represented g) :
    f = g ↔ ∀ i p, imageAt f i p = imageAt g i p := by
  refine ⟨fun h => by rw [h];intros;rfl,fun equal => IndDiagram.hom_ext (fun i => ?_)⟩
  obtain ⟨j,u,before,⟨a⟩⟩ := first i
  obtain ⟨k,v,after,⟨b⟩⟩ := last i
  rw [← before,← after,Y.eq_iff]
  refine eventually target a b (fun p => ?_)
  have atSlot := equal i p
  exact (transport_inject emitted before (generator _ p)).symm.trans
    (atSlot.trans (transport_inject emitted after (generator _ p)))

theorem transport_injective {f g : X.value ⟶ Y.value}
    (target : Interpreted Y) (first : Represented f) (last : Represented g)
    (same : transport emitted f = transport emitted g) : f = g := by
  refine (images_iff target first last).mpr fun i p => ?_
  rw [imageAt,imageAt,same]

section Extension

open IndexedOperational.OperationalColimits (inject_along term_from_stage Term)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

variable (input : Interpreted X) (output : Interpreted Y)
    (whereAt : X.I → Y.I) (legs : ∀ i, X.F.obj i ⟶ Y.F.obj (whereAt i))
    (licensed : ∀ i, Nonempty (Support (legs i)))

def agreesAtGenerators : Prop :=
  ∀ i j (p : i ⟶ j) (c : Declaration (X.F.obj i)),
    inject (Y.F ⋙ emitted) (whereAt j)
      ((legs j).hom.mapTerm ((X.F.map p).hom.mapTerm (generator _ c))) =
    inject (Y.F ⋙ emitted) (whereAt i) ((legs i).hom.mapTerm (generator _ c))

private theorem natural_leg {f : X.value ⟶ Y.value}
    (acts : ∀ i, Represents f i (whereAt i) (legs i))
    {i j : X.I} (p : i ⟶ j) (x : Expression (X.F.obj i)) :
    inject (Y.F ⋙ emitted) (whereAt j)
      ((legs j).hom.mapTerm ((X.F.map p).hom.mapTerm x)) =
    inject (Y.F ⋙ emitted) (whereAt i) ((legs i).hom.mapTerm x) :=
  (transport_inject emitted (acts j) ((X.F.map p).hom.mapTerm x)).symm.trans
    ((congrArg (transport emitted f).mapTerm
      (inject_along (X.F ⋙ emitted) p x)).symm.trans (transport_inject emitted (acts i) x))

include input output licensed in
/-- The receiving stages need not form a functor. Only equality of
the two possible images of each generic source application is needed. -/
theorem defines_iff :
    (∃! f : X.value ⟶ Y.value, ∀ i, Represents f i (whereAt i) (legs i)) ↔
      agreesAtGenerators whereAt legs := by
  constructor
  · rintro ⟨f,acts,_⟩ i j p c
    exact natural_leg whereAt legs acts p (generator _ c)
  · intro test
    have commute (i j : X.I) (p : i ⟶ j) :
        Y.EventuallyEqual (X.F.map p ≫ legs j) (legs i) := by
      obtain ⟨a⟩ := input p
      obtain ⟨b⟩ := licensed j
      obtain ⟨c⟩ := licensed i
      exact eventually output (a.compose b) c (test i j p)
    let choices : IndDiagram.Family X Y := ⟨whereAt,legs,fun {i j} p => commute i j p⟩
    exact ⟨choices.hom,choices.rep,fun _ h => ((choices.hom_eq_iff _).mpr h).symm⟩

include input output in
/-- A map on realized states comes from a unique represented map of
ind-objects exactly when its restriction to each source stage is
given by one supported stage interpretation. No compatibility of
the chosen interpretations is assumed. -/
theorem lift_iff (h : Term (X.F ⋙ emitted) → Term (Y.F ⋙ emitted)) :
    (∃! f : X.value ⟶ Y.value, Represented f ∧ (transport emitted f).mapTerm = h) ↔
      ∀ i, ∃ j, ∃ a : X.F.obj i ⟶ Y.F.obj j, Nonempty (Support a) ∧
        ∀ x : Expression (X.F.obj i),
          h (inject (X.F ⋙ emitted) i x) = inject (Y.F ⋙ emitted) j (a.hom.mapTerm x) := by
  constructor
  · rintro ⟨f,⟨supported,rfl⟩,_⟩ i
    obtain ⟨j,a,rep,ok⟩ := supported i
    exact ⟨j,a,ok,fun x => transport_inject emitted rep x⟩
  · intro stagewise
    choose atStage run valid agree using stagewise
    have law : agreesAtGenerators atStage run := by
      intro i j p k
      let x := generator (X.F.obj i) k
      exact (agree j ((X.F.map p).hom.mapTerm x)).symm.trans
        ((congrArg h (inject_along (X.F ⋙ emitted) p x)).symm.trans (agree i x))
    obtain ⟨f,rep,_⟩ := (defines_iff input output atStage run valid).mpr law
    have regular : Represented f := fun i => ⟨_,_,rep i,valid i⟩
    have all : (transport emitted f).mapTerm = h := by
      funext t
      obtain ⟨i,p,rfl⟩ := term_from_stage _ t
      exact (transport_inject emitted (rep i) p).trans (agree i p).symm
    refine ⟨f,⟨regular,all⟩,?_⟩
    rintro g ⟨second,seen⟩
    exact (images_iff output second regular).mpr fun i c =>
      congrFun (seen.trans all.symm) (inject (X.F ⋙ emitted) i (generator _ c))

#print axioms defines_iff
#print axioms lift_iff

end Extension

theorem Represented.identity (X : IndDiagram Object) :
    Represented (𝟙 X.value) :=
  fun i => ⟨i,𝟙 _,IndDiagram.represents_id X i,⟨Support.identity _⟩⟩

theorem Represented.comp {Z : IndDiagram Object} {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (first : Represented f) (last : Represented g) : Represented (f ≫ g) := by
  intro i
  obtain ⟨j,p,h,⟨u⟩⟩ := first i
  obtain ⟨k,q,e,⟨v⟩⟩ := last j
  exact ⟨k,p ≫ q,h.comp e,⟨u.compose v⟩⟩

open PresentedRoutes (NamedGraph DiagramReader)
open PresentedRoutes.NamedGraph.Selection (LocalMaps)

variable {V W S T E D : Type} [DecidableEq V] [DecidableEq W]
    {source : DiagramReader S E equality} {target : DiagramReader T D equality}
    {G : NamedGraph V E} {H : NamedGraph W D}
    {s : G.Selection source} {t : H.Selection target}
    (first : s.Accepted) (last : t.Accepted)

theorem interpreted : Interpreted first.diagram := by
  rintro ⟨i⟩ ⟨j⟩ edge
  obtain ⟨p,h⟩ := G.presentation.project.map_surjective (X := i) (Y := j) edge
  subst edge
  exact ⟨(s.reading first.active).supportAt p⟩

/-- The finite-stage search compares two interpretations at possibly
different receiving stages. It succeeds exactly when the compiled
tables agree on the source generators after realization. -/
theorem probes_iff {A : Object} {i j : H.Index}
    (a : Arrow A (last.system.obj i)) (b : Arrow A (last.system.obj j)) :
    (∃ n, PresentedRoutes.NamedGraph.Selection.compareAt
      (t := t) (i := i) (j := j) (x := last.active.vertices _) (y := last.active.vertices _) a b n) ↔
      ∀ p, inject (last.diagram.F ⋙ emitted) (H.presentation.project.obj i)
          (a.2.execute (generator A p)) =
        inject (last.diagram.F ⋙ emitted) (H.presentation.project.obj j)
          (b.2.execute (generator A p)) := by
  have check := last.compares_iff (i := i) (j := j) a b
  erw [last.diagram.eq_iff (j := H.presentation.project.obj i)
    (k := H.presentation.project.obj j) a.1 b.1] at check
  refine Iff.trans ?_ (check.trans (eventual_iff (interpreted last) a.2 b.2))
  exact exists_congr fun n => iff_of_eq (congrArg (· = true)
    (PresentedRoutes.NamedGraph.Selection.compared _ _ last n))

#print axioms probes_iff

theorem represented {map : first.diagram.value ⟶ last.diagram.value}
    {a : LocalMaps s t} (ok : a.realizes first last map) : Represented map := by
  rintro ⟨i⟩
  obtain ⟨leg,_,h⟩ := ok i
  exact ⟨_,_,h,⟨leg.arrow.2⟩⟩

theorem same_images {f g : first.diagram.value ⟶ last.diagram.value}
    {a b : LocalMaps s t} (ok : a.realizes first last f) (other : b.realizes first last g) :
    f = g ↔ ∀ i p, imageAt f i p = imageAt g i p :=
  images_iff (interpreted last) (represented first last ok) (represented first last other)

#print axioms Represented.comp
#print axioms same_images

#print axioms Support.detects
#print axioms eventually
#print axioms images_iff
#print axioms transport_injective

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
