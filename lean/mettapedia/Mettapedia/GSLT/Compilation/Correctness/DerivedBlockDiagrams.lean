module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedControllers
public import Mettapedia.CategoryTheory.IndLaxRelActions

/-!
# Filtered diagrams of proof-relevant path interpretations

A leg presents alternatives for translating an entire history. One choice
of controller serves all of its occurrences, with private memory. Composing *programs for
transport* performs substitution on each event, including all intermediate
events introduced by the first program. Arrow equality sees the term map
and the entire relation on checked histories.

The relation can be partial. A chosen presentation of individual
histories needs total transitions. The later construction with sets of
alternatives also admits branching and loss during growth. The
result concerns this category of path interpretations. It does not assert
that two implementations with equal term maps are equal arrows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)

structure History (A : Stage) where
  start : State A
  finish : State A
  block : Block A start finish

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

def imageOf (u : Action A B f) (p : History A) : Option (History B) :=
  (Action.carry u p.block).map fun q => ⟨f p.start, f p.finish, q⟩

private theorem eq_of_val {β : Type} {pred : β → Prop} {p q : Option (Subtype pred)}
    (h : p.map Subtype.val = q.map Subtype.val) : p = q := by
  cases p <;> cases q <;> simp_all [Subtype.ext_iff]

theorem image_id (p : History A) : imageOf (Action.identity A) p = some p := by
  have eq : Action.carry (Action.identity A) p.block = some p.block := by
    apply eq_of_val
    rw [Action.carry_val, Action.walk_id]; rfl
  rw [imageOf, eq]; rfl

theorem image_comp (u : Action A B f) (v : Action B C g) (p : History A) :
    imageOf (Action.compose u v) p = (imageOf u p).bind (imageOf v) := by
  have eq : Action.carry (Action.compose u v) p.block =
      (Action.carry u p.block).bind (Action.carry v) := by
    apply eq_of_val
    rw [Action.carry_val, Action.walk_comp, ← Action.carry_val]
    cases Action.carry u p.block with
    | none => rfl
    | some q => exact (Action.carry_val v q).symm
  rw [imageOf,eq,imageOf]
  cases Action.carry u p.block <;> rfl

namespace Controller

/-- Only the image word is exposed. Intermediate controller states may
be recovered separately when the user requests that observation. -/
def image (u : Controller A B f) (p : History A) : Option (History B) :=
  (u.carry u.initial p.block).map fun q => ⟨f p.start,f p.finish,q.2⟩

theorem image_fixed (a : Action A B f) (p : History A) :
    (fixed a).image p = imageOf a p := by
  have eq : ((fixed a).carry () p.block).map Prod.snd = Action.carry a p.block := by
    apply eq_of_val
    have h := (fixed a).carry_val () p.block
    rw [walk_fixed] at h
    have same := congrArg (Option.map Prod.snd) h
    erw [Option.map_map,Action.carry_val]
    erw [Option.map_map,Option.map_map] at same
    exact same.trans (show (Action.walk a p.block.val).map id = _ from congrFun Option.map_id_fun _)
  rw [imageOf,← eq,Option.map_map]
  rfl

theorem carry_comp (u : Controller A B f) (v : Controller B C g)
    {x y : State A} (s : u.Memory) (t : v.Memory) (p : Block A x y) :
    (u.compose v).carry (s,t) p = (u.carry s p).bind fun b =>
      (v.carry t b.2).map fun c => ((b.1,c.1),c.2) := by
  have eq := (u.compose v).carry_val (s,t) p
  erw [walk_comp,← u.carry_val] at eq
  cases h : u.carry s p with
  | none =>
    rw [h] at eq
    exact Option.map_eq_none_iff.mp eq
  | some b =>
    rw [h,Option.map_some,Option.bind_some,← v.carry_val] at eq
    rw [Option.bind_some]
    cases h' : v.carry t b.2 with
    | none =>
      rw [h'] at eq
      exact Option.map_eq_none_iff.mp eq
    | some c =>
      rw [h',Option.map_some,Option.map_some] at eq
      obtain ⟨⟨k,d⟩,ok,same⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨left,right⟩ := Prod.mk.inj same
      have blocks : d = c.2 := Subtype.ext right
      erw [ok,Option.map_some,Option.some.injEq]
      change k = (b.1,c.1) at left
      cases left
      cases blocks
      rfl

theorem images (u : Controller A B f) (v : Controller B C g) (p : History A) :
    (u.compose v).image p = (u.image p).bind v.image := by
  change ((u.compose v).carry (u.initial,v.initial) p.block).map _ = _
  rw [carry_comp,image]
  cases u.carry u.initial p.block with
  | none => rfl
  | some b =>
    change ((v.carry v.initial b.2).map _).map _ = _
    erw [Option.map_map]
    rfl

end Controller

structure Language where
  stage : Stage

/-- Each alternative chooses one whole controller before traversing
a history. Its internal state changes at each processed event. -/
@[ext] structure Arrow (X Y : Language) where
  term : State X.stage → State Y.stage
  carries : History X.stage → History Y.stage → Prop
  realized : ∃ actions : Set (Controller X.stage Y.stage term), ∀ p q,
    carries p q ↔ ∃ u ∈ actions, u.image p = some q

variable {X Y Z : Language}

def controllers (term : State X.stage → State Y.stage)
    (actions : Set (Controller X.stage Y.stage term)) : Arrow X Y :=
  ⟨term,fun p q => ∃ u ∈ actions, u.image p = some q,actions,fun _ _ => Iff.rfl⟩

def controlled {f' : State X.stage → State Y.stage} (u : Controller X.stage Y.stage f') : Arrow X Y :=
  ⟨f',fun p q => u.image p = some q,{u},by simp⟩

def choices (term : State X.stage → State Y.stage)
    (actions : Set (Action X.stage Y.stage term)) : Arrow X Y :=
  ⟨term, fun p q => ∃ u ∈ actions, imageOf u p = some q, by
    refine ⟨Controller.fixed '' actions,?_⟩
    intro p q
    constructor
    · rintro ⟨u,i,h⟩
      exact ⟨_,⟨u,i,rfl⟩,by rw [Controller.image_fixed]; exact h⟩
    · rintro ⟨_,⟨u,i,rfl⟩,h⟩
      exact ⟨u,i,by rw [← Controller.image_fixed];exact h⟩⟩

def one (term : State X.stage → State Y.stage) (u : Action X.stage Y.stage term) : Arrow X Y :=
  ⟨term,fun p q => imageOf u p = some q,{Controller.fixed u},by simp [Controller.image_fixed]⟩

def compose (a : Arrow X Y) (b : Arrow Y Z) : Arrow X Z where
  term := b.term ∘ a.term
  carries p r := ∃ q, a.carries p q ∧ b.carries q r
  realized := by
    obtain ⟨U,hu⟩ := a.realized
    obtain ⟨V,hv⟩ := b.realized
    refine ⟨{w | ∃ u ∈ U, ∃ v ∈ V, Controller.compose u v = w}, ?_⟩
    intro p r
    constructor
    · rintro ⟨q,left,right⟩
      obtain ⟨u,i,l⟩ := (hu p q).mp left
      obtain ⟨v,j,k⟩ := (hv q r).mp right
      exact ⟨_,⟨u,i,v,j,rfl⟩,by rw [Controller.images,l]; exact k⟩
    · rintro ⟨_,⟨u,i,v,j,rfl⟩,hit⟩
      rw [Controller.images] at hit
      obtain ⟨q,l,k⟩ := Option.bind_eq_some_iff.mp hit
      exact ⟨q,(hu p q).mpr ⟨_,i,l⟩,(hv q r).mpr ⟨_,j,k⟩⟩

instance : Category Language where
  Hom := Arrow
  id X := one id (Action.identity X.stage)
  comp := compose
  id_comp a := by
    refine Arrow.ext ?_ ?_
    · rfl
    funext p q
    simp [compose,one,image_id]
  comp_id a := by
    refine Arrow.ext ?_ ?_
    · rfl
    funext p q
    simp [compose,one,image_id]
  assoc a b c := by
    refine Arrow.ext ?_ ?_
    · rfl
    funext p q
    simp only [compose]
    exact propext (by constructor
                      · rintro ⟨_,⟨z,l,m⟩,r⟩; exact ⟨_,l,_,m,r⟩
                      · rintro ⟨_,l,_,m,r⟩; exact ⟨_,⟨_,l,m⟩,r⟩)

def histories : LaxRelFunctor.{0} Language where
  obj X := History X.stage
  rel a := a.carries
  rel_id _ p := image_id p
  rel_comp _ _ _ _ _ x y := ⟨_,x,y⟩

theorem exact (a : X ⟶ Y) (b : Y ⟶ Z) : histories.Exact a b := fun _ _ h => h

/-- Changing the state map alone is insufficient to identify actions.
One failed action loses every nonempty path. -/
theorem forgetful_failure (p : History X.stage) :
    ∃ a : X ⟶ X, a.term = id ∧ ¬ histories.rel a p p := by
  let u : Action X.stage X.stage id := fun _ _ => none
  refine ⟨one id u, rfl, ?_⟩
  change ¬ imageOf u p = some p
  have miss : Action.carry u p.block = none := by
    apply eq_of_val
    rw [Action.carry_val]
    exact Action.empty_fails p.block
  rw [imageOf,miss]
  simp

/-- The receiving endpoints refer to the same interpretation, and
its nonempty blocks have at least as many firings as the source. -/
theorem carries_endpoints (a : X ⟶ Y) {p : History X.stage} {q : History Y.stage}
    (hit : a.carries p q) :
    q.start = a.term p.start ∧ q.finish = a.term p.finish ∧
      p.block.val.pathLength _ ≤ q.block.val.pathLength _ := by
  obtain ⟨_,families⟩ := a.realized
  obtain ⟨u,_,arrived⟩ := (families p q).mp hit
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp arrived
  have pos := u.carry_val u.initial p.block
  rw [hb, Option.map_some] at pos
  exact ⟨rfl,rfl,u.grows pos.symm⟩

namespace Growth

open Mettapedia.CategoryTheory.LaxRelFunctor (Presentation)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

variable {D E L : IndDiagram Language}

/-- This concerns entire checked histories. A stage may add new
competitors or identify earlier inputs. No inverse is required. -/
def Unique (D : IndDiagram Language) :=
  ∀ {i j : D.I} (u : i ⟶ j) (p : History (D.F.obj i).stage),
    ∃! q, (D.F.map u).carries p q

noncomputable def presentation (h : Unique D) : LaxRelFunctor.Presentation histories D where
  step u x := (h u x).exists.choose
  rel_step u x := (h u x).exists.choose_spec
  step_id i x := (h (𝟙 i) x).unique (h _ _).exists.choose_spec (by
    rw [D.F.map_id]
    exact histories.rel_id _ x)
  step_comp u v x := (h (u ≫ v) x).unique (h _ _).exists.choose_spec (by
    rw [D.F.map_comp]
    exact ⟨_,(h u x).exists.choose_spec,(h v _).exists.choose_spec⟩)

/-- The precise cost of using a chosen history at every growth step.
The identity continuation detects every alternative to it. -/
theorem cocartesian_iff (P : LaxRelFunctor.Presentation histories D) : P.Cocartesian ↔ Unique D := by
  constructor
  · intro cart i j u p
    refine ⟨P.step u p,P.rel_step u p,fun q h => ?_⟩
    have same := cart u p (𝟙 (D.F.obj j)) q (by rw [Category.comp_id]; exact h)
    change imageOf (Action.identity _) (P.step u p) = some q at same
    exact (Option.some.inj ((image_id _).symm.trans same)).symm
  · intro single i j u p k a z hit
    obtain ⟨y,left,right⟩ := Derived.exact _ _ _ _ hit
    have eq := (single u p).unique left (P.rel_step u p)
    exact eq ▸ right

theorem representative (P : LaxRelFunctor.Presentation histories D) (Q : LaxRelFunctor.Presentation histories E)
    (hd : Unique D) (he : Unique E) {f : D.value ⟶ E.value} {i : D.I} {j : E.I}
    {a : D.F.obj i ⟶ E.F.obj j} (leg : Represents f i j a)
    (x : History (D.F.obj i).stage) (q : Q.Evidence) :
    P.Act Q f (P.ι i x) q ↔ ∃ y, a.carries x y ∧ Q.ι j y = q := by
  apply (LaxRelFunctor.Presentation.act_iff P Q ((cocartesian_iff P).mpr hd) leg x q).trans
  constructor
  · rintro ⟨k,u,z,hit,rfl⟩
    obtain ⟨y,left,right⟩ := Derived.exact _ _ _ _ hit
    have eq := (he u y).unique right (Q.rel_step u y)
    exact ⟨y,left,by rw [eq,Q.ι_step]⟩
  · rintro ⟨y,left,rfl⟩
    exact ⟨j,𝟙 _,y,by rw [E.F.map_id,Category.comp_id]; exact left,rfl⟩

theorem identity (P : LaxRelFunctor.Presentation histories D) (hd : Unique D) (p q : P.Evidence) :
    P.Act P (𝟙 D.value) p q ↔ p = q := by
  apply (LaxRelFunctor.Presentation.act_id_eq_iff P ((cocartesian_iff P).mpr hd)).mpr
  intro i j u x y hit
  have eq := (hd u x).unique hit (P.rel_step u x)
  rw [eq,P.ι_step]

/-- At the ind-level, a successful composite factors through an
intermediate class of checked histories. The legs can have several
images or none. Only the internal growth maps have to be functional. -/
theorem factor (P : LaxRelFunctor.Presentation histories D) (Q : LaxRelFunctor.Presentation histories E)
    (R : LaxRelFunctor.Presentation histories L) (hd : Unique D) (he : Unique E)
    (f : D.value ⟶ E.value) (g : E.value ⟶ L.value) (x : P.Evidence) (z : R.Evidence) :
    P.Act R (f ≫ g) x z ↔ ∃ y, P.Act Q f x y ∧ Q.Act R g y z := by
  constructor
  · exact LaxRelFunctor.Presentation.act_comp_exact P Q R ((cocartesian_iff P).mpr hd)
      (fun _ _ _ a b _ _ => Derived.exact a b)
  · rintro ⟨y,l,r⟩
    exact LaxRelFunctor.Presentation.act_comp P Q R ((cocartesian_iff Q).mpr he) l r

end Growth

#print axioms carries_endpoints
#print axioms Growth.cocartesian_iff
#print axioms Growth.representative
#print axioms Growth.factor

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
