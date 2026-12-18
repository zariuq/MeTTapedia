module

public import Mettapedia.Computability.OpenComputationalTrinity
public import Mettapedia.GSLT.Scope.ConsumerDescent
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Contextual experiments on ordered branching computations

A request may be refused or offer a finite word of labelled alternatives.
Clients see the menu and may follow any occurrence. The state may include
a changing world; substitutions, in contrast, are the maps of the face.
No choice of representatives or enumeration of all possible tests is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Computability.ContextualExperiments
open CategoryTheory ComputationalTrinity

universe u v w k e
variable {C : Type u} [Category.{v} C] {P : Face.{u,v,w} C}

structure Interface (P : Face.{u,v,w} C) where
  Request : Cᵒᵖ → Cᵒᵖ → Type k
  Label : Type e
  act : ∀ {a b}, Request a b → P.obj a → Option (List (Label × P.obj b))

abbrev Tests (P : Face C) := ∀ a, (P.obj a → Prop) → Prop

variable (D : Interface P) (T : Tests P)
def menu {a b} (r : D.Request a b) (x : P.obj a) :=
  (D.act r x).map (List.map Prod.fst)

def child {a b} (r : D.Request a b) (i : Nat) (x : P.obj a) :=
  (D.act r x).bind fun l => l[i]?.map Prod.snd

inductive Experiment : ∀ a, (P.obj a → Prop) → Prop
  | now {a p} : T a p → Experiment a p
  | subst {a b p} (σ : a ⟶ b) : Experiment b p → Experiment a (fun x => p (P.map σ x))
  | offer {a b} (r : D.Request a b) (answer : Option (List D.Label)) :
      Experiment a (fun x => menu D r x = answer)
  | follow {a b p} (r : D.Request a b) (i : Nat) : Experiment b p →
      Experiment a (fun x => ∃ y, child D r i x = some y ∧ p y)

def kernel (a : Cᵒᵖ) : Setoid (P.obj a) where
  r x y := ∀ p, Experiment D T a p → (p x ↔ p y)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h p t => (h p t).symm,
    fun h j p t => (h p t).trans (j p t)⟩

abbrev Class (a : Cᵒᵖ) := Quotient (kernel D T a)
abbrev read (a : Cᵒᵖ) : P.obj a → Class D T a := Quotient.mk _

variable {D T} {a b : Cᵒᵖ} {x y : P.obj a}

theorem menu_eq (h : kernel D T a x y) (r : D.Request a b) :
    menu D r x = menu D r y := (h _ (.offer r _)).mpr rfl

theorem child_eq (h : kernel D T a x y) (r : D.Request a b) (i : Nat)
    {l m} (hx : child D r i x = some l) (hy : child D r i y = some m) :
    kernel D T b l m := by
  intro p t
  simpa only [hx, hy, Option.some.injEq, exists_eq_left', exists_eq_left] using
    h _ (.follow r i t)

variable (D T)

/-- Replacing every successor by its class preserves the *whole word*. -/
def project {a b} (r : D.Request a b) (x : P.obj a) :=
  (D.act r x).map (List.map (Prod.map id (read D T b)))

theorem project_eq {x y : P.obj a} (h : kernel D T a x y) (r : D.Request a b) :
    project D T r x = project D T r y := by
  have eq := menu_eq h r
  unfold menu at eq
  unfold project
  cases hx : D.act r x <;> cases hy : D.act r y <;> simp [hx, hy] at eq ⊢
  rename_i xs ys
  have len := congrArg List.length eq
  simp at len
  apply List.ext_getElem (by simpa using len)
  intro i hi hj
  have left : i < xs.length := by simpa using hi
  have right : i < ys.length := by simpa using hj
  have first := congrArg (fun l => l[i]?) eq
  simp [left, right] at first
  rw [List.getElem_map, List.getElem_map]
  apply Prod.ext
  · exact first
  · change read D T b xs[i].2 = read D T b ys[i].2
    exact Quotient.sound (child_eq h r i (by simp [child, hx, left]) (by simp [child, hy, right]))

def act (r : D.Request a b) : Class D T a → Option (List (D.Label × Class D T b)) :=
  Quotient.lift (project D T r) (fun _ _ h => project_eq D T h r)

/-- The generated observation object, with its substitution action. -/
def face : Face.{u,v,w} C where
  obj := Class D T
  map σ := TypeCat.ofHom (Quotient.map (P.map σ) (fun _ _ h p t => h _ (.subst σ t)))
  map_id Γ := by
    ext z
    induction z using Quotient.inductionOn with
    | _ v =>
      change read D T Γ (P.map (𝟙 Γ) v) = read D T Γ v
      rw [P.map_id]
      rfl
  map_comp f g := by
    ext z
    induction z using Quotient.inductionOn with
    | _ v =>
      change read D T _ (P.map (f ≫ g) v) = read D T _ (P.map g (P.map f v))
      rw [P.map_comp]
      rfl

def observe : P ⟶ face D T where
  app a := TypeCat.ofHom (read D T a)
  naturality _ _ _ := rfl

/-- A competing representation must respect the tests and the request
interface. It need not distinguish all raw states. -/
structure Supports {Q : Face.{u,v,w} C} (q : P ⟶ Q) : Prop where
  now : ∀ a p, T a p → ∀ x y, q.app a x = q.app a y → (p x ↔ p y)
  offer : ∀ {a b} (r : D.Request a b) x y, q.app a x = q.app a y → menu D r x = menu D r y
  next : ∀ {a b} (r : D.Request a b) i x y, q.app a x = q.app a y →
    (child D r i x).map (q.app b) = (child D r i y).map (q.app b)

theorem supports : Supports D T (observe D T) where
  now _ _ t _ _ eq := Quotient.exact eq _ (.now t)
  offer r _ _ eq := menu_eq (Quotient.exact eq) r
  next := by
    intro a b r i x y eq
    have same := project_eq D T (Quotient.exact eq) r
    have e := congrArg (fun m => m.bind fun l => l[i]?.map Prod.snd) same
    change (child D r i x).map (read D T b) = (child D r i y).map (read D T b)
    simpa [child, project, Option.bind_map, Function.comp_def, Prod.map] using e

theorem greatest {Q : Face.{u,v,w} C} {q : P ⟶ Q} (good : Supports D T q)
    {x y : P.obj a} (eq : q.app a x = q.app a y) : kernel D T a x y := by
  intro p t
  induction t with
  | now t => exact good.now _ _ t _ _ eq
  | subst σ _ ih =>
    apply ih
    have sq := fun z => congrArg (fun f => f z) (q.naturality σ)
    exact (sq x).trans ((congrArg (Q.map σ) eq).trans (sq y).symm)
  | offer r answer => exact by simp only [good.offer r x y eq]
  | follow r i _ ih =>
    have h := good.next r i x y eq
    cases ex : child D r i x <;> cases ey : child D r i y <;> simp [ex, ey] at h ⊢
    exact ih h

variable {Q : Face.{u,v,w} C}

/-- A natural readout factors uniquely, without extending it to points
outside its image. -/
def descend (q : P ⟶ Q)
    (stable : ∀ a x y, kernel D T a x y → q.app a x = q.app a y) :
    face D T ⟶ Q where
  app a := TypeCat.ofHom (Quotient.lift (q.app a) (stable a))
  naturality a b σ := by
    ext z
    induction z using Quotient.inductionOn with
    | _ v => exact congrArg (fun f => f v) (q.naturality σ)

theorem descends_iff (q : P ⟶ Q) :
    (∃! f : face D T ⟶ Q, observe D T ≫ f = q) ↔
      ∀ a x y, kernel D T a x y → q.app a x = q.app a y := by
  constructor
  · rintro ⟨f, rfl, _⟩ a x y h
    exact congrArg (f.app a) (Quotient.sound h)
  · intro stable
    refine ⟨descend D T q stable, rfl, ?_⟩
    intro g eq
    ext a z
    induction z using Quotient.inductionOn with
    | _ v => exact congrArg (fun n => n.app a v) eq

theorem sufficient_iff (q : P ⟶ Q)
    (stable : ∀ a x y, kernel D T a x y → q.app a x = q.app a y) :
    Supports D T q ↔ ∀ a x y, q.app a x = q.app a y ↔ kernel D T a x y := by
  constructor
  · exact fun good a _ _ => ⟨greatest D T good, stable a _ _⟩
  · intro e
    refine ⟨fun a p t x y eq => (e a x y).mp eq p (.now t),
      fun r x y eq => menu_eq ((e _ _ _).mp eq) r, ?_⟩
    intro a b r i x y h
    have eq := (supports D T).next r i x y (Quotient.sound ((e a x y).mp h))
    have step := congrArg (Option.map ((descend D T q stable).app b)) eq
    simp only [Option.map_map] at step
    exact step

/-- A new test is free exactly when it was already invariant under
the old experiments. Quantification includes every future context. -/
theorem refine_iff (U : Tests P) :
    (∀ a x y, kernel D T a x y → kernel D U a x y) ↔
      ∀ a p, U a p → ∀ x y, kernel D T a x y → (p x ↔ p y) := by
  constructor
  · exact fun inc a p t x y h => inc a x y h p (.now t)
  · intro fine a x y h
    apply greatest D U (q := observe D T) _ (Quotient.sound h)
    exact ⟨fun a p t x y e => fine a p t x y (Quotient.exact e),
      (supports D T).offer, (supports D T).next⟩

/-- Two languages of observations, same programs and interactions.
The direct comparison evaluates the coarser tests on original programs. -/
def comparison (U : Tests P)
    (visible : ∀ a p, U a p → ∀ x y, kernel D T a x y → (p x ↔ p y)) :
    Comparison C where
  program := P
  logic := face D T
  space := face D U
  programToLogic := observe D T
  logicToSpace := descend D T (observe D U)
    (fun a x y h => Quotient.sound ((refine_iff D T U).mpr visible a x y h))
  programToSpace := observe D U
  coherence := rfl

theorem dependent_iff (F : P.obj a → Type w) :
    Nonempty (Mettapedia.TypeTheory.DependentFamilyObserverFactorization.FamilyFactorization
      (read D T a) F) ↔ Nonempty (Mettapedia.GSLT.Scope.DescentDatum (kernel D T a) F) :=
  Mettapedia.GSLT.Scope.nonempty_factorization_iff_descentDatum _ _

/-- Joining client populations needs exactly their joint information.
The empty population still sees the protocol's menus, hence nonemptiness. -/
theorem join_iff {ι : Type*} [Nonempty ι] (clients : ι → Tests P) (a : Cᵒᵖ) (x y : P.obj a) :
    kernel D (fun b p => ∃ i, clients i b p) a x y ↔
      ∀ i, kernel D (clients i) a x y := by
  constructor
  · intro h i
    exact (refine_iff D _ (clients i)).mpr
      (fun _ _ t _ _ eq => eq _ (.now ⟨i, t⟩)) a x y h
  · intro h p e
    suffices ∃ i, Experiment D (clients i) a p from
      this.elim fun i t => h i _ t
    clear h x y
    induction e with
    | now t => obtain ⟨i, t⟩ := t; exact ⟨i, .now t⟩
    | subst σ _ ih => obtain ⟨i, t⟩ := ih; exact ⟨i, .subst σ t⟩
    | offer r v => exact ⟨Classical.arbitrary ι, .offer r v⟩
    | follow r n _ ih => obtain ⟨i, t⟩ := ih; exact ⟨i, .follow r n t⟩

open FragmentwiseComputationalTrinity OpenComputationalTrinity

/-- A stable fragment is recovered from the observation exactly if
adding its membership predicate as a client costs no distinctions. -/
theorem judgment_iff (J : Constraint P) :
    J.Equivalent (J.saturate (observe D T)) ↔
      ∀ a x y, kernel D T a x y →
        kernel D (fun b p => p = J.holds b) a x y := by
  rw [Constraint.equivalent_saturate_iff_fibreClosed, refine_iff]
  constructor
  · intro closed a p e x y h
    subst p
    have eq : (observe D T).app a x = (observe D T).app a y := Quotient.sound h
    exact ⟨closed a x y eq, closed a y x eq.symm⟩
  · exact fun stable a x y eq => (stable a _ rfl x y (Quotient.exact eq)).mp

/-- Adding contextual observations refines a presentation. There is a
canonical *forgetful* development, not necessarily an embedding back. -/
def forgetTests (U V : Tests P)
    (toU : ∀ a p, U a p → ∀ x y, kernel D T a x y → (p x ↔ p y))
    (toV : ∀ a p, V a p → ∀ x y, kernel D U a x y → (p x ↔ p y)) :
    ComparisonMap
      (comparison D T V (fun a p h x y e => toV a p h x y
        ((refine_iff D T U).mpr toU a x y e)))
      (comparison D U V toV) where
  program := 𝟙 _
  logic := descend D T (observe D U)
    (fun a x y e => Quotient.sound ((refine_iff D T U).mpr toU a x y e))
  space := 𝟙 _
  programLogic := by ext a x; rfl
  logicSpace := by
    ext a x
    induction x using Quotient.inductionOn with
    | _ v => rfl

/-- A quotient of the total space preserves a displayed context over
the base quotient precisely when each old witness lifts uniquely to
each observationally equivalent base. Pullback includes naturality;
no representatives are selected globally. -/
theorem comprehension_iff {E : Face.{u,v,w} C} (H : Interface E) (U : Tests E)
    (π : E ⟶ P) (over : ∀ a x y, kernel H U a x y →
      kernel D T a (π.app a x) (π.app a y)) :
    IsPullback π (observe H U) (observe D T)
      (descend H U (π ≫ observe D T) (fun a x y h => Quotient.sound (over a x y h))) ↔
    ∀ a (x : E.obj a) (y : P.obj a), kernel D T a y (π.app a x) →
      ∃! z, π.app a z = y ∧ kernel H U a z x := by
  rw [IsPullback.iff_app]
  simp only [Limits.Types.isPullback_iff]
  constructor
  · intro sq a x y h
    obtain ⟨z, base, total⟩ := (sq a).2.2 y (read H U a x) (Quotient.sound h)
    refine ⟨z, ⟨base, Quotient.exact total⟩, ?_⟩
    rintro u ⟨e, r⟩
    exact (sq a).2.1 u z ⟨e.trans base.symm, (Quotient.sound r).trans total.symm⟩
  · intro unique a
    refine ⟨rfl, ?_, ?_⟩
    · rintro x y ⟨base, total⟩
      exact (unique a y (π.app a y) (kernel D T a |>.refl _)).unique
        ⟨base, Quotient.exact total⟩ ⟨rfl, (kernel H U a).refl _⟩
    · intro y z
      induction z using Quotient.inductionOn with
      | _ x =>
        intro h
        obtain ⟨u, ⟨e,r⟩, _⟩ := unique a x y (Quotient.exact h)
        exact ⟨u, e, Quotient.sound r⟩

section Query

/-- Clients can query any input of a family, then reindex the original
environment. The response is a label, not a choice of one of its members. -/
abbrev query {X Y : Type} (f : X → Y) : Interface (yoneda.obj X) where
  Request a b := a.unop × (a ⟶ b)
  Label := Y
  act r s := some [(f ((show _ ⟶ X from s) r.1), (yoneda.obj X).map r.2 s)]

abbrev queries (X : Type) : Tests (yoneda.obj X) := fun _ _ => False

theorem query_iff {X Y : Type} (f : X → Y) (a : (Type)ᵒᵖ) (s t : (yoneda.obj X).obj a) :
    kernel (query f) (queries X) a s t ↔
      ∀ i, f ((show _ ⟶ X from s) i) = f ((show _ ⟶ X from t) i) := by
  let z := yoneda.map (TypeCat.ofHom f)
  constructor
  · intro h i
    exact (List.cons.inj (Option.some.inj (menu_eq h (b := a) (i,𝟙 a)))).1
  · intro h
    apply greatest (query f) (queries X) (q := z) _ (ConcreteCategory.hom_ext _ _ h)
    refine ⟨fun _ _ absurd => absurd.elim, ?_, ?_⟩
    · intro a b r x y e
      exact congrArg (fun g : a.unop ⟶ Y => some [g r.1]) e
    · intro a b r i x y e
      cases i with
      | zero => exact congrArg (fun g : a.unop ⟶ Y => some (r.2.unop ≫ g)) e
      | succ => rfl

variable {X Y A B : Type} (π : X → Y) (f : Y → A) (g : X → B)
  (proj : ∀ x y, g x = g y → f (π x) = f (π y))

include proj in
theorem query_over (a : (Type)ᵒᵖ) (x y : (yoneda.obj X).obj a)
    (h : kernel (query g) (queries X) a x y) :
    kernel (query f) (queries Y) a
      ((yoneda.map (TypeCat.ofHom π)).app a x) ((yoneda.map (TypeCat.ofHom π)).app a y) :=
  (query_iff ..).mpr fun i => proj _ _ ((query_iff ..).mp h i)

def quotientProjection (proj : ∀ x y, g x = g y → f (π x) = f (π y)) :
    face (query g) (queries X) ⟶ face (query f) (queries Y) :=
  descend _ _ ((yoneda.map (TypeCat.ofHom π)) ≫ observe (query f) (queries Y))
    (fun a x y h => Quotient.sound (query_over π f g proj a x y h))

theorem query_pullback :
    IsPullback (yoneda.map (TypeCat.ofHom π)) (observe (query g) (queries X))
      (observe (query f) (queries Y)) (quotientProjection π f g proj) ↔
      ∀ x y, f y = f (π x) → ∃! z, π z = y ∧ g z = g x := by
  unfold quotientProjection
  rw [comprehension_iff (over := query_over π f g proj)]
  constructor
  · intro h x y eq
    obtain ⟨z,⟨b,t⟩,unique⟩ := h (Opposite.op Bool)
      (TypeCat.ofHom fun _ => x) (TypeCat.ofHom fun _ => y) ((query_iff ..).mpr fun _ => eq)
    let z' : Bool ⟶ X := z
    refine ⟨z' true, ⟨congrArg (fun q : Bool ⟶ Y => q true) b, (query_iff ..).mp t true⟩, ?_⟩
    rintro u ⟨e,r⟩
    exact congrArg (fun q : Bool ⟶ X => q true)
      (unique (TypeCat.ofHom fun _ => u)
        ⟨ConcreteCategory.hom_ext _ _ (fun _ => e), (query_iff ..).mpr fun _ => r⟩)
  · intro h a x y eq
    choose z hz using fun i => (h _ _ ((query_iff ..).mp eq i))
    refine ⟨TypeCat.ofHom z, ⟨ConcreteCategory.hom_ext _ _ fun i => (hz i).1.1,
      (query_iff ..).mpr fun i => (hz i).1.2⟩, ?_⟩
    rintro u ⟨e,r⟩
    exact ConcreteCategory.hom_ext _ _ (fun i => (hz i).2 _
      ⟨congrArg (fun q : a.unop ⟶ Y => q i) e, (query_iff ..).mp r i⟩)

end Query

namespace PositionContext

variable {Call A : Type} (word : Call → List A)
abbrev Selected := Σ q : Call, Fin (word q).length
def base (z : Selected word) := z.1

variable {Y : Type} (atPosition : List A → Nat → Y)
def tagged (z : Selected word) := (word z.1, atPosition (word z.1) z.2.val)

/-- The base observer keeps the entire report. How much more is needed
for a continuation binding one of its occurrences? -/
def PreservesSelection : Prop :=
  IsPullback (yoneda.map (TypeCat.ofHom (base word))) (observe (query (tagged word atPosition)) (queries _))
    (observe (query word) (queries _))
    (quotientProjection (base word) word (tagged word atPosition) (fun _ _ h => (Prod.mk.inj h).1))

theorem selection_iff :
    PreservesSelection word atPosition ↔
      ∀ q, Function.Injective (fun i : Fin (word q).length => atPosition (word q) i.val) := by
  unfold PreservesSelection
  refine (query_pullback (base word) word (tagged word atPosition) (fun _ _ h => (Prod.mk.inj h).1)).trans ?_
  constructor
  · intro h q i j eq
    have e : (⟨q,i⟩ : Selected word) = ⟨q,j⟩ :=
      (h ⟨q,j⟩ q rfl).unique ⟨rfl, Prod.ext rfl eq⟩ ⟨rfl,rfl⟩
    exact eq_of_heq (Sigma.mk.inj e).2
  · rintro inj ⟨q,i⟩ y e
    change word y = word q at e
    have size : (word q).length = (word y).length := congrArg List.length e.symm
    let j : Fin (word y).length := Fin.cast size i
    have tag : tagged word atPosition ⟨y,j⟩ = tagged word atPosition ⟨q,i⟩ := by
      change (word y, atPosition (word y) i.val) = (word q, atPosition (word q) i.val)
      rw [e]
    refine ⟨⟨y,j⟩, ⟨rfl,tag⟩, ?_⟩
    rintro ⟨q',i'⟩ ⟨h,same⟩
    change q' = y at h
    subst q'
    have pos := inj y (a₁ := i') (a₂ := j) (Prod.mk.inj (same.trans tag.symm)).2
    exact congrArg (Sigma.mk y) pos

end PositionContext

end Mettapedia.Computability.ContextualExperiments
