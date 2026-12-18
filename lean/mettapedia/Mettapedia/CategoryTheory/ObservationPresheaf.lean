module

public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# The presheaf of future observations

A measurement in each context need not be natural. Retain its value
after every admissible substitution. This is right adjoint to forgetting
the restriction maps. Its image, not the unconstrained function space,
records the least distinctions needed by all subsequent measurements.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CategoryTheory.ObservationPresheaf
open _root_.CategoryTheory Opposite

universe u v w

variable {C : Type u} [Category.{v} C]

def forget (C : Type u) [Category.{v} C] :
    (Cᵒᵖ ⥤ Type (max u v w)) ⥤ (C → Type (max u v w)) where
  obj X c := X.obj (op c)
  map f c := f.app (op c)

def future (A : C → Type (max u v w)) : Cᵒᵖ ⥤ Type (max u v w) where
  obj c := ∀ d : C, (d ⟶ c.unop) → A d
  map f := TypeCat.ofHom (fun x d g => x d (g ≫ f.unop))
  map_id c := by
    ext x d g
    simp
  map_comp f g := by
    ext x d h
    simp

def cofree (C : Type u) [Category.{v} C] :
    (C → Type (max u v w)) ⥤ (Cᵒᵖ ⥤ Type (max u v w)) where
  obj := future
  map f := { app c := TypeCat.ofHom (fun x d g => f d (x d g))
             naturality := fun _ _ _ => rfl }

variable {X Y : Cᵒᵖ ⥤ Type (max u v w)} {A : C → Type (max u v w)}

def lift (read : (forget C).obj X ⟶ A) : X ⟶ future A where
  app c := TypeCat.ofHom (fun x d f => read d (X.map f.op x))
  naturality {c d} f := by
    ext x
    funext e g
    simp [future]

def now (T : X ⟶ future A) : (forget C).obj X ⟶ A :=
  fun c => TypeCat.ofHom (fun x => T.app (op c) x c (𝟙 c))

@[simp] theorem lift_apply (read : (forget C).obj X ⟶ A)
    (c : Cᵒᵖ) (x : X.obj c) (d : C) (f : d ⟶ c.unop) :
    (lift read).app c x d f = read d (X.map f.op x) := rfl

theorem recover (read : (forget C).obj X ⟶ A) : now (lift read) = read := by
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  change read c (X.map (𝟙 (op c)) x) = _
  rw [X.map_id]
  rfl

theorem unique (T : X ⟶ future A) : lift (now T) = T := by
  ext c x
  funext d f
  change T.app (op d) (X.map f.op x) d (𝟙 d) = _
  have natural := ConcreteCategory.congr_hom (T.naturality f.op) x
  change T.app (op d) (X.map f.op x) = _ at natural
  rw [natural]
  change T.app c x d (𝟙 d ≫ f) = T.app c x d f
  rw [Category.id_comp]

def homEquiv (X : Cᵒᵖ ⥤ Type (max u v w)) (A : C → Type (max u v w)) :
    ((forget C).obj X ⟶ A) ≃ (X ⟶ (cofree C).obj A) :=
  ⟨lift, now, recover, unique⟩

def adjunction (C : Type u) [Category.{v} C] :
    forget C ⊣ (cofree C : (C → Type (max u v w)) ⥤ _) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

variable (read : (forget C).obj X ⟶ A)

abbrev records := Subfunctor.range (lift read)

def represent : X ⟶ (records read).toFunctor := Subfunctor.toRange (lift read)

theorem at_identity (c : C) (x : X.obj (op c)) :
    ((represent read).app (op c) x).val c (𝟙 c) = read c x := by
  change read c (X.map (𝟙 (op c)) x) = _
  rw [X.map_id]
  rfl

theorem same_iff (c : C) (x y : X.obj (op c)) :
    (represent read).app (op c) x = (represent read).app (op c) y ↔
      ∀ d (f : d ⟶ c), read d (X.map f.op x) = read d (X.map f.op y) := by
  rw [Subtype.ext_iff]
  exact ⟨fun h d f => congrFun (congrFun h d) f, fun h => funext (fun d => funext (h d))⟩

theorem lift_factors (q : X ⟶ Y)
    (out : (forget C).obj Y ⟶ A) (recovers : (forget C).map q ≫ out = read) :
    q ≫ lift out = lift read := by
  rw [← recovers]
  ext c x
  funext d f
  change out d (Y.map f.op (q.app c x)) = out d (q.app _ (X.map f.op x))
  rw [← NatTrans.naturality_apply]

/-- Every sufficient representation, after restricting it to actual
programs, has one and only one map to the realized observations.
The proof reads the supplied representation, without choosing a
source term for each of its codes. -/
theorem least (q : X ⟶ Y)
    (out : (forget C).obj Y ⟶ A) (recovers : (forget C).map q ≫ out = read) :
    ∃! k : (Subfunctor.range q).toFunctor ⟶ (records read).toFunctor,
      Subfunctor.toRange q ≫ k = represent read := by
  let view := (Subfunctor.range q).ι ≫ lift out
  have triangle : Subfunctor.toRange q ≫ view = lift read := by
    rw [← lift_factors read q out recovers]
    simp only [view, ← Category.assoc, Subfunctor.toRange_ι]
  have included : Subfunctor.range view ≤ records read := by
    rintro c _ ⟨⟨_,x,rfl⟩,rfl⟩
    exact ⟨x, by rw [← triangle]; rfl⟩
  let k := Subfunctor.lift view included
  have eq : Subfunctor.toRange q ≫ k = represent read := by
    apply (cancel_mono (records read).ι).mp
    rw [Category.assoc, Subfunctor.lift_ι, triangle]
    exact (Subfunctor.toRange_ι _).symm
  exact ⟨k, eq, fun _ same => (cancel_epi (Subfunctor.toRange q)).mp (same.trans eq.symm)⟩

theorem onto (c : Cᵒᵖ) : Function.Surjective ((represent read).app c) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- A natural operation descends through a possibly non-natural test
exactly when the present measurement of its result is constant on
indistinguishable inputs. Naturality supplies all future measurements. -/
theorem descent_iff {B : C → Type (max u v w)} (result : (forget C).obj Y ⟶ B) (run : X ⟶ Y) :
    (∃! k : (records read).toFunctor ⟶ (records result).toFunctor,
      represent read ≫ k = run ≫ represent result) ↔
    ∀ c (x y : X.obj (op c)), (represent read).app (op c) x = (represent read).app (op c) y →
      result c (run.app (op c) x) = result c (run.app (op c) y) := by
  constructor
  · rintro ⟨k, law, _⟩ c x y same
    have eq := congrArg (k.app (op c)) same
    change (represent read ≫ k).app (op c) x = (represent read ≫ k).app (op c) y at eq
    rw [law] at eq
    have measured := congrArg (fun z => z.val c (𝟙 c)) eq
    change ((represent result).app _ (run.app _ x)).val _ _ =
      ((represent result).app _ (run.app _ y)).val _ _ at measured
    simpa only [at_identity] using measured
  · intro test
    choose pre sectionEq using fun c => onto read c
    let out : (forget C).obj (records read).toFunctor ⟶ B :=
      fun c => TypeCat.ofHom (fun v => result c (run.app (op c) (pre (op c) v)))
    have law : (forget C).map (represent read) ≫ out = (forget C).map run ≫ result := by
      funext c
      apply ConcreteCategory.hom_ext
      intro x
      exact test c _ x (sectionEq _ _)
    have factor := lift_factors _ _ _ law
    have triangle : represent read ≫ lift out = run ≫ lift result :=
      factor.trans (lift_factors _ _ result rfl).symm
    have range : Subfunctor.range (lift out) ≤ records result := by
      rintro c _ ⟨x, rfl⟩
      obtain ⟨v, rfl⟩ := onto read c x
      exact ⟨run.app c v, congrArg (fun p : X ⟶ future B => p.app c v) triangle.symm⟩
    let k := Subfunctor.lift (lift out) range
    have eq : represent read ≫ k = run ≫ represent result := by
      apply (cancel_mono (records result).ι).mp
      rw [Category.assoc, Category.assoc, Subfunctor.lift_ι, triangle]
      rfl
    exact ⟨k,eq,fun _ same => (cancel_epi (Subfunctor.toRange (lift read))).mp
      (same.trans eq.symm)⟩

namespace Controls

/-- A secret bit and an unrelated bit are carried unchanged. Opening
the lower context makes just the secret visible. -/
def secrets := (Functor.const Boolᵒᵖ).obj (Bool × Bool)
abbrev Replies := fun _ : Bool => Bool
def openBelow : (forget Bool).obj secrets ⟶ Replies :=
  fun i => TypeCat.ofHom fun x => if i then false else x.1

def blind : (forget Bool).obj secrets ⟶ Replies :=
  fun _ => TypeCat.ofHom fun x => x.2

theorem indistinguishable_now :
    openBelow true (true,false) = openBelow true (false,false) := rfl

theorem different_records :
    (represent openBelow).app (op true) (true,false) ≠
      (represent openBelow).app (op true) (false,false) := by
  intro eq
  have mismatch : true = false := (same_iff openBelow true _ _).mp eq false (homOfLE (by decide))
  cases mismatch

theorem forgets_unrelated :
    (represent openBelow).app (op true) (true,false) =
      (represent openBelow).app (op true) (true,true) := by
  apply (same_iff ..).mpr
  intro j f
  rfl

theorem no_release :
    ¬ ∃ k : (records openBelow).toFunctor ⟶ (records blind).toFunctor,
        represent openBelow ≫ k = represent blind := by
  rintro ⟨k, law⟩
  have eq := congrArg (k.app (op true)) forgets_unrelated
  change (represent openBelow ≫ k).app (op true) (true,false) =
    (represent openBelow ≫ k).app (op true) (true,true) at eq
  rw [law] at eq
  have mismatch : false = true := (same_iff blind true _ _).mp eq true (𝟙 true)
  cases mismatch

end Controls

end Mettapedia.CategoryTheory.ObservationPresheaf
