module

public import Mettapedia.GSLT.Compilation.Correctness.DependentChannels
public import Mettapedia.GSLT.Core.StepsFromJudgments
public import Mettapedia.GSLT.Core.IndOperational
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Operational interpretation of dependent channels

A selected channel is enabled by a declaration check and a successful
replay at the requested sequent. Transport sends the ordered local
assumptions and the actual fields of each question along the syntactic
interpretation. The receiving language can use its own proof.

Asking questions in the realized inference theory gives exactly the
moves, equations and finite paths of the realized checked programs.
This applies also when distinct states have the same image later.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (mapDiagram mapNatIso)
open IndexedOperational
open IndexedOperational.OperationalColimits (inject transport_inject Test)

variable {n : Nat}

def states (n : Nat) : View n ⥤ Type where
  obj := View.State
  map f := TypeCat.ofHom f.state
  map_id A := ConcreteCategory.hom_ext _ _ fun x => ChannelMap.state_identity A x
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => f.state_comp g x

abbrev facts (n : Nat) := base n ⋙ systems

def channels (n : Nat) (k : Role) : Questions (facts n) (states n) where
  Label A := A.At k
  ask A := A.query k
  carry f i := ⟨f.locate k i,f.query k i⟩

def dynamics (n : Nat) : Dynamics (facts n) (states n) :=
  ⟨channels n .equation,channels n .reduction⟩

abbrev original (n : Nat) := (dynamics n).systems

namespace View

variable (A : View n)

abbrev Evidence (k : Role) := A.At k × Receipts A.L.declarations × Record A.L

def verify (k : Role) (x y : A.State) (w : A.Evidence k) :=
  accept A.L (A.request k w.1 x y) w.2.1 w.2.2

def enabled (k : Role) (x y : A.State) := ∃ w, A.verify k x y w = true

theorem enabled_iff (k : Role) (x y : A.State) :
    A.enabled k x y ↔ (channels n k).supported A x y := by
  constructor
  · rintro ⟨⟨i,p,r⟩,ok⟩
    exact ⟨i,(accepted A.base (A.query k i x y)).mpr ⟨p,r,ok⟩⟩
  · rintro ⟨i,proved⟩
    obtain ⟨p,r,ok⟩ := (accepted A.base (A.query k i x y)).mp proved
    exact ⟨(i,p,r),ok⟩

abbrev program := generated (A.enabled .equation) (A.enabled .reduction)

def comparison : (original n).obj A ≅ (⟨A.program⟩ : OperationalTheory) where
  hom := generatedMap id (fun x y => (A.enabled_iff .equation x y).mpr)
    (fun x y => (A.enabled_iff .reduction x y).mpr)
  inv := generatedMap id (fun x y => (A.enabled_iff .equation x y).mp)
    (fun x y => (A.enabled_iff .reduction x y).mp)
  hom_inv_id := OperationalTranslation.ext rfl
  inv_hom_id := OperationalTranslation.ext rfl

end View

theorem ChannelMap.transfer {A B : View n} (f : ChannelMap A B)
    (k : Role) (x y : A.State) (w : A.Evidence k) (h : A.verify k x y w) :
    ∃ z : B.Evidence k, z.1 = f.locate k w.1 ∧ B.verify k (f.state x) (f.state y) z := by
  obtain ⟨proof,log,valid⟩ := f.hom.property.transfer B.base.checked
    (q := (A.query k w.1 x y).val) h
  change accept B.L (interpret f.hom (A.query k w.1 x y)).val proof log = true at valid
  rw [f.query] at valid
  exact ⟨(_,proof,log),rfl,valid⟩

theorem ChannelMap.enabled {A B : View n} (f : ChannelMap A B)
    (k : Role) (x y : A.State) :
    A.enabled k x y → B.enabled k (f.state x) (f.state y) := by
  rintro ⟨w,ok⟩
  obtain ⟨z,_,proof⟩ := f.transfer k x y w ok
  exact ⟨z,proof⟩

def emitted (n : Nat) : View n ⥤ OperationalTheory where
  obj A := ⟨A.program⟩
  map f := generatedMap f.state (f.enabled .equation) (f.enabled .reduction)
  map_id A := OperationalTranslation.ext (funext fun x => ChannelMap.state_identity A x)
  map_comp f g := OperationalTranslation.ext (funext fun x => f.state_comp g x)

def natural (n : Nat) : original n ≅ emitted n :=
  NatIso.ofComponents View.comparison (fun _ => OperationalTranslation.ext rfl)

noncomputable def naturalInd (n : Nat) :
    IndDiagram.lift (original n) ≅ IndDiagram.lift (emitted n) :=
  IndDiagram.liftFunctor.mapIso (natural n)

namespace Realization

variable (X : IndDiagram (View n))

abbrev inferred := (dynamics n).inferred X
abbrev programs := X.F ⋙ emitted n
abbrev run := OperationalColimits.theory (programs X)

noncomputable def comparison : (⟨inferred X⟩ : OperationalTheory) ≅ ⟨run X⟩ :=
  (dynamics n).comparison X ≪≫ IndDiagram.descendIso (𝟭 _)
    (OperationalColimits.realization (𝟭 _) (mapDiagram (original n) X))
    (OperationalColimits.realization (𝟭 _) (mapDiagram (emitted n) X))
    (mapNatIso (natural n) X)

abbrev fromStage (i : X.I) (x : (X.F.obj i).State) : (inferred X).Term :=
  inject (X.F ⋙ original n) i x

theorem atStage (i : X.I) (x : (X.F.obj i).State) :
    (comparison X).hom.mapTerm (fromStage X i x) = inject (programs X) i x :=
  transport_inject (𝟭 _) (IndDiagram.mapNat_rep (natural n).hom X i) x

theorem observation (q : Test) (x y : (inferred X).Term) :
    q.holds (inferred X) x y ↔
      q.holds (run X) ((comparison X).hom.mapTerm x) ((comparison X).hom.mapTerm y) := by
  refine ⟨q.carry (comparison X).hom,fun h => ?_⟩
  have undo (z : (inferred X).Term) :
      (comparison X).inv.mapTerm ((comparison X).hom.mapTerm z) = z :=
    congrArg (fun u : OperationalTranslation (inferred X) (inferred X) => u.mapTerm z)
      (comparison X).hom_inv_id
  exact (undo x) ▸ (undo y) ▸ q.carry (comparison X).inv h

end Realization

#print axioms ChannelMap.transfer
#print axioms naturalInd
#print axioms Realization.observation

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public
