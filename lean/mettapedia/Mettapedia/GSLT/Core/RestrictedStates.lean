module

public import Mettapedia.GSLT.Core.IndexedOperational

/-!
# Restriction of an operational theory to selected states

An edge of the restriction has both endpoints in the chosen set.
A path therefore needs each intermediate state in that set too.
Inclusion reflects all outgoing behavior exactly when the selected
part is closed under the original step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational.RestrictedStates

open Ultrainfinite (StepCover)

universe u v w

variable {S : GSLT.{u}} {T : GSLT.{v}} {U : GSLT.{w}}

def theory (S : GSLT.{u}) (P : S.Term → Prop) : GSLT where
  Term := Subtype P
  equations := Setoid.comap Subtype.val S.equations
  rewrites x y := S.Step x.val y.val
  rewrites_resp_left := by
    intro x y z eq step
    obtain ⟨_,moved,align⟩ := S.rewrites_resp_left eq step
    exact ⟨z,S.rewrites_resp_right moved (S.equations.iseqv.symm align),S.equations.iseqv.refl _⟩
  rewrites_resp_right := fun step eq => S.rewrites_resp_right step eq

variable {P : S.Term → Prop} {Q : T.Term → Prop} {R : U.Term → Prop}

def includeStates (P : S.Term → Prop) : OperationalTranslation (theory S P) S where
  mapTerm := Subtype.val
  mapEquiv h := h
  mapStep h := h

def acts (f : OperationalTranslation S T) (P : S.Term → Prop) (Q : T.Term → Prop) :=
  ∀ x, P x → Q (f.mapTerm x)

def map (f : OperationalTranslation S T) (ok : acts f P Q) :
    OperationalTranslation (theory S P) (theory T Q) where
  mapTerm x := ⟨f.mapTerm x.val,ok _ x.property⟩
  mapEquiv h := f.mapEquiv h
  mapStep h := f.mapStep h

theorem comp (f : OperationalTranslation S T) (g : OperationalTranslation T U)
    (a : acts f P Q) (b : acts g Q R) :
    (map f a).comp (map g b) = map (f.comp g) (fun x h => b _ (a x h)) :=
  OperationalTranslation.ext rfl

theorem faithful_on (f g : OperationalTranslation S T) (a : acts f P Q) (b : acts g P Q) :
    map f a = map g b ↔ ∀ x, P x → f.mapTerm x = g.mapTerm x := by
  constructor
  · intro eq x ok
    exact congrArg (fun u : OperationalTranslation (theory S P) (theory T Q) => (u.mapTerm ⟨x,ok⟩).val) eq
  · intro eq
    exact OperationalTranslation.ext (funext fun x => Subtype.ext (eq x.val x.property))

theorem covered (P : S.Term → Prop) :
    Nonempty (StepCover (theory S P) S (includeStates P).mapTerm) ↔
      ∀ x y, P x → S.Step x y → P y := by
  constructor
  · rintro ⟨c⟩ x y here step
    obtain ⟨t,_,eq⟩ := c.liftStep (sourceTerm := ⟨x,here⟩) step
    exact eq ▸ t.property
  · intro closed
    exact ⟨⟨fun h => h,fun {x y} h => ⟨⟨y,closed _ _ x.property h⟩,h,rfl⟩⟩⟩

#print axioms faithful_on
#print axioms covered

end Mettapedia.GSLT.IndexedOperational.RestrictedStates
