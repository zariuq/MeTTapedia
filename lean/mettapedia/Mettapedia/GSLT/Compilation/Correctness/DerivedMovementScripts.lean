module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementServe

/-!
# Live scripts over filtered diagrams with silent images

There is one ordered block per submitted instruction, including the
empty blocks. Adjacent images can form a word without a firing.
Encoding commutes with every ind-morphism of this proof category
on supported sets of alternatives.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Translation

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

variable {L M N : Object}

theorem factor (r : L ⟶ M) (xs ys : Word) :
    r.along xs ys ↔ ∃ blocks, List.Forall₂ r.sends xs blocks ∧ blocks.flatten = ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro yes
      exact ⟨[],.nil,(show ys = [] from yes).symm⟩
    rintro ⟨bs,h,rfl⟩
    cases h
    rfl
  | cons c cs ih =>
    constructor
    · rintro ⟨a,b,head,tail,rfl⟩
      obtain ⟨bs,checked,rfl⟩ := (ih _).mp tail
      exact ⟨a::bs,.cons head checked,rfl⟩
    · rintro ⟨bs,yes,rfl⟩
      cases yes with
      | @cons _ b _ more step rest =>
        exact ⟨b,more.flatten,step,(ih _).mpr ⟨_,rest,rfl⟩,rfl⟩

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

structure Script (L : Object) where
  start : Pattern
  finish : Pattern
  commands : Word
  execution : Queue.issued (fun _ : Unit => L.stage) X a prior () start finish commands

def encode (L : Object) (p : Path L.stage) : Script X a prior L :=
  ⟨p.start,p.finish,p.steps,(Queue.issued_iff ..).mpr p.checked⟩

def decode (L : Object) (p : Script X a prior L) : Path L.stage :=
  ⟨p.start,p.finish,p.commands,(Queue.issued_iff (fun _ : Unit => L.stage) X a prior () _ _ _).mp p.execution⟩

def scripts (L : Object) : Path L.stage ≃ Script X a prior L where
  toFun := encode X a prior L
  invFun := decode X a prior L
  left_inv _ := rfl
  right_inv _ := rfl

/-- An empty receiving block still has one position in this list. -/
def receives (r : L ⟶ M) (p : Script X a prior L) (q : Script X a prior M) :=
  q.start = r.term p.start ∧ q.finish = r.term p.finish ∧
    ∃ blocks, List.Forall₂ r.sends p.commands blocks ∧ blocks.flatten = q.commands

theorem decoded (r : L ⟶ M) (p : Script X a prior L) (q : Script X a prior M) :
    receives X a prior r p q ↔
      r.carries (decode X a prior L p) (decode X a prior M q) :=
  and_congr_right (fun _ => and_congr_right (fun _ => (factor r p.commands q.commands).symm))

theorem routes (r : L ⟶ M) (s : M ⟶ N) (p : Script X a prior L) (t : Script X a prior N) :
    receives X a prior (r ≫ s) p t ↔
      ∃ q, receives X a prior r p q ∧ receives X a prior s q t := by
  rw [decoded]
  refine (Map.carries_comp ..).trans ?_
  constructor
  · rintro ⟨h,one,two⟩
    exact ⟨encode X a prior M h,(decoded ..).mpr one,(decoded ..).mpr two⟩
  rintro ⟨q,one,two⟩
  exact ⟨_,(decoded ..).mp one,(decoded ..).mp two⟩

def actions : LaxRelFunctor.{0} Object where
  obj := Script X a prior
  rel := receives X a prior
  rel_id _ _ := (decoded ..).mpr ((Map.identity_iff ..).mpr rfl)
  rel_comp _ _ _ _ _ l r := (routes ..).mpr ⟨_,l,r⟩

def comparison : LaxRelFunctor.Correspondence paths (actions X a prior) where
  encode := scripts X a prior
  matches_iff := fun r p q => decoded X a prior r (encode X a prior _ p) (encode X a prior _ q)

theorem exact : (actions X a prior).Strict := (comparison X a prior).strict strict

noncomputable section

def compile (D : IndDiagram Object) :
    strict.Outcomes D ≃ (exact X a prior).Outcomes D :=
  (comparison X a prior).equivalence strict D

theorem square {D E : IndDiagram Object} (f : D.value ⟶ E.value) (p : strict.Outcomes D) :
    compile X a prior E (strict.send f p) =
      (exact X a prior).send f (compile X a prior D p) :=
  (comparison X a prior).natural strict f p

end

end Translation

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
