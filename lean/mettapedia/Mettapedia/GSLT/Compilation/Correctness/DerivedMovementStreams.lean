module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementProgress

/-!
# Productive streams over a filtered presentation

An infinite response is recorded with its cuts. Restricting to live
runs still gives a strict action. In a composite the intermediate
run must be live because the final one is live. This does not claim
that every choice of an interpretation is productive.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)

abbrev Stream (X : Object) := {t : Run X // t.Active}

def streams : LaxRelFunctor.{0} Object where
  obj := Stream
  rel r x y := Map.runs r x.val y.val
  rel_id _ _ := (Map.same_run ..).mpr rfl
  rel_comp _ _ _ _ _ l m := (Map.compound ..).mpr ⟨_,l,m⟩

theorem stream_strict : streams.Strict where
  normal _ _ _ h := Subtype.ext ((Map.same_run ..).mp h)
  factor r s x z h := by
    obtain ⟨y,l,m⟩ := (Map.compound r s x.val z.val).mp h
    exact ⟨⟨y,s.reflects m z.property⟩,l,m⟩

namespace Flow

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

structure Service (L : Object) where
  state : ℕ → Pattern
  blocks : ℕ → Word
  runs : ∀ i, Queue.issued (fun _ : Unit => L.stage) X a prior ()
    (state i) (state (i+1)) (blocks i)
  live : ∀ n, ∃ i, n ≤ i ∧ ¬ Silent (blocks i)

variable {L M N : Object}

def encode (L : Object) (p : Stream L) : Service X a prior L :=
  ⟨p.val.state,p.val.part,fun i => (Queue.issued_iff ..).mpr (p.val.checked i),p.property⟩

def recover (L : Object) (p : Service X a prior L) : Stream L :=
  ⟨⟨p.state,p.blocks,fun i => (Queue.issued_iff (fun _ : Unit => L.stage)
    X a prior () _ _ _).mp (p.runs i)⟩,p.live⟩

def whole (L : Object) : Stream L ≃ Service X a prior L where
  toFun := encode X a prior L
  invFun := recover X a prior L
  left_inv _ := rfl
  right_inv _ := rfl

def receives (r : L ⟶ M) (p : Service X a prior L) (q : Service X a prior M) :=
  (∀ i, q.state i = r.term (p.state i)) ∧ ∀ i,
    ∃ blocks, List.Forall₂ r.sends (p.blocks i) blocks ∧ blocks.flatten = q.blocks i

theorem aligned (r : L ⟶ M) (p : Service X a prior L) (q : Service X a prior M) :
    receives X a prior r p q ↔
      r.runs (recover X a prior L p).val (recover X a prior M q).val :=
  and_congr_right (fun _ => forall_congr' fun i =>
    (Translation.factor r (p.blocks i) (q.blocks i)).symm)

def service : LaxRelFunctor.{0} Object where
  obj := Service X a prior
  rel := receives X a prior
  rel_id _ _ := (aligned ..).mpr ((Map.same_run ..).mpr rfl)
  rel_comp _ _ _ _ _ l m := (aligned ..).mpr
    ((Map.compound ..).mpr ⟨_,(aligned ..).mp l,(aligned ..).mp m⟩)

def matching : LaxRelFunctor.Correspondence streams (service X a prior) where
  encode := whole X a prior
  matches_iff r p q := aligned X a prior r (encode X a prior _ p) (encode X a prior _ q)

theorem exact : (service X a prior).Strict := (matching X a prior).strict stream_strict

noncomputable section

def compile (D : IndDiagram Object) :
    stream_strict.Outcomes D ≃ (exact X a prior).Outcomes D :=
  (matching X a prior).equivalence stream_strict D

theorem square {D E : IndDiagram Object} (f : D.value ⟶ E.value) (p : stream_strict.Outcomes D) :
    compile X a prior E (stream_strict.send f p) =
      (exact X a prior).send f (compile X a prior D p) :=
  (matching X a prior).natural stream_strict f p

end
end Flow

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
