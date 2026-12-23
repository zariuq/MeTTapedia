module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementColumns

/-!
# Checking every reconstructed command of a receiving history

For any supplied grouping that parses completely, checking the listed
commands is sufficient and necessary to check the original proof.
Failure to agree on the grouping, on the selected proof or on the
target endpoints is distinct from failure of an equality leaf.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Columns
open Equality (Shape)

theorem nonempty (s : Shape) : 0 < s.leaves := by
  induction s with
  | leaf => exact Nat.zero_lt_one
  | cut _ _ l r => rw [Shape.leaves];omega

theorem verify_cut {s : Shape} {x y : Pattern} {p : Proof} {xs : Word}
    (h : s.Spells x y p xs) (i j : Pattern) (tail : Word) :
    Checked A i j (xs ++ tail) ↔ Checked A i j (.convert x y p::tail) := by
  rw [Movement.split,cons]
  constructor
  · rintro ⟨mid,l,r⟩
    have starts := (Shape.layout h).1
    have eq : i = x := by
      cases xs with
      | nil =>
        have pos := nonempty s
        rw [← (Shape.layout h).2.2,List.length_nil] at pos
        omega
      | cons a _ => exact l.1.1.trans starts.1.symm
    subst i
    obtain rfl := end_unique l.1 starts
    exact ⟨rfl,(Shape.verify A h).mpr l,r⟩
  rintro ⟨rfl,ok,last⟩
  exact ⟨_,(Shape.verify A h).mp ok,last⟩

theorem verify (A : Stage) (i j : Pattern) {fs : List Form} {xs ys : Word}
    (ok : read fs ys = some xs) :
    Checked A i j ys ↔ Checked A i j xs := by
  induction fs generalizing xs ys i with
  | nil =>
    cases ys <;> cases ok
    rfl
  | cons f fs ih =>
    cases f with
    | fire =>
      rcases ys with _|⟨e|⟨x,y,p⟩,rest⟩ <;> try contradiction
      obtain ⟨ws,more,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [cons,cons,ih _ more]
    | equality t =>
      rw [read] at ok
      obtain ⟨⟨⟨x,y,p⟩,zs⟩,one,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ws,verified,delivered⟩ := Option.bind_eq_some_iff.mp rest
      cases delivered
      obtain ⟨bs,actual,rfl⟩ := Shape.parse one
      rw [verify_cut actual,cons,cons,ih _ verified]

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem executes (i j : Pattern) {fs : List Form} {xs ys : Word} (ok : read fs ys = some xs) :
    Queue.issued (fun _ : Unit => A) X a prior () i j ys ↔ Checked A i j xs :=
  (Queue.issued_iff ..).trans (verify _ _ _ ok)

theorem deploy (p : Path A) :
    Queue.issued (fun _ : Unit => A) X a prior () p.start p.finish (leaves p.steps) :=
  (executes X a prior _ _ (left_inverse p.steps)).mpr p.checked

end Columns

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
