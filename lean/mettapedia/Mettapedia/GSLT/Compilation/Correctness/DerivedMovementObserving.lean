module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementVersions

/-!
# All finite observations and one common revision

In a fixed stage, a run is determined by all its initial
segments at the recorded cuts, including empty segments.
After passing to the filtered presentation there are two orders
for the quantifiers. Uniform agreement requires one revision
count that serves every observation depth at once.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

variable {X : Object}

theorem Run.agree {x y : Run X} (points : ∀ i, x.state i = y.state i)
    (words : ∀ i, x.part i = y.part i) : x = y := by
  have a := funext points
  have b := funext words
  cases x
  cases y
  cases a
  cases b
  rfl

theorem Run.complete (x y : Run X) :
    x = y ↔ ∀ i, x.take 0 i = y.take 0 i := by
  refine ⟨fun eq i => eq ▸ rfl,fun equal => ?_⟩
  have walk : ∀ i, x.segment 0 i = y.segment 0 i := fun i => congrArg Path.steps (equal i)
  apply Run.agree
  · intro i
    have last : x.state (0+i) = y.state (0+i) := congrArg Path.finish (equal i)
    rwa [Nat.zero_add] at last
  · intro i
    have u := walk (i+1)
    rw [Run.segment,Run.segment,walk i,Nat.zero_add] at u
    exact List.append_cancel_left u

namespace Revision

variable (r : Revision X)

theorem commute (p : Stream X) (k i n : ℕ) :
    r.path^[k] (p.val.take i n) = (r.update^[k] p).val.take i n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',r.square]

theorem points (p : Stream X) (k i : ℕ) :
    (r.update^[k] p).val.state i = p.val.state i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply'];exact ih

theorem parts (p : Stream X) (k i : ℕ) :
    (r.update^[k] p).val.part i = (p.val.part i).map (r.edit^[k]) := by
  induction k with
  | zero => exact List.map_id .. |>.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((r.update^[k] p).val.part i).map _ = _
    rw [ih,List.map_map,Function.iterate_succ']

def AtEveryDepth (p q : Stream X) :=
  ∀ n : ℕ, strict.pack r.series 0 {p.val.take 0 n} = strict.pack r.series 0 {q.val.take 0 n}

theorem separately (p q : Stream X) :
    r.AtEveryDepth p q ↔ ∀ n, ∃ k, (r.update^[k] p).val.take 0 n =
      (r.update^[k] q).val.take 0 n := by
  apply forall_congr'
  intro i
  exact (r.past _ _).trans (exists_congr fun k => by rw [r.commute, r.commute])

theorem together (p q : Stream X) :
    stream_strict.pack r.series 0 {p} = stream_strict.pack r.series 0 {q} ↔
      ∃ k, ∀ n, (r.update^[k] p).val.take 0 n = (r.update^[k] q).val.take 0 n := by
  rw [future]
  exact exists_congr fun _ => Subtype.ext_iff.trans (Run.complete ..)

theorem observes {p q : Stream X}
    (eq : stream_strict.pack r.series 0 {p} = stream_strict.pack r.series 0 {q}) :
    r.AtEveryDepth p q := by
  obtain ⟨k,all⟩ := (r.together ..).mp eq
  exact (r.separately ..).mpr fun n => ⟨k,all n⟩

end Revision

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
