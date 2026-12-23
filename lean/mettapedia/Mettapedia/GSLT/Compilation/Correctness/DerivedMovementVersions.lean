module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementRevision

/-!
# Equality after a finite number of revisions

A tower iterates one revision of a proof record. This gives
both a history object and a stream object in the same filtered
presentation. Equality at either object requires a single common
stage and full equality of the corresponding revised records.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Revision
open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)

variable {X : Object} (r : Revision X)

def span : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n+1 => span n ≫ r.arrow

theorem addition (m n : ℕ) : r.span (m+n) = r.span m ≫ r.span n := by
  induction n with
  | zero => rw [Nat.add_zero,span,Category.comp_id]
  | succ n ih => rw [Nat.add_succ,span,span,ih,Category.assoc]

abbrev series : IndDiagram Object where
  I := ℕ
  F :=
    { obj := fun _ => X
      map := fun {i j} _ => r.span (j-i)
      map_id := fun i => by rw [Nat.sub_self,span]
      map_comp := by
        intro i j k u v
        have left := leOfHom u
        have right := leOfHom v
        rw [← addition,show j-i+(k-j) = k-i by omega] }

variable {R : LaxRelFunctor.{0} Object} (S : R.Strict)
  (d : R.obj X → R.obj X) (move : ∀ x y, R.rel r.arrow x y ↔ d x = y)

include move S in
theorem evolves (p : R.obj X) (n : ℕ) :
    R.direct (r.span n) {p} = {(d^[n]) p} := by
  induction n with
  | zero => rw [span,S.direct_id,Function.iterate_zero_apply]
  | succ n ih =>
    rw [span,S.direct_comp,ih,Function.iterate_succ_apply']
    ext y
    rw [R.mem_direct_singleton,move,Set.mem_singleton_iff,eq_comm]

include move in
theorem comparison (p q : R.obj X) :
    S.pack r.series 0 {p} = S.pack r.series 0 {q} ↔
      ∃ n : ℕ, d^[n] p = d^[n] q := by
  rw [S.pack_eq_at]
  constructor
  · rintro ⟨n,u,eq⟩
    change R.direct (r.span (n-0)) {p} = R.direct (r.span (n-0)) {q} at eq
    rw [r.evolves S d move,r.evolves S d move,Set.singleton_eq_singleton_iff] at eq
    exact ⟨_,eq⟩
  rintro ⟨n,eq⟩
  refine ⟨n,homOfLE (Nat.zero_le _),?_⟩
  change R.direct (r.span (n-0)) {p} = R.direct (r.span (n-0)) {q}
  rw [Nat.sub_zero,r.evolves S d move,r.evolves S d move,eq]

theorem past (p q : Path X.stage) :
    strict.pack r.series 0 {p} = strict.pack r.series 0 {q} ↔
      ∃ n, r.path^[n] p = r.path^[n] q :=
  r.comparison strict r.path (r.path_iff) _ _

theorem future (p q : Stream X) :
    stream_strict.pack r.series 0 {p} = stream_strict.pack r.series 0 {q} ↔
      ∃ n, r.update^[n] p = r.update^[n] q :=
  r.comparison stream_strict r.update
    (fun p q => (r.unique p.val q.val).trans ⟨fun h => Subtype.ext h,
      fun h => congrArg Subtype.val h⟩) _ _

end Revision

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
