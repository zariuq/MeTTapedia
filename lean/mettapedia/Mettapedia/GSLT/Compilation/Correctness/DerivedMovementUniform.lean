module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementPeriod

/-!
# A region where every finite observation suffices

Suppose both executions use an alphabet of m complete commands
closed under revision. A single horizon m - 1 serves every observation,
even when the blocks are unbounded in length. This concerns revision
count. Identifying equal infinite sequences remains a separate problem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Revision
variable {X : Object} (r : Revision X) {S : Finset Command}
    (closed : ∀ a ∈ S, r.edit a ∈ S)

def Drawn (S : Finset Command) (p : Stream X) :=
  ∀ i, ∀ c ∈ p.val.part i, c ∈ S

theorem drawn {p : Stream X} (uses : Drawn S p) (i n : ℕ) :
    ∀ c ∈ (p.val.take i n).steps, c ∈ S := by
  change ∀ c ∈ p.val.segment i n, c ∈ S
  induction n with
  | zero => simp [Run.segment]
  | succ n ih =>
    rw [Run.segment]
    exact List.forall_mem_append.mpr ⟨ih,uses _⟩

theorem record (p : Path X.stage) (n : ℕ) :
    (r.path^[n] p).start = p.start ∧ (r.path^[n] p).finish = p.finish ∧
    (r.path^[n] p).steps = p.steps.map (r.edit^[n]) := by
  induction n with
  | zero => exact ⟨rfl,rfl,(List.map_id _).symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1,ih.2.1,?_⟩
    change (r.path^[n] p).steps.map _ = _
    rw [ih.2.2,List.map_map,Function.iterate_succ']

include closed in
theorem horizon {p q : Path X.stage} (u : ∀ c ∈ p.steps, c ∈ S) (v : ∀ c ∈ q.steps, c ∈ S)
    (agreed : strict.pack r.series 0 {p} = strict.pack r.series 0 {q}) :
    r.path^[S.card-1] p = r.path^[S.card-1] q := by
  obtain ⟨k,same⟩ := (r.past ..).mp agreed
  have ap := r.record p k
  have bs := r.record q k
  rw [same] at ap
  have aq := r.record p (S.card-1)
  have bq := r.record q (S.card-1)
  apply Path.ext
  · rw [aq.1,bq.1,← ap.1,bs.1]
  · rw [aq.2.1,bq.2.1,← ap.2.1,bs.2.1]
  rw [aq.2.2,bq.2.2]
  exact Horizon.lists closed u v (ap.2.2.symm.trans bs.2.2)

include closed in
theorem uniform {p q : Stream X} (u : Drawn S p) (v : Drawn S q) :
    r.AtEveryDepth p q ↔ r.update^[S.card-1] p = r.update^[S.card-1] q := by
  constructor
  · intro yes
    apply Subtype.ext
    apply (Run.complete ..).mpr
    intro n
    rw [← r.commute,← r.commute]
    exact r.horizon closed (drawn u 0 n) (drawn v 0 n) (yes n)
  intro h
  exact r.observes ((r.future ..).mpr ⟨_,h⟩)

include closed in
theorem under_revision {p q : Stream X} (u : Drawn S p) (v : Drawn S q) :
    r.AtEveryDepth p q ↔
      stream_strict.pack r.series 0 {p} = stream_strict.pack r.series 0 {q} :=
  ⟨fun h => (r.future ..).mpr ⟨_,(r.uniform closed u v).mp h⟩,r.observes⟩

end Revision

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
