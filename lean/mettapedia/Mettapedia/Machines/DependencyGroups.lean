module

public import Mettapedia.Machines.DependencyFinishOrder

/-!
# Recovering mutually dependent groups

Run the second walk against the transposed edges, retiring the whole
set reached from each remaining root. Every component is found once,
starting from any list of requested names. Edges may mention names
outside the current domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DependencyWalk

variable {α : Type} {g h : α → List α} {world u v : Finset α}
    {a b c : α} {order : List α}

def Strong (g : α → List α) (world : Finset α) (a b : α) :=
  Reached g world [a] b ∧ Reached g world [b] a

theorem Strong.refl (here : a ∈ world) : Strong g world a a :=
  ⟨.refl here,.refl here⟩

theorem Strong.symm (p : Strong g world a b) : Strong g world b a := ⟨p.2, p.1⟩

theorem Strong.trans (p : Strong g world a b) (q : Strong g world b c) :
    Strong g world a c := ⟨p.1.compose q.1, q.2.compose p.2⟩

def Saturated (g : α → List α) (world u : Finset α) :=
  ∀ x ∈ u, ∀ y, Strong g world x y → y ∈ u

theorem Reached.restrictTo (p : Reached g world [a] b)
    (between : ∀ x, Reached g world [a] x → Reached g world [x] b → x ∈ u) :
    Reached g u [a] b := by
  induction p with
  | root atStart inside =>
    obtain rfl := List.mem_singleton.mp atStart
    exact .refl (between _ (.refl inside) (.refl inside))
  | step prior edge active ih =>
    have link := Reached.step (.refl prior.inside) edge active
    exact .step (ih fun _ left right => between _ left (right.compose link))
      edge (between _ (.step prior edge active) (.refl active))

variable [DecidableEq α]

theorem component (mirror : Transposed world g h)
    (ranked : Ranked world g h (a :: order))
    (inside : u ⊆ world) (unprocessed : u ⊆ (a :: order).toFinset)
    (closed : Saturated g world u) (live : a ∈ u) :
    b ∈ visited h u [a] ↔ Strong g world a b := by
  rw [reached_iff]
  constructor
  · intro reverse
    cases ranked with
    | cons first _ =>
      exact ⟨first _ (reverse.lift unprocessed fun _ k m => .root k (unprocessed m)),
        (reverse.lift inside fun _ k m => .root k (inside m)).opposite mirror.flip⟩
  · intro together
    apply (together.2.opposite mirror).restrictTo
    intro x left right
    exact closed _ live _ ⟨together.1.compose (right.opposite mirror.flip), left.opposite mirror.flip⟩

theorem Saturated.retire (closed : Saturated g world u)
    (block : ∀ x, x ∈ v ↔ Strong g world a x) :
    Saturated g world (u \ v) := by
  intro x here y conn
  obtain ⟨remain, unvisited⟩ := Finset.mem_sdiff.mp here
  refine Finset.mem_sdiff.mpr ⟨closed x remain y conn, fun old => unvisited ?_⟩
  exact (block _).mpr (((block _).mp old).trans conn.symm)

/-- Each pass over a new source starts with the keys still available.
Skipping an already assigned name inspects no adjacency list. -/
def split (h : α → List α) (u : Finset α) : List α → List (List α)
  | [] => []
  | x :: rest =>
    if x ∈ u then
      let block := visited h u [x]
      block :: split h (u \ block.toFinset) rest
    else split h u rest

structure Partition (g : α → List α) (world u : Finset α) (groups : List (List α)) : Prop where
  once : groups.flatten.Nodup
  cover : ∀ z, z ∈ groups.flatten ↔ z ∈ u
  classes : ∀ block ∈ groups, block ≠ [] ∧
    ∀ x ∈ block, ∀ y, y ∈ block ↔ Strong g world x y

theorem split_exact (mirror : Transposed world g h)
    (ranked : Ranked world g h order)
    (inside : u ⊆ world) (unprocessed : u ⊆ order.toFinset)
    (closed : Saturated g world u) :
    Partition g world u (split h u order) := by
  induction ranked generalizing u with
  | nil =>
    have : u = ∅ := by simpa using unprocessed
    subst u
    exact ⟨by simp [split], by simp [split], by simp [split]⟩
  | @cons x rest first later ih =>
    rw [split]
    split
    · next present =>
      let block := visited h u [x]
      let left := u \ block.toFinset
      have agree : ∀ y, y ∈ block ↔ Strong g world x y :=
        fun _ => component mirror (.cons first later) inside unprocessed closed present
      have head : x ∈ block := (agree x).mpr (.refl (inside present))
      have right : left ⊆ rest.toFinset := by
        intro y available
        obtain ⟨prior, fresh⟩ := Finset.mem_sdiff.mp available
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp
          (unprocessed prior))).resolve_left fun eq => fresh (List.mem_toFinset.mpr (eq ▸ head)))
      have tail := ih (Finset.sdiff_subset.trans inside) right
        (closed.retire (a := x) (fun y => List.mem_toFinset.trans (agree y)))
      change Partition g world u (block :: split h left rest)
      constructor
      · rw [List.flatten_cons]
        refine List.nodup_append.mpr ⟨(exact_reads _ _ _).2.1, tail.once, ?_⟩
        intro a ha b hb eq
        subst b
        exact (Finset.mem_sdiff.mp ((tail.cover _).mp hb)).2 (List.mem_toFinset.mpr ha)
      · intro y
        rw [List.flatten_cons, List.mem_append, tail.cover]
        by_cases hit : y ∈ block
        · exact iff_of_true (.inl hit) (reached_iff.mp hit).inside
        · simp [hit]
      · intro group member
        rcases List.mem_cons.mp member with rfl | other
        · refine ⟨List.ne_nil_of_mem head, ?_⟩
          intro a ha b
          have ea := (agree a).mp ha
          rw [agree]
          exact ⟨fun p => ea.symm.trans p, fun p => ea.trans p⟩
        · exact tail.classes group other
    · next miss =>
      apply ih inside _ closed
      intro y hy
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp
        (unprocessed hy))).resolve_left fun eq => miss (eq ▸ hy))

def groups (g h : α → List α) (u : Finset α) (roots : List α) :=
  let order := finish g u roots
  split h order.toFinset order

theorem groups_exact (mirror : Transposed world g h) (roots : List α) :
    Partition g world (visited g world roots).toFinset (groups g h world roots) := by
  have reached : (visited g world roots).toFinset = (finish g world roots).toFinset := by
    ext x
    simp [reached_iff, finished]
  rw [reached]
  refine split_exact mirror (finish_ranked mirror world roots (Finset.Subset.refl _))
    (fun _ m => (finished.mp (List.mem_toFinset.mp m)).inside) (Finset.Subset.refl _) ?_
  intro x here y together
  have atX := finished.mp (List.mem_toFinset.mp here)
  exact List.mem_toFinset.mpr (finished.mpr (together.1.lift (fun _ h => h)
    fun _ m _ => (List.mem_singleton.mp m).symm ▸ atX))

end Mettapedia.Machines.DependencyWalk
