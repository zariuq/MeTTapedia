module

public import Mettapedia.Machines.Order.Spine

/-!
# Reading a position through an indexed chain of parents

A context, environment or list of frames supplies a parent edge at each
occupied position. A client wants one field at a specified distance. It
can use the same index as a comparison of spines. No comparison law is
needed here. Skipping n steps must reach exactly the nth ancestor, and
the client reads its payload with the original requested distance.

The index may end at any point, including before the first edge. Only
the skipped edges must survive a change of representation. All remaining
edges and the selected field are read in the current view.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ContextSeek

open Mettapedia.Machines.Order.Spine

universe u v w

variable {K : Type u} {A : Type v} {D : Type w} {m : Table K A}
  {view fresh : View K A} {x y : A} {k : K} {i j : Nat}

/-- Follow the parent relation, including failure beyond a finite chain. -/
def walk (v : View K A) : Nat → A → Option A
  | 0, a => some a
  | n+1, a => (v a).bind fun p => walk v n p.2

theorem walk_add (v : View K A) (i j : Nat) (x : A) :
    walk v (i+j) x = (walk v i x).bind (walk v j) := by
  induction i generalizing x with
  | zero => simp [walk]
  | succ i ih =>
    rw [Nat.succ_add, walk, walk]
    cases v x <;> simp [ih]

/-- A view only has to preserve the child. Payloads and even the key of
each individual frame may have changed since indexing. -/
def ParentsKept (v : View K A) (m : Table K A) : Prop :=
  ∀ ⦃a e⦄, m a = some e → (v a).map Prod.snd = some e.child

theorem parents (ok : Good view m) : ParentsKept view m := by
  intro a e hit
  rw [(ok hit).visible]
  rfl

theorem reaches (path : Trail m k i x y) (live : ParentsKept fresh m) :
    walk fresh i x = some y := by
  induction path with
  | stop => rfl
  | @step n a b e hit _ _ ih =>
    have child := live hit
    cases h : fresh a with
    | none => simp [h] at child
    | some row =>
      simp only [h, Option.map_some, Option.some.injEq] at child
      simpa only [walk, h, Option.bind_some, child] using ih

/-- A link's depth counts the edges after the first. -/
def height (m : Table K A) (x : A) : Nat :=
  ((m x).map fun e => e.depth + 1).getD 0

theorem cached (ok : Good view m) (live : ParentsKept fresh m) (le : i ≤ height m x) :
    descend m x i = walk fresh i x := by
  cases i with
  | zero => rw [descend, walk]
  | succ i =>
    cases h : m x with
    | none => simp [height, h] at le
    | some e =>
      obtain ⟨z, suffix⟩ := ok.available h (i := i) (by simpa [height, h] using le)
      have path := Trail.step h rfl suffix
      exact (path.descend_eq ok).trans (reaches path live).symm

/-- Limit indexed work independently of the size of the request. -/
def seek (v : View K A) (m : Table K A) (limit : Nat) (x : A) (i : Nat) : Option A :=
  let n := min (min limit i) (height m x)
  (descend m x n).bind (walk v (i - n))

theorem seek_eq (ok : Good view m) (live : ParentsKept fresh m) (limit i : Nat) (x : A) :
    seek fresh m limit x i = walk fresh i x := by
  let n := min (min limit i) (height m x)
  have size : n ≤ i := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hit := cached (x := x) (i := n) ok live (Nat.min_le_right _ _)
  change (descend m x n).bind (walk fresh (i - n)) = _
  rw [hit, ← walk_add, Nat.add_sub_of_le size]

/-- The selected field need not be the frame key. List indices start at
the most recent binder. Neither cells nor payloads need decidable equality. -/
inductive Presents (v : View K A) (field : A → Option D) : A → List D → Prop
  | nil {a : A} (empty : v a = none) (missing : field a = none) : Presents v field a []
  | cons {a b : A} {f : K} {d : D} {ds : List D}
      (next : v a = some (f,b)) (here : field a = some d) (rest : Presents v field b ds) :
      Presents v field a (d :: ds)

variable {field : A → Option D} {ds : List D}

theorem Presents.read (ctx : Presents view field x ds) (i : Nat) :
    (walk view i x).bind field = ds[i]? := by
  induction ctx generalizing i with
  | nil h miss => cases i <;> simp [walk, h, miss]
  | cons h val _ ih =>
    cases i with
    | zero => simpa [walk] using val
    | succ i => simpa [walk, h] using ih i

def lookup (v : View K A) (m : Table K A) (limit : Nat) (field : A → Option D)
    (x : A) (i : Nat) : Option D :=
  (seek v m limit x i).bind field

theorem Presents.lookup_eq (ctx : Presents fresh field x ds) (ok : Good view m)
    (live : ParentsKept fresh m) (limit i : Nat) :
    lookup fresh m limit field x i = ds[i]? := by
  rw [lookup, seek_eq ok live]
  exact ctx.read i

/-- An empty index amounts to ordinary lookup, including on an absent row. -/
theorem Presents.uncached (ctx : Presents view field x ds) (limit i : Nat) :
    lookup view (fun _ => none) limit field x i = ds[i]? :=
  ctx.lookup_eq (empty view) (parents (empty view)) limit i

section Controls

/-- Frame 1 originally pointed to 2. Later its tag changes, and its
unindexed continuation gains another frame. -/
def old : View Nat Nat := fun n => if n = 1 then some (7,2) else none
def entry : Table Nat Nat := Function.update (fun _ => none) 1
  (some (extend (fun _ => none) 7 2))

theorem built : Good old entry := (empty old).insert rfl rfl

def now : View Nat Nat
  | 1 => some (3,2)
  | 2 => some (4,3)
  | _ => none

theorem changed : ParentsKept now entry := by
  intro a e hit
  by_cases h : a = 1
  · subst a
    simp [entry] at hit
    subst e
    rfl
  · simp [entry, h] at hit

theorem partial_index : seek now entry 2 1 2 = some 3 ∧ seek now entry 4 1 3 = none := by
  rw [seek_eq built changed, seek_eq built changed]
  decide

/-- A recycled handle can have the same tag and a different parent.
The old shortcut must be invalidated in this case. -/
theorem stale :
    let moved : View Nat Nat := fun n => if n = 1 then some (7,9) else none
    seek moved entry 1 1 1 ≠ walk moved 1 1 := by
  dsimp only [seek]
  simp [height, entry, descend, walk, extend, Order.Spine.read]

end Controls

end Mettapedia.Machines.Places.ContextSeek
