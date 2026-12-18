module

public import Mettapedia.GSLT.Control.ResumableSearch.Cursor
public import Mettapedia.GSLT.Control.ApproximatingSearch

/-!
# Every finite path of a step relation with evidence

A step `Step x e y` carries its evidence `e`. A listing of steps at each level of work is
sound at every level and eventually complete (`Enumerates`). The walks of at most `n` steps
along the steps listed at level `n` present every finite path with all its evidence
(`pathsTo`). A final relation, such as an equation between the last term and the target, is
listed the same way. Two paths with the same ends are different witnesses as soon as one
intermediate term or one piece of evidence differs. A path exists exactly when the endpoints
are related by the reflexive transitive closure of the step followed by the final relation
(`pathsTo_exists_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch

open Control.FairOccurrenceEnumeration (Enumerates)

universe u v

variable {X : Type u} {E : Type v}

/-- A walk: its steps in order, each with its evidence and the term it reaches. -/
def Walk (Step : X → E → X → Prop) : X → List (E × X) → X → Prop
  | x, [], z => x = z
  | x, (e, y) :: rest, z => Step x e y ∧ Walk Step y rest z

/-- The last term of a walk. -/
def finish : X → List (E × X) → X
  | x, [] => x
  | _, (_, y) :: rest => finish y rest

/-- The walks with at most `k` steps listed at level `n`. -/
def walks (next : Nat → X → List (E × X)) (n : Nat) : Nat → X → List (List (E × X))
  | 0, _ => [[]]
  | k + 1, x => [] :: (next n x).flatMap fun step => (walks next n k step.2).map (step :: ·)

/-- Every step of a walk is listed at level `n`. -/
inductive Listed (next : Nat → X → List (E × X)) (n : Nat) : X → List (E × X) → Prop
  | nil (x : X) : Listed next n x []
  | cons {x : X} {e : E} {y : X} {rest : List (E × X)} :
      (e, y) ∈ next n x → Listed next n y rest → Listed next n x ((e, y) :: rest)

variable {Step : X → E → X → Prop}

theorem walk_finish : ∀ {x : X} {path : List (E × X)} {z : X}, Walk Step x path z → finish x path = z
  | _, [], _, same => same
  | _, (_, y) :: tail, z, ⟨_, rest⟩ => show finish y tail = z from walk_finish rest

/-- A path exists exactly for the reflexive transitive closure of the step. -/
theorem walk_iff {x z : X} :
    (∃ path, Walk Step x path z) ↔ Relation.ReflTransGen (fun a b => ∃ e, Step a e b) x z := by
  constructor
  · rintro ⟨path, walk⟩
    induction path generalizing x with
    | nil => exact walk ▸ .refl
    | cons step rest ih =>
        obtain ⟨e, y⟩ := step
        exact .head ⟨e, walk.1⟩ (ih walk.2)
  · intro related
    induction related using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head first _ ih =>
        obtain ⟨e, step⟩ := first
        obtain ⟨rest, walk⟩ := ih
        exact ⟨(e, _) :: rest, step, walk⟩

variable {next : Nat → X → List (E × X)}

/-- Every listed walk is a walk, under a sound listing. -/
theorem walks_sound (sound : ∀ n x e y, (e, y) ∈ next n x → Step x e y) (n : Nat) :
    ∀ (k : Nat) (x : X) (path : List (E × X)), path ∈ walks next n k x → Walk Step x path (finish x path)
  | 0, x, path, member => by
      simp only [walks, List.mem_singleton] at member
      subst member
      rfl
  | k + 1, x, path, member => by
      simp only [walks, List.mem_cons, List.mem_flatMap, List.mem_map] at member
      rcases member with rfl | ⟨⟨e, y⟩, listed, rest, inside, rfl⟩
      · rfl
      · exact ⟨sound n x e y listed, walks_sound sound n k y rest inside⟩

/-- A walk whose steps are listed at level `n` is among the walks of every length bound at
least its length. -/
theorem walks_complete {n : Nat} {x : X} {path : List (E × X)} (listed : Listed next n x path) :
    ∀ {k : Nat}, path.length ≤ k → path ∈ walks next n k x := by
  induction listed with
  | nil x =>
      intro k _
      cases k <;> simp [walks]
  | @cons x e y rest member _ ih =>
      intro k short
      cases k with
      | zero => simp at short
      | succ k =>
          simp only [walks, List.mem_cons, List.mem_flatMap, List.mem_map]
          exact .inr ⟨(e, y), member, rest, ih (by simpa using short), rfl⟩

/-- Under an eventually complete listing, every walk is listed at every large level. -/
theorem eventually_listed (listing : ∀ x, Enumerates (fun n => next n x) (fun s => Step x s.1 s.2)) :
    ∀ {x : X} {path : List (E × X)} {z : X}, Walk Step x path z → ∃ N, ∀ n ≥ N, Listed next n x path
  | x, [], _, _ => ⟨0, fun _ _ => .nil x⟩
  | x, (e, y) :: rest, _, ⟨step, walk⟩ => by
      obtain ⟨m, first⟩ := (listing x).complete (e, y) step
      obtain ⟨N, later⟩ := eventually_listed listing walk
      exact ⟨max m N, fun n le => .cons (first n (le_of_max_le_left le)) (later n (le_of_max_le_right le))⟩

/-- **Every finite path to a target**: walks listed at level `n`, closed by a final relation
listed at level `n`. A description is the unit; the work is the level. -/
def pathsTo [DecidableEq X] (listing : ∀ x, Enumerates (fun n => next n x) (fun s => Step x s.1 s.2))
    {Final : X → X → Prop} (final : Nat → X → List X) (closing : ∀ x, Enumerates (fun n => final n x) (Final x))
    (a b : X) :
    Presentation Unit (List (E × X)) (fun path => Walk Step a path (finish a path) ∧ Final (finish a path) b) where
  offer _ n := (walks next n n a).filter fun path => decide (b ∈ final n (finish a path))
  sound := by
    intro _ n path member
    obtain ⟨inside, last⟩ := List.mem_filter.mp member
    exact ⟨walks_sound (fun n x e y h => (listing x).sound n (e, y) h) n n a path inside,
      (closing _).sound n b (of_decide_eq_true last)⟩
  complete := by
    rintro path ⟨walk, last⟩
    obtain ⟨N, listed⟩ := eventually_listed listing walk
    obtain ⟨M, closed⟩ := (closing _).complete b last
    let n := max (max N M) path.length
    refine ⟨(), n, List.mem_filter.mpr ⟨walks_complete (listed n ?_) (by omega), ?_⟩⟩
    · omega
    · exact decide_eq_true (closed n (by omega))

/-- A path to the target exists exactly when the target is related to a reachable term. -/
theorem pathsTo_exists_iff {Final : X → X → Prop} (a b : X) :
    (∃ path, Walk Step a path (finish a path) ∧ Final (finish a path) b) ↔
      ∃ c, Relation.ReflTransGen (fun x y => ∃ e, Step x e y) a c ∧ Final c b := by
  constructor
  · rintro ⟨path, walk, last⟩
    exact ⟨_, walk_iff.mp ⟨path, walk⟩, last⟩
  · rintro ⟨c, related, last⟩
    obtain ⟨path, walk⟩ := (walk_iff (Step := Step)).mpr related
    refine ⟨path, ?_⟩
    rw [walk_finish walk]
    exact ⟨walk, last⟩

#print axioms walk_iff
#print axioms walks_sound
#print axioms walks_complete
#print axioms eventually_listed
#print axioms pathsTo_exists_iff

end Mettapedia.GSLT.Control.ResumableSearch
