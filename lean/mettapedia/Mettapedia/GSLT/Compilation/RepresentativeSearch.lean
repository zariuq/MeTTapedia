module

public import Mettapedia.GSLT.Core.GSLT
public import Mettapedia.GSLT.LanguageDef.CanonicalSection
public import Mettapedia.GSLT.LanguageDef.TierLattice

/-! # Searching raw representatives or normalized successors

A canonical section chooses one term per equation class. The GSLT response
laws permit successors of a different representative to be lifted back to
the given start. A search can keep class-internal edges (counting them as
moves), or erase them (preserving eventual class reachability).
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.RepresentativeSearch

open LanguageDef (ComputableSetoidSection)

variable {S : GSLT} [DecidableEq S.Term]

inductive Policy where
  | raw | canonical | changesOnly
  deriving DecidableEq

def successors (policy : Policy) (section_ : ComputableSetoidSection S.Term S.equations)
    (next : S.Term → List S.Term) (state : S.Term) : List S.Term :=
  match policy with
  | .raw => next state
  | .canonical => ((next (section_.normalize state)).map section_.normalize).eraseDups
  | .changesOnly => ((next (section_.normalize state)).map section_.normalize).eraseDups.filter
      (fun result => result != section_.normalize state)

variable (c : ComputableSetoidSection S.Term S.equations) (next : S.Term → List S.Term)
/-- A finite list may cover a class with infinitely many representatives.
Soundness is required for each candidate, coverage once per successor class. -/
structure CoversClasses : Prop where
  sound : ∀ x y, y ∈ next x → S.Step x y
  covers : ∀ x y, S.Step x y → ∃ v ∈ next x, c.normalize v = c.normalize y

omit [DecidableEq S.Term] in
theorem coversClasses_of_exact (exactNext : ∀ x y, y ∈ next x ↔ S.Step x y) :
    CoversClasses c next where
  sound x y := (exactNext x y).mp
  covers x y step := ⟨y, (exactNext x y).mpr step, rfl⟩

variable (cover : CoversClasses c next)

include cover in
theorem mem_canonical (s t : S.Term) :
    t ∈ successors .canonical c next s ↔ ∃ u, S.Step s u ∧ c.normalize u = t := by
  simp only [successors, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨v, found, rfl⟩
    obtain ⟨u, step, eq⟩ := S.rewrites_resp_left (c.equivalent s) (cover.sound _ _ found)
    exact ⟨u, step, c.complete (S.equations.iseqv.symm eq)⟩
  · rintro ⟨u, step, rfl⟩
    obtain ⟨v, moved, eq⟩ := S.rewrites_resp_left (S.equations.iseqv.symm (c.equivalent s)) step
    obtain ⟨w, listed, same⟩ := cover.covers _ _ moved
    exact ⟨w, listed, same.trans (c.complete (S.equations.iseqv.symm eq))⟩

theorem mem_changesOnly (s t : S.Term) :
    t ∈ successors .changesOnly c next s ↔
      t ∈ successors .canonical c next s ∧ t ≠ c.normalize s := by
  simp [successors]

include cover in
/-- Either choice of class-edge counting preserves finite paths from a
normalized start, observed at a normalized endpoint. -/
theorem class_path_iff (s t : S.Term) :
    Relation.ReflTransGen (fun x y => y ∈ successors .changesOnly c next x) (c.normalize s) (c.normalize t) ↔
      ∃ u, Relation.ReflTransGen S.Step s u ∧ c.normalize u = c.normalize t := by
  constructor
  · intro path
    generalize c.normalize t = endpoint at path ⊢
    induction path with
    | refl => exact ⟨s, .refl, rfl⟩
    | tail _ edge ih =>
      obtain ⟨u, previous, rfl⟩ := ih
      have canonical := ((mem_changesOnly c next _ _).mp edge).1
      change _ ∈ ((next (c.normalize (c.normalize u))).map c.normalize).eraseDups at canonical
      rw [c.normalize_idempotent] at canonical
      obtain ⟨v, move, result⟩ := (mem_canonical c next cover u _).mp canonical
      exact ⟨v, previous.tail move, result⟩
  · rintro ⟨u, path, sameEnd⟩
    rw [← sameEnd]
    clear sameEnd
    induction path with
    | refl => exact .refl
    | @tail x y _ edge ih =>
      by_cases same : c.normalize y = c.normalize x
      · simpa only [same] using ih
      · apply ih.tail
        apply (mem_changesOnly c next _ _).mpr
        refine ⟨?_, by simpa only [c.normalize_idempotent] using same⟩
        change _ ∈ ((next (c.normalize (c.normalize x))).map c.normalize).eraseDups
        rw [c.normalize_idempotent]
        exact (mem_canonical c next cover x _).mpr ⟨y, edge, rfl⟩

include cover in
/-- A class-internal edge is counted by one policy and omitted by the other. -/
theorem internal_edge (s t : S.Term) (step : S.Step s t) (equivalent : S.Equiv s t) :
    c.normalize t ∈ successors .canonical c next s ∧
      c.normalize t ∉ successors .changesOnly c next s := by
  refine ⟨(mem_canonical c next cover s _).mpr ⟨t, step, rfl⟩, ?_⟩
  intro member
  exact ((mem_changesOnly c next _ _).mp member).2 (c.complete (S.equations.iseqv.symm equivalent))

/-- The frontier at an exact number of moves. Several paths may have
one endpoint; the returned list records that endpoint once. -/
def atDepth (policy : Policy) (depth : Nat) (s : S.Term) : List S.Term :=
  match depth with
  | 0 => [s]
  | n+1 => ((successors policy c next s).flatMap (atDepth policy n)).eraseDups
termination_by depth

theorem mem_atDepth_raw (raw : ∀ x y, y ∈ next x ↔ S.Step x y) (n : Nat) (s t : S.Term) :
    t ∈ atDepth c next .raw n s ↔ LanguageDef.TierLattice.StepsIn S n s t := by
  induction n generalizing s t with
  | zero =>
    simp only [atDepth, List.mem_singleton]
    constructor
    · rintro rfl; exact .zero _
    · intro path; cases path; rfl
  | succ n ih =>
    simp only [atDepth, successors, List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro ⟨u, first, rest⟩
      exact .succ ((raw s u).mp first) ((ih u t).mp rest)
    · intro path
      cases path with
      | @succ _ _ u _ edge tail => exact ⟨u, (raw _ _).mpr edge, (ih _ _).mpr tail⟩

include cover in
theorem mem_atDepth_canonical (n : Nat) (s endPoint : S.Term) :
    endPoint ∈ atDepth c next .canonical n (c.normalize s) ↔
      ∃ t, LanguageDef.TierLattice.StepsIn S n s t ∧ c.normalize t = endPoint := by
  induction n generalizing s endPoint with
  | zero =>
    simp only [atDepth, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨s, .zero _, rfl⟩
    · rintro ⟨t, path, h⟩
      cases path
      exact h.symm
  | succ n ih =>
    simp only [atDepth, List.mem_eraseDups, List.mem_flatMap]
    have bridge (mid : S.Term) :
        mid ∈ successors .canonical c next (c.normalize s) ↔ ∃ u, S.Step s u ∧ c.normalize u = mid := by
      simpa only [successors, c.normalize_idempotent] using mem_canonical c next cover s mid
    constructor
    · rintro ⟨mid, first, rest⟩
      obtain ⟨u, step, rfl⟩ := (bridge mid).mp first
      obtain ⟨v, tail, last⟩ := (ih u endPoint).mp rest
      exact ⟨v, .succ step tail, last⟩
    · rintro ⟨v, path, last⟩
      cases path with
      | @succ _ _ u _ edge tail =>
        exact ⟨c.normalize u, (bridge _).mpr ⟨u, edge, rfl⟩, (ih _ _).mpr ⟨v, tail, last⟩⟩

section Examples

/-- The Boolean is observable, the natural number is an arbitrary spelling.
A step activates the Boolean. An active state may continue firing. -/
private abbrev activation : GSLT where
  Term := Bool × Nat
  equations := ⟨fun x y => x.1 = y.1, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  rewrites _ y := y.1 = true
  rewrites_resp_left := fun {_ _ y} _ step => ⟨y, step, rfl⟩
  rewrites_resp_right := fun step eq => Eq.trans (Eq.symm eq) step

private noncomputable def representative : ComputableSetoidSection activation.Term activation.equations where
  normalize s := (s.1, 0)
  equivalent _ := rfl
  complete eq := congrArg (fun b : Bool => (b, 0)) eq

private noncomputable def available (_ : activation.Term) : List activation.Term := [(true, 0)]

private theorem covers_activation : CoversClasses representative available where
  sound _ y member := by
    obtain rfl := List.mem_singleton.mp member
    rfl
  covers _ y step := ⟨(true, 0), .head _, congrArg (fun b : Bool => (b, 0)) (Eq.symm step)⟩

example : (true, 0) ∈ successors .changesOnly representative available (false, 27) := by decide
example : successors .canonical representative available (true, 27) = [(true, 0)] ∧
    successors .changesOnly representative available (true, 27) = [] := by decide

/-- Every spelling in the active class is a legitimate raw successor. The
one-element class enumerator covers them all while omitting raw endpoints. -/
example (n : Nat) : activation.Step (false, 0) (true, n+1) ∧
    (true, n+1) ∉ available (false, 0) ∧ CoversClasses representative available := by
  refine ⟨rfl, ?_, covers_activation⟩
  intro member
  have same := congrArg (Prod.snd (α := Bool) (β := Nat)) (List.mem_singleton.mp member)
  exact Nat.succ_ne_zero n same

end Examples

end Mettapedia.GSLT.Compilation.RepresentativeSearch
