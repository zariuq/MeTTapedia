module

public import Mettapedia.Machines.RememberedImages
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup

/-!
# Cost of comparing a shared binding graph

Count a stack removal as one visit. A hit is a visit with no expansion.
The reachable graph is a graph of contextual pairs, including the
directions of both placements. Repeated child occurrences remain edges.
The table may start remembering only after a branch is first reached.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {V T L State : Type}

namespace History

/-- Full retention from the first split. Prior to the split the table
can be inactive. A table active from the beginning also qualifies. -/
structure Retention (h : History V State) where
  active : State → Bool
  hit : ∀ {s p}, p ∈ h.entries s → (h.find s p).isSome
  retains : ∀ {s p}, p ∈ h.entries s → ∀ q next, p ∈ h.entries (h.record s q next)
  arms : ∀ s p next, active s ∨ 1 < next.length →
    active (h.record s p next) ∧ p ∈ h.entries (h.record s p next)

end History

namespace Machine
variable (M : Machine T V L) (h : History V State)
  {s : State} {p q : V × V} {tail work fresh xs : List (V × V)} {n : Nat}

/-- The linear prefix of a traversal, including its first branching point. -/
inductive Stem : State → V × V → Prop
  | start (p : V × V) : Stem h.start p
  | next {s : State} {p q : V × V} (before : Stem s p) (step : M.expand p.1 p.2 = some [q]) :
      Stem (h.record s p [q]) q

theorem Stem.higher {M : Machine T V L} {h : History V State} (line : M.Stem h s p) :
    ∀ q ∈ h.entries s, M.rank p < M.rank q := by
  induction line with
  | start => exact fun q old => (h.empty q old).elim
  | next before step ih =>
    intro old hit
    have lt := M.smaller step List.mem_cons_self
    rcases h.kept hit with rfl | heard
    · exact lt
    · exact lt.trans (ih old heard)

/-- No probe on the initial linear stretch can find the same pair,
even if the key identifies a pair with its reverse. -/
theorem linear_miss (sizes : ∀ a b, (a, b) ∈ h.hits → M.rank a = M.rank b)
    (line : M.Stem h s p) : h.find s p = none := by
  cases found : h.find s p with
  | none => rfl
  | some older =>
    have lt := line.higher older (h.found found)
    exact (lt.ne (sizes older p ⟨s, found⟩).symm).elim

/-- The subgraph after taking the machine's positive shortcuts. -/
inductive Reached (initial : List (V × V)) : V × V → Prop
  | root {p : V × V} : p ∈ initial → Reached initial p
  | child {p q : V × V} {next : List (V × V)} : Reached initial p → M.expand p.1 p.2 = some next →
      q ∈ next → Reached initial q

/-- A successful traversal, annotated by the pairs actually expanded
and the total number of visits, including hits. -/
inductive Cost : State → List (V × V) → List (V × V) → Nat → Prop
  | empty (s : State) : Cost s [] [] 0
  | hit {s : State} {p old : V × V} {tail xs : List (V × V)} {n : Nat} :
      h.find s p = some old → Cost (h.record s p []) tail xs n →
      Cost s (p :: tail) xs (n + 1)
  | visit {s : State} {p : V × V} {tail fresh xs : List (V × V)} {n : Nat} :
      h.find s p = none → M.expand p.1 p.2 = some fresh →
      Cost (h.record s p fresh) (fresh ++ tail) xs n →
      Cost s (p :: tail) (p :: xs) (n + 1)

theorem measured {space fuel : Nat} (ok : M.walk h space fuel s work = true) :
    ∃ xs n, M.Cost h s work xs n ∧ n ≤ fuel := by
  induction fuel generalizing work s with
  | zero =>
    cases work with
    | nil => exact ⟨[], 0, .empty s, le_rfl⟩
    | cons => contradiction
  | succ fuel ih =>
    cases work with
    | nil => exact ⟨[], 0, .empty s, Nat.zero_le _⟩
    | cons p tail =>
      rw [walk, schedule] at ok
      cases query : h.find s p with
      | some old =>
        simp only [query, List.nil_append] at ok
        split at ok
        · obtain ⟨xs, n, rec, enough⟩ := ih ok
          exact ⟨xs, n + 1, .hit query rec, Nat.succ_le_succ enough⟩
        · contradiction
      | none =>
        simp only [query] at ok
        cases step : M.expand p.1 p.2 with
        | none => simp [step] at ok
        | some next =>
          simp only [step] at ok
          split at ok
          · obtain ⟨xs, n, rec, enough⟩ := ih ok
            exact ⟨p :: xs, n + 1, .visit query step rec, Nat.succ_le_succ enough⟩
          · contradiction

def edges (p : V × V) : Nat := ((M.expand p.1 p.2).getD []).length

/-- Withholding a comparison from the table is harmless if every
remaining obligation is smaller than the withheld one. -/
def Accounted (s : State) (work : List (V × V)) (p : V × V) : Prop :=
  p ∈ h.entries s ∨ ∀ q ∈ work, M.rank q < M.rank p

namespace Cost

variable {M : Machine T V L} {h : History V State}

theorem visits (run : M.Cost h s work xs n) :
    n = work.length + (xs.map M.edges).sum := by
  induction run with
  | empty => rfl
  | hit _ _ ih => rw [ih, List.length_cons]; omega
  | @visit _ p _ children _ _ _ step _ ih =>
    have count : M.edges p = children.length := by rw [edges, step, Option.getD_some]
    rw [ih, List.length_append, List.length_cons, List.map_cons, List.sum_cons, count]
    omega

theorem within {initial : List (V × V)} (run : M.Cost h s work xs n)
    (reachable : ∀ p ∈ work, M.Reached initial p) :
    ∀ p ∈ xs, M.Reached initial p := by
  induction run with
  | empty => simp
  | hit _ _ ih => exact ih fun p hit => reachable p (List.mem_cons_of_mem _ hit)
  | visit _ step _ ih =>
    have head := reachable _ List.mem_cons_self
    intro x hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact head
    apply ih _ x old
    intro q found
    rcases List.mem_append.mp found with left | right
    · exact .child head step left
    · exact reachable q (List.mem_cons_of_mem _ right)

theorem covers (exactHit : ∀ a b, (a, b) ∈ h.hits → a = b) (run : M.Cost h s work xs n) :
    (∀ p ∈ work, p ∈ h.entries s ∨ p ∈ xs) ∧
    (∀ p ∈ xs, ∀ next, M.expand p.1 p.2 = some next →
      ∀ q ∈ next, q ∈ h.entries s ∨ q ∈ xs) := by
  induction run with
  | empty => simp
  | @hit s p old tail xs n query _ ih =>
    have prev : p ∈ h.entries s := exactHit old p ⟨s, query⟩ ▸ h.found query
    have back : ∀ q, q ∈ h.entries (h.record s p []) ∨ q ∈ xs → q ∈ h.entries s ∨ q ∈ xs := by
      rintro q (stored | later)
      · rcases h.kept stored with rfl | older
        · exact Or.inl prev
        · exact Or.inl older
      · exact Or.inr later
    constructor
    · intro q member
      rcases List.mem_cons.mp member with rfl | other
      · exact Or.inl prev
      · exact back q (ih.1 q other)
    · exact fun a ha next step b hb => back b (ih.2 a ha next step b hb)
  | @visit s p tail fresh xs n _ step _ ih =>
    have back : ∀ q, q ∈ h.entries (h.record s p fresh) ∨ q ∈ xs →
        q ∈ h.entries s ∨ q ∈ p :: xs := by
      rintro q (stored | later)
      · rcases h.kept stored with rfl | older
        · exact Or.inr List.mem_cons_self
        · exact Or.inl older
      · exact Or.inr (List.mem_cons_of_mem _ later)
    constructor
    · intro q member
      rcases List.mem_cons.mp member with rfl | other
      · exact Or.inr List.mem_cons_self
      · exact back q (ih.1 q (List.mem_append_right _ other))
    · intro x member next children q hit
      rcases List.mem_cons.mp member with rfl | later
      · cases step.symm.trans children
        exact back q (ih.1 q (List.mem_append_left _ hit))
      · exact back q (ih.2 x later next children q hit)

theorem visited_iff (exactHit : ∀ a b, (a, b) ∈ h.hits → a = b)
    (run : M.Cost h h.start work xs n) (p : V × V) :
    p ∈ xs ↔ M.Reached work p := by
  refine ⟨run.within (fun _ mem => .root mem) p, fun reached => ?_⟩
  have found := run.covers exactHit
  induction reached with
  | root mem => exact (found.1 _ mem).resolve_left (h.empty _)
  | child _ step hit ih => exact (found.2 _ ih _ step _ hit).resolve_left (h.empty _)

end Cost

end Machine

end Mettapedia.Machines.ImageAgreement
