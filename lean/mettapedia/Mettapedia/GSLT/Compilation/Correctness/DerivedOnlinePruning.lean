module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineResponses

/-!
# Which tables can be served without lookahead?

Delete each pair unable to meet an input challenge using a remaining
pair. After at most one round per entry, the greatest closed relation
remains. A separate empty-prefix test decides the original problem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable {R S U : RelationAt A B}

theorem Ready.enlarge {xs ys} (h : Ready R S f xs ys)
    (wide : ∀ a b, S a b → U a b) : Ready R U f xs ys := by
  intro e need
  obtain ⟨b,x,y,r,left,right⟩ := h e need
  exact ⟨b,x,y,wide x y r,left,right⟩

variable (f : State A → State B) (t : Table A B)

/-- Challenges always come from the original table. Restricting them
to the surviving entries would silently change the requested domain. -/
def prune (w : Table A B) : Table A B :=
  w.filter fun z => ready t w f (word z.1.block.val) (word z.2.block.val)

def rounds : ℕ → Table A B
  | 0 => t
  | n+1 => prune f t (rounds n)

def survivors := rounds f t t.length

theorem kept (w : Table A B) (p : History A) (q : History B) :
    (p,q) ∈ prune f t w ↔
      (p,q) ∈ w ∧ Ready (allows t) (allows w) f (word p.block.val) (word q.block.val) := by
  rw [prune,List.mem_filter]
  exact and_congr_right (fun _ => ready_iff ..)

theorem sub (n : ℕ) : rounds f t n ⊆ t := by
  induction n with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rintro ⟨p,q⟩ mem
    exact ih ((kept ..).mp mem).1

theorem contains (n : ℕ) (h : Closed (allows t) S f) :
    ∀ p q, S p q → (p,q) ∈ rounds f t n := by
  induction n with
  | zero => exact h.allowed
  | succ n ih =>
    intro p q good
    exact (kept f t _ _ _).mpr ⟨ih _ _ good,(h.forward p q good).enlarge ih⟩

theorem stationary_or_short (n : ℕ) :
    rounds f t (n+1) = rounds f t n ∨ (rounds f t n).length + n ≤ t.length := by
  induction n with
  | zero => exact Or.inr le_rfl
  | succ n ih =>
    have step : List.Sublist (rounds f t (n+1)) (rounds f t n) := List.filter_sublist
    by_cases same : rounds f t (n+1) = rounds f t n
    · exact Or.inl (congrArg (prune f t) same)
    have len : (rounds f t (n+1)).length < (rounds f t n).length := by
      exact lt_of_le_of_ne step.length_le (fun eq => same (step.eq_of_length eq))
    have less := ih.resolve_left same
    exact Or.inr (by omega)

theorem fixed : prune f t (survivors f t) = survivors f t := by
  rcases stationary_or_short f t t.length with stop|short
  · exact stop
  have empty : survivors f t = [] := by
    unfold survivors
    exact List.length_eq_zero_iff.mp (by omega)
  rw [empty]
  rfl

theorem closed : Closed (allows t) (allows (survivors f t)) f where
  allowed _ _ ok := sub f t t.length ok
  forward p q ok := by
    have mem : (p,q) ∈ prune f t (survivors f t) := by rw [fixed];exact ok
    exact ((kept ..).mp mem).2

theorem greatest (h : Closed (allows t) S f) :
    ∀ p q, S p q → allows (survivors f t) p q :=
  contains f t t.length h

def decideTable : Bool := ready t (survivors f t) f [] []

theorem decision :
    decideTable f t = true ↔ ∃ u : Controller A B f, Selects (allows t) u := by
  rw [decideTable,ready_iff,closed_iff]
  constructor
  · exact fun h => ⟨_,closed f t,h⟩
  · rintro ⟨W,ok,start⟩
    exact start.enlarge (greatest f t ok)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
