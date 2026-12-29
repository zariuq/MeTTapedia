module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualRigidIndexKeys

/-!
# An early disagreement with a work allowance

A private solver visits the fields of a tuple in a fixed order. A field
may extend the tentative assignment or reject it. A negative decision
exposes none of those extensions. The caller charges the attempt itself
and observes the unused allowance of a successful solution. Exhaustion
is a separate result.

Two distinct rigid keys at the same path prevent a solution under every
assignment, also where that path passes under binders. Before bypassing
earlier fields we need enough work to reach the disagreement. The bound
depends on the preceding fields, irrespective of how much work a later
field might need.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.MeteredDisagreement

variable {State Key : Type}

inductive Result (State : Type)
  | solved (state : State) (left : Nat)
  | refused
  | exhausted
  deriving DecidableEq

/-- Each action in the admitted part is one visit. A general continuation
can spend further work or decline. -/
def visit (tail : State → Nat → Result State) :
    List (State → Option State) → State → Nat → Result State
  | [], s, n => tail s n
  | _ :: _, _, 0 => .exhausted
  | action :: rest, s, n+1 =>
    match action s with
    | none => .refused
    | some t => visit tail rest t n

theorem reaches (tail : State → Nat → Result State) (prior : List (State → Option State))
    {test : State → Option State} (apart : ∀ s, test s = none)
    (s : State) {n : Nat} (enough : prior.length < n) :
    visit tail (prior ++ [test]) s n = .refused := by
  induction prior generalizing n s with
  | nil =>
    cases n with
    | zero => cases enough
    | succ n => simp [visit,apart]
  | cons a rest ih =>
    cases n with
    | zero => cases enough
    | succ n =>
      cases h : a s with
      | none => simp [visit,h]
      | some t => simpa [visit,h] using ih t (Nat.lt_of_succ_lt_succ enough)

def disagree [DecidableEq Key] : Option Key → Option Key → Bool
  | some a, some b => decide (a ≠ b)
  | _, _ => false

def probe [DecidableEq Key] (left right : Option Key) (tail : State → Nat → Result State)
    (prior : List (State → Option State)) (test : State → Option State)
    (s : State) (n : Nat) : Result State :=
  if prior.length < n ∧ disagree left right then .refused
  else visit tail (prior ++ [test]) s n

theorem probe_exact [DecidableEq Key] (left right : Option Key)
    (tail : State → Nat → Result State) (prior : List (State → Option State))
    (test : State → Option State) (s : State) (n : Nat)
    (sound : ∀ u v, test u = some v → ∀ k k', left = some k → right = some k' → k = k') :
    probe left right tail prior test s n = visit tail (prior ++ [test]) s n := by
  unfold probe
  split
  · rename_i h
    refine (reaches tail prior ?_ s h.1).symm
    intro u
    cases hit : test u with
    | none => rfl
    | some v =>
      have conflict := h.2
      cases l : left <;> cases r : right <;> simp [disagree,l,r] at conflict
      exact (conflict (sound u v hit _ _ l r)).elim
  · rfl

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualRigidIndexKeys

/-- Two contextual expressions may refer to different collections of
unknowns. Neither substitution may change the observed operator. -/
theorem contextual [DecidableEq Key] {S : Signature} {X Y Z : Type}
    {x : X → MetaArity S} {y : Y → MetaArity S} (z : Z → MetaArity S)
    {Γ : Ctx S} {sort : S.Srt}
    (read : ∀ {i}, S.Op i → Key) (path : List Nat)
    (left : Term (signature S x) Γ sort) (right : Term (signature S y) Γ sort)
    (tail : State → Nat → Result State) (prior : List (State → Option State))
    (test : State → Option State) (s : State) (n : Nat)
    (solution : ∀ u v, test u = some v → ∃ (ρ : Assignment x z) (σ : Assignment y z),
      instantiate ρ left = instantiate σ right) :
    probe (keyAt read left path) (keyAt read right path) tail prior test s n =
      visit tail (prior ++ [test]) s n := by
  apply probe_exact
  intro u v hit k k' l r
  obtain ⟨ρ,σ,equal⟩ := solution u v hit
  have observed := keyAt_instantiates read ρ left path k l
  rw [equal] at observed
  exact Option.some.inj (observed.symm.trans (keyAt_instantiates read σ right path k' r))

/-- The same test applies to a stored conditional row. The private
unknowns of that row can have additional equations of their own. -/
theorem stored [DecidableEq Key] {S : Signature} {X Y Z : Type}
    [DecidableEq X] [DecidableEq Y] (x : X → MetaArity S) (y : Y → MetaArity S)
    {z : Z → MetaArity S} {Γ : Ctx S} {sort : S.Srt}
    (read : ∀ {i}, S.Op i → Key) (path : List Nat)
    (pattern : Term (signature S z) Γ sort)
    (row : ContextualConditionalRows.Row x y Γ sort)
    (tail : State → Nat → Result State) (prior : List (State → Option State))
    (test : State → Option State) (s : State) (n : Nat)
    (solution : ∀ u v, test u = some v → ∃ candidate : Assignment y z,
      ContextualConditionalRows.Matches x y candidate pattern row) :
    probe (keyAt read pattern path)
      (keyAt read (ContextualStoredRowCompilation.compile x y row).value path)
      tail prior test s n = visit tail (prior ++ [test]) s n := by
  apply probe_exact
  intro u v hit k k' l r
  obtain ⟨candidate,matched⟩ := solution u v hit
  rcases compiled_match_survives read x y candidate pattern row path k l matched with no | same
  · rw [r] at no; cases no
  · exact Option.some.inj (same.symm.trans r)

/-- A visit to the tuple itself precedes the field visits. The two
cases differ by just one unit of allowance. -/
theorem low_budget :
    let tail := fun i n => Result.solved (i : Nat) n
    let before := [fun x => some (x+1), fun x => some (x+1)]
    let go := probe (some 0) (some 1) tail before (fun _ => none) 0
    go 2 = .exhausted ∧ go 3 = .refused := by decide

/-- With an unknown key the same visit can return a new assignment. -/
theorem unknown_head :
    probe (some 0) none (fun i n => Result.solved i n) [] (fun x => some (x+1)) 3 2 =
      .solved 4 1 := by decide

end Mettapedia.Machines.Cursor.MeteredDisagreement
