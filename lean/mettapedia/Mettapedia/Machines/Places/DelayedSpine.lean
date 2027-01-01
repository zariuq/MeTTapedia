module

public import Mettapedia.Machines.Places.IndexFormation

/-!
# Delaying the tail of a dependent application

Each input is checked at its own instantiated domain. The sequential
machine substitutes it through the whole remaining product, then
computes that sort. The delayed machine changes only its row. If
computation can intervene it resumes the sequential machine at the
current argument. Both return the same answer and state, including
an interruption in a later argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Delayed.BindingTrees

variable {N State : Type}

theorem scope_inst (d : Nat) (a : Tree N) :
    ∀ xs : Row N, scope (Term.Fields.instantiateAt d a xs) = scope xs
  | .nil => rfl
  | .cons n t xs => by
    rw [Term.Fields.instantiateAt, scope, scope, scope_inst d a xs]

/-- Replacing a variable in two spellings uses the very same term.
There is no assumption that indices can be rewritten as sort names. -/
theorem Same.inst {s t : Tree N} (eq : Same s t) (a : Tree N) (d : Nat) :
    Same (Term.instantiateAt d a s) (Term.instantiateAt d a t) := by
  induction eq using Same.rec
      (motive_2 := fun xs ys _ => ∀ k, Rows (Term.Fields.instantiateAt k a xs)
        (Term.Fields.instantiateAt k a ys)) generalizing d with
  | refl => exact .refl _
  | symm _ ih => exact (ih d).symm
  | trans _ _ left right => exact (left d).trans (right d)
  | name => exact .name _
  | under active _ children =>
    apply Same.under _ (children d)
    rwa [scope_inst]
  | nil => exact .nil
  | cons _ _ head tail =>
    rename_i k
    exact .cons (head _) (tail k)

namespace Spine

def pi (domain body : Tree N) : Tree N :=
  .node .pi (.cons 0 domain (.cons 1 body .nil))

def product (domains : List (Tree N)) (out : Tree N) :=
  Telescope.product Head.pi domains out

theorem fill_pi (ρ : List (Tree N)) (domain body : Tree N) :
    fill ρ 0 (pi domain body) = pi (fill ρ 0 domain) (fill ρ 1 body) := by
  unfold pi fill
  rw [substitute_node, substitute_fields_cons, substitute_fields_cons, Abstraction.under_add,
    Abstraction.under_add]
  rfl

theorem form_pi (a b : Tree N) : form (pi a b) = pi (form a) (form b) := rfl

theorem tail (x : Tree N) (ρ : List (Tree N)) (body : Tree N)
    (canDelay : quiet (x :: ρ) 0 body = true) (call : Apply N State) (state : State) :
    compute call 0 state (Term.instantiateAt 0 x (form (fill ρ 1 body))) =
      some (form (fill (x :: ρ) 0 body), state) := by
  have move := ((sound (fill ρ 1 body)).inst x 0).exact
  rw [← extend] at move
  have pure := (quiet_iff _ _ _).mp canDelay
  have noCall : hasCall (Term.instantiateAt 0 x (form (fill ρ 1 body))) = false := by
    rw [← form_calls, ← move, form_calls, pure]
  rw [(both_keys call 0 state _ noCall).1, ← move]

abbrev Ask (N State : Type) := Tree N → Tree N → State → Option State

variable (call : Apply N State) (ask : Ask N State)

/-- The input type has already been computed in this scope. -/
def sequential : List (Tree N) → Tree N → State → Option (Tree N × State)
  | [], t, s => some (t, s)
  | x :: xs, .node .pi (.cons 0 a (.cons 1 b .nil)), s => do
    let s' ← ask x a s
    let (t, u) ← compute call 0 s' (Term.instantiateAt 0 x b)
    sequential xs t u
  | _ :: _, _, _ => none

/-- A policy may decline any eligible step. It can account for storage
width, argument representation, freshness checks or remaining space. -/
abbrev Policy (N : Type) := List (Tree N) → Tree N → Tree N → Bool

def delayed (allow : Policy N) (out : Tree N) :
    List (Tree N) → List (Tree N) → List (Tree N) → State → Option (Tree N × State)
  | a :: ds, x :: xs, ρ, s =>
    if allow ρ x (product ds out) && quiet (x :: ρ) 0 (product ds out) then do
      let u ← ask x (form (fill ρ 0 a)) s
      delayed allow out ds xs (x :: ρ) u
    else sequential call ask (x :: xs) (form (fill ρ 0 (product (a :: ds) out))) s
  | ds, args, ρ, s => sequential call ask args (form (fill ρ 0 (product ds out))) s

theorem exact_result (allow : Policy N) (out : Tree N) (ds args ρ : List (Tree N)) (s : State) :
    delayed call ask allow out ds args ρ s =
      sequential call ask args (form (fill ρ 0 (product ds out))) s := by
  induction ds generalizing args ρ s with
  | nil => rfl
  | cons a ds ih =>
    cases args with
    | nil => rfl
    | cons x xs =>
      rw [delayed]
      split
      · rename_i guard
        have ready := ((Bool.and_eq_true _ _).mp guard).2
        rw [show product (a :: ds) out = pi a (product ds out) from rfl, fill_pi, form_pi]
        unfold pi
        rw [sequential]
        cases h : ask x (form (fill ρ 0 a)) s with
        | none => rfl
        | some s' =>
          simp [tail x ρ _ ready call s', ih]
      · rfl

end Spine

end Mettapedia.Machines.SortSpelling
