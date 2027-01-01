module

public import Mettapedia.Machines.Places.IndexDispatch
public import Mettapedia.Machines.Places.DelayedSpine

/-!
# Dependent application with live domain decisions

The two optimizations are independent. An index can be checked at a
pending domain even when the tail will need computation. Conversely
a full check of the next argument does not force the rest of the
product. If delay ends after that check, resume at the next argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Spine

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees

variable {N : Type}

structure Service (N : Type) where
  context : List (Tree N)
  call : Apply N Nat
  test : Index.Test N
  /-- Index checking alone suffices at this occurrence. The arguments
  are its index and the number of inputs still to follow. -/
  simple : Nat → Nat → Bool
  /-- The full service handles obligations such as name freshness. -/
  full : Nat → Tree N → Tree N → Nat → Option (Bool × Nat)

namespace Service

variable (s : Service N)

def ask (later : Nat) (x expected : Tree N) (n : Nat) :=
  match x with
  | .idx i =>
    if s.simple i later then Index.ordinary s.call s.test s.context i expected n
    else s.full later x expected n
  | .node .. => s.full later x expected n

def pending (choose : Index.Choose s.test) (later : Nat) (x a : Tree N)
    (ρ : List (Tree N)) (n : Nat) :=
  match x with
  | .idx i =>
    if s.simple i later then Index.dispatch choose s.call ⟨s.context,i,ρ,a⟩ n
    else s.full later x (form (fill ρ 0 a)) n
  | .node .. => s.full later x (form (fill ρ 0 a)) n

theorem pending_eq (choose : Index.Choose s.test) (later : Nat) (x a : Tree N)
    (ρ : List (Tree N)) (n : Nat) :
    s.pending choose later x a ρ n = s.ask later x (form (fill ρ 0 a)) n := by
  cases x with
  | node => rfl
  | idx i =>
    rw [pending,ask]
    cases s.simple i later with
    | false => rfl
    | true => exact Index.dispatch_exact choose s.call _ n

end Service

/-- At the first bad input, report how many arguments follow it and
the remaining units. A missing product and a bad argument are separate
failures. An interruption is the outer none. -/
inductive Result (N : Type) where
  | value (sort : Tree N) (units : Nat)
  | wrongDomain (later units : Nat)
  | noProduct (later units : Nat)

def proceed (later : Nat) (answer : Option (Bool × Nat)) (next : Nat → Option (Result N)) : Option (Result N) :=
  match answer with
  | none => none
  | some (false,k) => some (.wrongDomain later k)
  | some (true,k) => next k

variable (s : Service N)

def inspect : List (Tree N) → Tree N → Nat → Option (Result N)
  | [], t, n => some (.value t n)
  | x :: xs, .node .pi (.cons 0 a (.cons 1 b .nil)), n =>
    proceed xs.length (s.ask xs.length x a n) fun k => do
      let (t,u) ← compute s.call 0 k (Term.instantiateAt 0 x b)
      inspect xs t u
  | _ :: xs, _, n => some (.noProduct xs.length n)

variable (choose : Index.Choose s.test) (allow : Policy N) (out : Tree N)

def applyPending :
    List (Tree N) → List (Tree N) → List (Tree N) → Nat → Option (Result N)
  | a :: ds, x :: xs, ρ, n =>
    proceed xs.length (s.pending choose xs.length x a ρ n) fun k =>
      let body := product ds out
      if allow ρ x body && quiet (x :: ρ) 0 body then
        applyPending ds xs (x :: ρ) k
      else do
        let (t,u) ← compute s.call 0 k (Term.instantiateAt 0 x (form (fill ρ 1 body)))
        inspect s xs t u
  | ds, args, ρ, n => inspect s args (form (fill ρ 0 (product ds out))) n

theorem applied (ds args ρ : List (Tree N)) (n : Nat) :
    applyPending s choose allow out ds args ρ n =
      inspect s args (form (fill ρ 0 (product ds out))) n := by
  induction ds generalizing args ρ n with
  | nil => rfl
  | cons a ds ih =>
    cases args with
    | nil => rfl
    | cons x xs =>
      rw [applyPending,s.pending_eq,
        show product (a :: ds) out = pi a (product ds out) from rfl,fill_pi,form_pi]
      unfold pi
      rw [inspect]
      congr 1
      funext k
      dsimp only
      split
      · rename_i ok
        have clean := (Bool.and_eq_true _ _ |>.mp ok).2
        simp [tail x ρ _ clean s.call k,ih]
      · rfl

end Mettapedia.Machines.SortSpelling.Spine
