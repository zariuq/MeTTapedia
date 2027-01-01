module

public import Mettapedia.GSLT.Dedukti.CaptureDomains

/-!
# Comparing functions at selected local arguments

The free variables of a function lie beyond the local telescope.
Applying the lifted function to distinct positions in that telescope
is the same as applying it to fresh variables and renaming them.
The renaming has a left inverse even when the argument order is
reversed and there are unused local variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures.Arguments

open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.GSLT.LanguageDef.LFTyping (lift)
open Mettapedia.Logic.Relation (Confluent)

variable {θ : Theory} {base : Nat → Nat} {xs : List Nat} {f g : Term}

def push (i : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => i
  | j+1 => ρ j

def route (ρ : Nat → Nat) : List Nat → Nat → Nat
  | [] => ρ
  | i :: is => route (push i ρ) is

theorem push_injective (i : Nat) (ρ : Nat → Nat) :
    Function.Injective (push i ρ) ↔ Function.Injective ρ ∧ ∀ j, i ≠ ρ j := by
  constructor
  · intro h
    exact ⟨fun a b eq => Nat.succ.inj (@h (a+1) (b+1) eq),
      fun j eq => Nat.zero_ne_add_one _ (@h 0 (j+1) eq)⟩
  · rintro ⟨inj,fresh⟩ a b h
    cases a <;> cases b
    · rfl
    · exact (fresh _ h).elim
    · exact (fresh _ h.symm).elim
    · exact congrArg Nat.succ (inj h)

theorem injective_iff (ρ : Nat → Nat) (args : List Nat) :
    Function.Injective (route ρ args) ↔
      Function.Injective ρ ∧ args.Nodup ∧ ∀ i ∈ args, ∀ j, i ≠ ρ j := by
  induction args generalizing ρ with
  | nil => simp [route]
  | cons i is ih =>
    rw [route,ih,push_injective,List.nodup_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨⟨inj,fresh⟩,nodup,avoid⟩
      exact ⟨inj,⟨fun h => avoid i h 0 rfl,nodup⟩,fresh,fun a h j => avoid a h (j+1)⟩
    · rintro ⟨inj,⟨new,nodup⟩,fresh,avoid⟩
      refine ⟨⟨inj,fresh⟩,nodup,?_⟩
      intro a hit j
      cases j with
      | zero => exact fun eq => new ((show a = i from eq) ▸ hit)
      | succ j => exact avoid a hit j

def after (n i : Nat) := i + n

theorem selected (n : Nat) (args : List Nat) :
    Function.Injective (route (after n) args) ↔ args.Nodup ∧ ∀ i ∈ args, i < n := by
  rw [injective_iff]
  have noAlias : Function.Injective (after n) := fun _ _ h => Nat.add_right_cancel h
  simp only [noAlias,true_and,after]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun _ => by
    constructor
    · intro h
      specialize h (i - n)
      omega
    · intro h j
      omega

def vars (ρ : Nat → Nat) (i : Nat) := Term.var (ρ i)

def call (n : Nat) (args : List Nat) (f : Term) :=
  args.foldl (fun u i => .app u (.var i)) (lift n 0 f)

theorem open_push (ρ : Nat → Nat) (i : Nat) (t : Term) :
    inst (vars (push i ρ)) (openAt t) = .app (inst (vars ρ) t) (.var i) := by
  rw [openAt,inst_app,inst_var,← inst_raised,inst_inst]
  congr 2

theorem later (ρ : Nat → Nat) (args : List Nat) (t : Term) :
    inst (vars (route ρ args)) (openMany args.length t) =
      args.foldl (fun u i => .app u (.var i)) (inst (vars ρ) t) := by
  induction args generalizing t ρ with
  | nil => rfl
  | cons i is ih => rw [route,List.length_cons,openMany,ih,open_push,List.foldl_cons]

theorem environment (t : Term) (n : Nat) :
    inst (vars (after n)) t = lift n 0 t := by
  rw [← inst_self t,lift_inst,inst_self]
  rfl

theorem arranged (t : Term) (n : Nat) (args : List Nat) :
    inst (vars (route (after n) args)) (openMany args.length t) = call n args t := by
  rw [later,environment,call]

theorem reflected (closed : θ.ClosedBodies) (inj : Function.Injective base)
    (same : Conv θ (inst (vars base) f) (inst (vars base) g)) : Conv θ f g := by
  let back := vars (Function.invFun base)
  have spare : ∀ i, inst back (vars base i) = .var i := by
    intro i
    exact (inst_var _ _).trans (congrArg Term.var (Function.leftInverse_invFun inj i))
  have restore := Conv.instantiate closed back 0 same
  change Conv θ (inst back (inst (vars base) f)) (inst back (inst (vars base) g)) at restore
  rwa [inst_undone spare,inst_undone spare] at restore

theorem call_iff (closed : θ.ClosedBodies) {n : Nat}
    (different : xs.Nodup) (bound : ∀ i ∈ xs, i < n) :
    Conv θ (call n xs f) (call n xs g) ↔ ConvApplied θ xs.length f g := by
  rw [← arranged,← arranged,exposed]
  exact ⟨reflected closed ((selected n xs).mpr ⟨different,bound⟩),
    Conv.instantiate closed _ 0⟩

/-- Reusing one argument in two positions can erase a disagreement.
So can referring to a free variable instead of a local argument. In
either case a pair of projections witnesses the loss. -/
theorem faithful (closed : θ.ClosedBodies) (conf : Confluent (Step θ))
    (head : θ.Headed) (n : Nat) (args : List Nat) :
    (∀ v w, Conv θ (call n args v) (call n args w) → ConvApplied θ args.length v w) ↔
      args.Nodup ∧ ∀ i ∈ args, i < n := by
  refine ⟨?_,fun legal v w => (call_iff closed legal.1 legal.2).mp⟩
  intro valid
  rw [← selected]
  let domains := List.replicate args.length (Term.srt .type)
  have size : domains.length = args.length := List.length_replicate ..
  have image (i : Nat) :
      Conv θ (call n args (close domains (.var i))) (.var (route (after n) args i)) := by
    have answer := applied closed domains (.var i)
    rw [size] at answer
    rw [← arranged]
    have moved := Conv.instantiate closed (vars (route (after n) args)) 0 answer
    change Conv θ (inst _ _) (inst (vars (route (after n) args)) (.var i)) at moved
    rw [inst_var] at moved
    exact moved
  intro i j collided
  by_contra distinct
  have wrong := image i
  rw [collided] at wrong
  have both := valid _ _ (.trans _ _ _ wrong (.symm _ _ (image j)))
  rw [← size] at both
  have indistinguishable := (bodies (ds := domains) (es := domains) closed rfl).mp both
  exact not_conv_of_normal conf (var_normal head i) (var_normal head j)
    (fun h => distinct (Term.var.inj h)) indistinguishable

/-- Abstracting in the full current environment, with all of its
extra domains, tests precisely the observations at the supplied
arity. The two sides use the same local telescope. -/
theorem under_locals (closed : θ.ClosedBodies) (conf : Confluent (Step θ))
    (head : θ.Headed) (ds : List Term)
    (different : xs.Nodup) (bound : ∀ i ∈ xs, i < ds.length) :
    Conv θ (close ds (call ds.length xs f)) (close ds (call ds.length xs g)) ↔
      ConvApplied θ xs.length f g := by
  have identical : List.Forall₂ (Conv θ) ds ds := by
    clear bound
    induction ds with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.refl _) ih
  rw [whole conf head rfl,and_iff_right identical,call_iff closed different bound]

end Mettapedia.GSLT.Dedukti.Captures.Arguments
