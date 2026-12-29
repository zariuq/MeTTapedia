module

public import Mettapedia.Machines.ScopedGuard

/-!
# Lexical exception matching and the outside handler

The raised value is closed. A catcher may bind parts of that value and
ask for the same part again. Its right subpattern is a function of what
the left one bound. No mutable substitution is shared between handlers.

The direct matcher returns an optional environment. Its translation
instead supplies a lexical continuation, using ordinary failure on a
mismatch. Unwinding tests these continuations in order. Only the first
success can start recovery, even when recovery fails or throws again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedCatch

open ScopedCommit

inductive Pattern (D K : Type) : Type → Type 1 where
  | capture {A} (bind : D → A) : Pattern D K A
  | fixed {A} (expected : D) (value : A) : Pattern D K A
  | parts {A B} (tag : K) (left : Pattern D K B)
      (right : B → Pattern D K A) : Pattern D K A

variable {D K L W R A : Type} [DecidableEq D]

abbrev View (D K : Type) := K → D → Option (D × D)

def matchAt (view : View D K) : {A : Type} → Pattern D K A → D → Option A
  | _, .capture bind, x => some (bind x)
  | _, .fixed expected value, x => if x = expected then some value else none
  | _, .parts tag left right, x => do
    let (a,b) ← view tag x
    let u ← matchAt view left a
    matchAt view (right u) b

/-- Assemble a search body by passing captures to their lexical uses.
There is no store update on the path to the continuation. -/
def lower (view : View D K) : {A : Type} → Pattern D K A → D → (A → Body L W) → Body L W
  | _, .capture bind, x, hit => hit (bind x)
  | _, .fixed expected value, x, hit =>
    .branch (fun _ _ => decide (x = expected)) (hit value) .fail
  | _, .parts tag left right, x, hit =>
    match view tag x with
    | none => .fail
    | some (a,b) => lower view left a (fun u => lower view (right u) b hit)

theorem lower_exact (view : View D K) (pat : Pattern D K A) (x : D)
    (hit : A → Body L W) (s : L) (success : Success L W R)
    (miss cut : Failure W R) (world : W) :
    eval (lower view pat x hit) s success miss cut world =
      match matchAt view pat x with
      | none => miss world
      | some v => eval (hit v) s success miss cut world := by
  induction pat generalizing x with
  | capture => rfl
  | fixed expected v =>
    by_cases h : x = expected <;> simp [matchAt, lower, eval, h]
  | parts tag left right ihLeft ihRight =>
    cases seen : view tag x with
    | none => simp [matchAt, lower, seen, eval]
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [lower, seen, matchAt, Option.bind_eq_bind, Option.bind_some]
      rw [ihLeft]
      cases bound : matchAt view left a with
      | none => rfl
      | some u => exact ihRight u b hit

def probe (view : View D K) (pat : Pattern D K L) (x : D) : Body L W :=
  lower view pat x (fun v => .effect (fun _ w => (v,w)) .done)

/-- In the compiled guard the recovery is a call with its own cut
delimiter. Propagation sees the original environment of the trap. -/
theorem guard_exact (view : View D K) (pat : Pattern D K L) (x : D)
    (recover propagate : Body L W) (s : L) (resume : Success L W R)
    (retry cut : Failure W R) (world : W) :
    ScopedGuard.execute (probe view pat x) (.scope recover .done) propagate
        s resume retry cut world =
      match matchAt view pat x with
      | none => eval propagate s resume retry cut world
      | some v => eval recover v resume retry retry world := by
  unfold ScopedGuard.execute probe
  dsimp only
  rw [lower_exact]
  cases matchAt view pat x <;> rfl

abbrev Raise (D W R : Type) := D → Failure W R

/-- The caller's continuation and retry were saved before entering the
protected body. Recovery may explicitly raise into the outside stack. -/
structure Handler (D K L W R : Type) where
  saved : L
  pattern : Pattern D K L
  recover : Raise D W R → Success L W R → Success L W R
  resume : Success L W R
  retry : Failure W R

def localCall (body : Body L W) (_ : Raise D W R) (success : Success L W R) :
    Success L W R := fun s retry => eval body s success retry retry

/-- The test owns its failure continuation. The hit discards it and
starts recovery with the saved retry and the current effect world. -/
def unwind (view : View D K) (uncaught : Raise D W R) :
    List (Handler D K L W R) → Raise D W R
  | [] => uncaught
  | h :: hs => fun x =>
    let outer := unwind view uncaught hs
    eval (probe view h.pattern x) h.saved
      (fun v _ => h.recover outer h.resume v h.retry) (outer x) (outer x)

variable (view : View D K) (uncaught : Raise D W R) (x : D)

theorem dispatch (h : Handler D K L W R) (hs : List (Handler D K L W R)) :
    unwind view uncaught (h :: hs) x =
      match matchAt view h.pattern x with
      | none => unwind view uncaught hs x
      | some v => h.recover (unwind view uncaught hs) h.resume v h.retry := by
  funext w
  rw [unwind]
  dsimp only [probe]
  rw [lower_exact]
  cases matchAt view h.pattern x <;> rfl

theorem skip (inside outside : List (Handler D K L W R))
    (miss : ∀ h ∈ inside, matchAt view h.pattern x = none) :
    unwind view uncaught (inside ++ outside) x = unwind view uncaught outside x := by
  induction inside with
  | nil => rfl
  | cons h hs ih =>
    rw [List.cons_append, dispatch, miss h (by simp)]
    exact ih (fun g hg => miss g (List.mem_cons_of_mem _ hg))

theorem nearest (inside outside : List (Handler D K L W R)) (h : Handler D K L W R)
    (v : L) (miss : ∀ g ∈ inside, matchAt view g.pattern x = none)
    (hit : matchAt view h.pattern x = some v) :
    unwind view uncaught (inside ++ h :: outside) x =
      h.recover (unwind view uncaught outside) h.resume v h.retry := by
  rw [skip view uncaught x inside _ miss, dispatch, hit]

theorem escape (handlers : List (Handler D K L W R))
    (miss : ∀ h ∈ handlers, matchAt view h.pattern x = none) :
    unwind view uncaught handlers x = uncaught x := by
  simpa [unwind] using skip view uncaught x handlers [] miss

theorem failed_recovery (s : L) (pat : Pattern D K L) (v : L)
    (hit : matchAt view pat x = some v) (resume : Success L W R) (retry : Failure W R)
    (hs : List (Handler D K L W R)) :
    unwind view uncaught (⟨s,pat,localCall .fail,resume,retry⟩ :: hs) x = retry := by
  rw [dispatch]
  simp [hit, localCall, eval]

theorem rethrow (s : L) (pat : Pattern D K L) (v : L)
    (hit : matchAt view pat x = some v) (resume : Success L W R) (retry : Failure W R)
    (new : L → D) (hs : List (Handler D K L W R)) :
    unwind view uncaught
      (⟨s,pat,fun outer _ u _ => outer (new u),resume,retry⟩ :: hs) x =
      unwind view uncaught hs (new v) := by
  rw [dispatch]
  simp [hit]

namespace Controls

inductive Term where
  | leaf (n : Nat)
  | node (tag : Nat) (left right : Term)
  deriving DecidableEq

open Term

def project : View Term Nat
  | k, .node tag a b => if k = tag then some (a,b) else none
  | _, _ => none

def same : Pattern Term Nat Term := .parts 1 (.capture id) (fun u => .fixed u u)
def right : Pattern Term Nat Term := .parts 1 (.capture id) (fun _ => .capture id)

theorem repeated_name : matchAt project same (node 1 (leaf 3) (leaf 3)) = some (leaf 3) := by
  decide

theorem mismatch_does_not_bind :
    matchAt project same (node 1 (leaf 3) (leaf 4)) = none ∧
    matchAt project right (node 1 (leaf 3) (leaf 4)) = some (leaf 4) := by decide

theorem tag_matters : matchAt project same (node 0 (leaf 3) (leaf 3)) = none := by decide

abbrev Test := Handler Term Nat Term Nat (Observation Term Nat)

def outside : Test := ⟨leaf 7,right,localCall .done,collect,finish⟩
def inside : Test := ⟨leaf 8,same,localCall .fail,collect,finish⟩

theorem mismatch_uses_outer :
    unwind project (fun _ => finish) [inside,outside] (node 1 (leaf 3) (leaf 4)) 9 =
      ([leaf 4],9) := by decide

theorem failure_cannot_use_outer :
    unwind project (fun _ => finish) [inside,outside] (node 1 (leaf 3) (leaf 3)) 9 =
      ([],9) := by decide

end Controls
end Mettapedia.Machines.ScopedCatch
