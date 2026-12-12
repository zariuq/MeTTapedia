module

public import Mettapedia.GSLT.Control.LocalStrategyRuns

/-! # Certificates for nonreturning calls without equality of continuations

A positive-length loop is followed only across singleton successor lists.
A repeating root call therefore excludes every finite return. The same
result applies when that call sits underneath an arbitrary outer stack.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy
open Mettapedia.Machines.Refocusing
variable {T M F E : Type}

namespace Forced
variable {S : Type} (next : S → List S)

def after : Nat → S → Option S
  | 0,q => some q
  | n+1,q => match next q with | [r] => after n r | _ => none

theorem after_add (n m : Nat) (q : S) :
    after next (n+m) q = (after next n q).bind (after next m) := by
  induction n generalizing q with
  | zero => simp [after]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [after]
    split <;> simp_all

theorem repetitions {n q} (loop : after next n q = some q) (laps : Nat) :
    after next (laps*n) q = some q := by
  induction laps with
  | zero => simp [after]
  | succ k ih => rw [Nat.succ_mul,after_add,ih,Option.bind_some]; exact loop

/-- A nonempty cycle determines an actual infinite stream with exactly one
successor at every position. Each finite prefix is a forced run. -/
theorem stream {n q} (loop : after next (n+1) q = some q) :
    ∃ run : Nat → S, run 0 = q ∧ (∀ i, after next i q = some (run i)) ∧ ∀ i, next (run i) = [run (i+1)] := by
  have total (i : Nat) : (after next i q).isSome = true := by
    have many := repetitions next loop (i+1)
    have size : (i+1)*(n+1) = i + ((i+1)*n+1) := by rw [Nat.mul_succ]; omega
    rw [size,after_add] at many
    cases h : after next i q <;> simp_all
  let run (i : Nat) := (after next i q).get (total i)
  have read (i : Nat) : after next i q = some (run i) := (Option.some_get (total i)).symm
  refine ⟨run,rfl,read,fun i => ?_⟩
  have edge := read (i+1)
  rw [after_add,read,Option.bind_some] at edge
  simp only [after] at edge
  split at edge
  next r single => exact Option.some.inj edge ▸ single
  next => contradiction

end Forced

variable (l : Language T M F E)

/-- Record a positive answer at an exact machine depth. A source
derivation is recovered from the same successor lists as the cycle check. -/
def returnedAt (m : M) (t : T) (n : Nat) : Option T := do
  let .search (.ret a .nil) ← Forced.after ((machine l).machine m).step n (.search (.eval t .nil)) | none
  return a

private theorem forced_path {m : M} (n : Nat) {q r : Config T M F E m}
    (steps : Forced.after ((machine l).machine m).step n q = some r) : ∃ w, Path l q w r := by
  induction n generalizing q with
  | zero => obtain rfl := Option.some.inj steps; exact ⟨[],.nil⟩
  | succ n ih =>
    rw [Forced.after] at steps
    split at steps
    next t one =>
      obtain ⟨w,tail⟩ := ih steps
      exact ⟨_,.cons (one ▸ List.mem_cons_self) tail⟩
    next => contradiction

theorem returnedAt_sound {m : M} {t v n} (yes : returnedAt l m t n = some v) :
    ∃ w, Evaluates l m t (l.word m t) w v := by
  unfold returnedAt at yes
  obtain ⟨q,steps,out⟩ := Option.bind_eq_some_iff.mp yes
  cases q with
  | search s => cases s with
    | eval => contradiction
    | ret a k =>
      cases k with
      | cons => contradiction
      | nil =>
        cases out
        obtain ⟨w,path⟩ := forced_path l _ steps
        exact ⟨w,(machine_iff ..).mp path⟩
  | _ => contradiction

private theorem forced_end_unique {m : M} (n : Nat) {q : Config T M F E m} {a v w}
    (steps : Forced.after ((machine l).machine m).step n q = some (.search (.ret a .nil)))
    (path : Path l q w (.search (.ret v .nil))) : v = a := by
  induction n generalizing q w with
  | zero =>
    obtain rfl := Option.some.inj steps
    cases path with
    | nil => rfl
    | cons edge => cases edge
  | succ n ih =>
    rw [Forced.after] at steps
    split at steps
    next t one =>
      cases path with
      | nil => contradiction
      | cons edge tail =>
        obtain rfl := List.mem_singleton.mp (one ▸ edge)
        exact ih steps tail
    next => contradiction

theorem returnedAt_exact {m : M} {t a n} (yes : returnedAt l m t n = some a) (v : T) :
    (∃ w, Evaluates l m t (l.word m t) w v) ↔ v = a := by
  constructor
  · rintro ⟨w,ev⟩
    unfold returnedAt at yes
    obtain ⟨q,steps,out⟩ := Option.bind_eq_some_iff.mp yes
    cases q with
    | search state => cases state with
      | eval => contradiction
      | ret val k => cases k with
        | cons => contradiction
        | nil => cases out; exact forced_end_unique l n steps ((machine_iff ..).mpr ev)
    | _ => contradiction
  · rintro rfl; exact returnedAt_sound l yes

private theorem passed_terminal {root : M} {q : Config T M F E root} {w a}
    (path : Path l q w (.search (.ret a .nil))) :
    ∃ n, ∀ extra, Forced.after ((machine l).machine root).step (n+extra+1) q = none := by
  generalize lastEq : Configuration.search (.ret a (.nil : Stack T M F E root root)) = end_ at path
  induction path with
  | nil =>
    subst_vars
    exact ⟨0,fun _ => by rw [Forced.after]; rfl⟩
  | @cons q r v w member tail ih =>
    obtain ⟨n,no⟩ := ih lastEq
    refine ⟨n+1,fun k => ?_⟩
    rw [Nat.succ_add,Forced.after]
    split
    next t one =>
      obtain rfl : r = t := List.mem_singleton.mp (one ▸ member)
      exact no k
    next => rfl

theorem no_return_of_cycle {root : M} {q : Config T M F E root} {n}
    (loop : Forced.after ((machine l).machine root).step (n+1) q = some q) :
    ∀ w a, ¬Path l q w (.search (.ret a .nil)) := by
  intro w a path
  obtain ⟨m,end_⟩ := passed_terminal l path
  have cycle := Forced.repetitions _ loop (m+1)
  have size : (m+1)*(n+1) = m + ((m+1)*n) + 1 := by rw [Nat.mul_succ]; omega
  rw [size,end_] at cycle
  contradiction

def rootTerm {m : M} : Config T M F E m → Option T
  | .search (.eval t .nil) => some t
  | _ => none

private theorem rootTerm_iff {m : M} (q : Config T M F E m) (t : T) :
    rootTerm q = some t ↔ q = .search (.eval t .nil) := by
  constructor
  · intro h
    cases q with
    | search s => cases s with
      | eval v k => cases k <;> first | contradiction | (cases h; rfl)
      | ret v k => cases k <;> contradiction
    | _ => contradiction
  · rintro rfl; rfl

/-- Test a proposed period using the generated transitions. Every step
must be the unique available next step, and the period must be positive. -/
def cycles [DecidableEq T] (m : M) (t : T) (period : Nat) : Bool :=
  period > 0 && ((Forced.after ((machine l).machine m).step period (.search (.eval t .nil))).bind rootTerm == some t)

theorem cycle_stream [DecidableEq T] {m : M} {t period} (yes : cycles l m t period = true) :
    ∃ run : Nat → Config T M F E m, run 0 = .search (.eval t .nil) ∧
      ∀ i, ((machine l).machine m).step (run i) = [run (i+1)] := by
  cases period with
  | zero => simp [cycles] at yes
  | succ n =>
    simp only [cycles,Nat.zero_lt_succ,decide_true,Bool.true_and,beq_iff_eq,Option.bind_eq_some_iff] at yes
    obtain ⟨q,steps,same⟩ := yes
    obtain rfl := (rootTerm_iff ..).mp same
    obtain ⟨run,start,_,next⟩ := Forced.stream _ steps
    exact ⟨run,start,next⟩

theorem cycle_excludes [DecidableEq T] {m : M} {t period} (yes : cycles l m t period = true) :
    ∀ w a, ¬Evaluates l m t (l.word m t) w a := by
  cases period with
  | zero => simp [cycles] at yes
  | succ n =>
    simp only [cycles,Nat.zero_lt_succ,decide_true,Bool.true_and,beq_iff_eq,Option.bind_eq_some_iff] at yes
    obtain ⟨q,steps,same⟩ := yes
    obtain rfl := (rootTerm_iff ..).mp same
    exact fun w a ev => no_return_of_cycle l steps w a ((machine_iff ..).mpr ev)

/-- A finite forced prefix exposes a cycling subsidiary, even when its
continuation contains functions for rebuilding arbitrarily large terms. -/
def reachesCycle [DecidableEq T] (m : M) (t : T) (prefixLen period : Nat) : Bool :=
  match Forced.after ((machine l).machine m).step prefixLen (.search (.eval t .nil)) with
  | some (.search (.eval (kind := sub) u _)) => cycles l sub u period
  | _ => false

private theorem after_pass {root : M} {q : Config T M F E root} {w a}
    (path : Path l q w (.search (.ret a .nil))) (n : Nat) {r} (after : Forced.after ((machine l).machine root).step n q = some r) :
    ∃ tail, Path l r tail (.search (.ret a .nil)) := by
  induction n generalizing q w with
  | zero => obtain rfl := Option.some.inj after; exact ⟨w,path⟩
  | succ n ih =>
    rw [Forced.after] at after
    split at after
    next s only =>
      cases path with
      | nil => contradiction
      | cons edge more =>
        obtain rfl := List.mem_singleton.mp (only ▸ edge)
        exact ih more after
    next => contradiction

theorem reachesCycle_excludes [DecidableEq T] {m : M} {t prefixLen period}
    (yes : reachesCycle l m t prefixLen period = true) : ∀ w a, ¬Evaluates l m t (l.word m t) w a := by
  intro w a returns
  unfold reachesCycle at yes
  split at yes
  next sub u k after =>
    obtain ⟨_,tail⟩ := after_pass l ((machine_iff ..).mpr returns) prefixLen after
    obtain ⟨w',v,_,ev,_⟩ := subcall_required tail
    exact cycle_excludes l yes w' v ev
  next => contradiction

end Mettapedia.GSLT.Control.LocalStrategy
