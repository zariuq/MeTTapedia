module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions

/-! # Checking a finite deterministic interval of a rule program

Each intermediate configuration must have exactly one listed successor and
its complete successor list must be known. A designated publication is
allowed at the last state. This gives both realization and reflection of
terminal observations, together with a bound on the number of rewrites.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DeterministicSegments
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Correctness.ScopedSearch (steps completeAt step_iff_of_complete)
variable {X : Type*}

inductive Interval (step : X → X → Prop) (publish : X → Bool) : Nat → X → X → Prop where
  | nil (x : X) : Interval step publish 0 x x
  | advance {n : Nat} {x y last : X} (quiet : publish x = false)
      (unique : ∀ z, step x z ↔ z = y) (rest : Interval step publish n y last) :
      Interval step publish (n+1) x last

namespace Interval
variable {step : X → X → Prop} {publish : X → Bool} {n m : Nat} {x y z goal : X}

theorem append (a : Interval step publish n x y) (b : Interval step publish m y z) :
    Interval step publish (n+m) x z := by
  induction a with
  | nil => simpa using b
  | advance quiet unique _ ih => simpa [Nat.succ_add] using advance quiet unique (ih b)

theorem reachable (a : Interval step publish n x y) : Relation.ReflTransGen step x y := by
  induction a with
  | nil => exact .refl
  | advance _ unique _ ih => exact Relation.ReflTransGen.head ((unique _).mpr rfl) ih

theorem publication_iff (a : Interval step publish n x y) (stop : ∀ z, ¬ step y z)
    (visible : publish goal = true) : Relation.ReflTransGen step x goal ↔ goal = y := by
  constructor
  · intro path
    induction a with
    | nil =>
      rcases path.cases_head with same | ⟨_,move,_⟩
      · exact same.symm
      · exact (stop _ move).elim
    | advance quiet unique _ ih =>
      rcases path.cases_head with same | ⟨u,move,rest⟩
      · simp_all
      · obtain rfl := (unique u).mp move
        exact ih stop rest
  · rintro rfl
    exact a.reachable

end Interval

/-- Some returns a complete ordered occurrence table; none records a
search bound at which some reachable request is still open. -/
def successors (env : RelationEnv) (lang : LanguageDef.Source) (proofDepth : Nat) (x : Pattern) : Option (List Pattern) :=
  if completeAt env lang proofDepth x then some ((steps env lang proofDepth x).map Prod.snd) else none

theorem successors_exact {env : RelationEnv} {lang : LanguageDef.Source} {proofDepth : Nat} {x : Pattern} {ys : List Pattern}
    (checked : successors env lang proofDepth x = some ys) (y : Pattern) : Step env lang x y ↔ y ∈ ys := by
  unfold successors at checked
  split at checked
  · rename_i h
    obtain rfl := Option.some.inj checked
    constructor
    · rintro ⟨w,ok⟩
      exact List.mem_map.mpr ⟨(w,y),(step_iff_of_complete env lang h).mp ok,rfl⟩
    · intro seen
      obtain ⟨⟨w,z⟩,inside,e⟩ := List.mem_map.mp seen
      change z = y at e
      subst z
      exact ⟨w,(step_iff_of_complete env lang h).mpr inside⟩
  · contradiction

def stopped (next : X → Option (List X)) (x : X) : Bool :=
  match next x with
  | some [] => true
  | _ => false

def follow [DecidableEq X] (next : X → Option (List X)) (publish : X → Bool) (goal : X) :
    Nat → X → Option Nat
  | 0,_ => none
  | fuel+1,x =>
    if publish x then none else
    match next x with
    | some [y] => if y = goal then some 1 else (follow next publish goal fuel y).map Nat.succ
    | _ => none

theorem stopped_sound {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    {x : X} (stop : stopped next x = true) : ∀ z, ¬ step x z := by
  unfold stopped at stop
  split at stop
  · rename_i eq
    exact fun z h => List.not_mem_nil ((exactTable _ _ eq _).mp h)
  · contradiction

theorem follow_sound [DecidableEq X] {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (publish : X → Bool) (goal : X) {budget : Nat} {x : X} {cost : Nat}
    (found : follow next publish goal budget x = some cost) :
    0 < cost ∧ cost ≤ budget ∧ Interval step publish cost x goal := by
  induction budget generalizing x cost with
  | zero => contradiction
  | succ n ih =>
    simp only [follow] at found
    split at found
    · contradiction
    · rename_i quiet
      have silent := Bool.eq_false_iff.mpr quiet
      split at found
      · rename_i y eq
        have only (z : X) : step x z ↔ z = y := (exactTable _ _ eq _).trans List.mem_singleton
        split at found
        · rename_i same
          obtain rfl := Option.some.inj found
          exact ⟨by omega,by omega,same ▸ Interval.advance silent only (.nil y)⟩
        · obtain ⟨k,earlier,rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨_,h,p⟩ := ih earlier
          exact ⟨by omega,by omega,.advance silent only p⟩
      · contradiction

/-- The source operation returns at its first recognizable reply. -/
def firstReply {A : Type*} (step : X → X → Prop) (read : X → Option A) (start : X) (answer : A) : Prop :=
  ∃ x, Relation.ReflTransGen (fun x y => (read x).isNone = true ∧ step x y) start x ∧ read x = some answer

def seek {A : Type*} (next : X → Option (List X)) (read : X → Option A) : Nat → X → Option (X × Nat)
  | fuel,x =>
    if (read x).isSome then some (x,0) else
    match fuel with
    | 0 => none
    | k+1 => match next x with
      | some [y] => (seek next read k y).map (fun (t,n) => (t,n+1))
      | _ => none

theorem seek_sound {A : Type*} {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) {fuel cost : Nat} {start last : X} (found : seek next read fuel start = some (last,cost)) :
    cost ≤ fuel ∧ (read last).isSome = true ∧
      Interval (fun x y => (read x).isNone = true ∧ step x y) (fun x => (read x).isSome) cost start last := by
  induction fuel generalizing start last cost with
  | zero =>
    unfold seek at found
    split at found
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨le_rfl,h,.nil _⟩
    · contradiction
  | succ k ih =>
    rw [seek] at found
    split at found
    · rename_i h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨Nat.zero_le _,h,.nil _⟩
    · rename_i unread
      split at found
      · rename_i y table
        obtain ⟨⟨t,n⟩,prev,h⟩ := Option.map_eq_some_iff.mp found
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        obtain ⟨le,vis,path⟩ := ih prev
        have no : read start = none := by cases h : read start <;> simp_all
        exact ⟨Nat.succ_le_succ le,vis,.advance (by simp [no]) (fun z => by
          simp [no,exactTable _ _ table z]) path⟩
      · contradiction

def answer {A : Type*} (next : X → Option (List X)) (read : X → Option A) (budget : Nat) (x : X) :=
  (seek next read budget x).bind (fun p => read p.1)

theorem answer_exact {A : Type*} {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) {fuel : Nat} {x : X} {a : A} (ok : answer next read fuel x = some a) (b : A) :
    firstReply step read x b ↔ b = a := by
  obtain ⟨⟨last,n⟩,reached,reported⟩ := Option.bind_eq_some_iff.mp ok
  have interval := (seek_sound exactTable read reached).2.2
  have terminal : ∀ z, ¬ ((read last).isNone = true ∧ step last z) := by simp [reported]
  constructor
  · rintro ⟨y,path,seen⟩
    have same := (interval.publication_iff terminal (by simp [seen])).mp path
    subst y
    exact Option.some.inj (seen.symm.trans reported)
  · rintro rfl
    exact ⟨last,interval.reachable,reported⟩

/-- Verify a sequence of source checkpoints in the actual relation. The
last published state must have a certified empty successor list. -/
def checkRoute [DecidableEq X] (next : X → Option (List X)) (publish : X → Bool) (bound : Nat) (last : X) :
    List X → X → Bool
  | [],x => (follow next publish last bound x).isSome && stopped next last
  | y::ys,x => (follow next publish y bound x).isSome && checkRoute next publish bound last ys y

theorem route_sound [DecidableEq X] {next : X → Option (List X)} {step : X → X → Prop}
    (exactTable : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (publish : X → Bool) (bound : Nat) (last : X) (visits : List X) (x : X)
    (checked : checkRoute next publish bound last visits x = true) :
    (∃ n ≤ (visits.length + 1) * bound, Interval step publish n x last) ∧ ∀ z, ¬ step last z := by
  induction visits generalizing x with
  | nil =>
    obtain ⟨h,stop⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨n,found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,le,path⟩ := follow_sound exactTable publish last found
    exact ⟨⟨n,by simpa using le,path⟩,stopped_sound exactTable stop⟩
  | cons y ys ih =>
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨n,found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,le,first⟩ := follow_sound exactTable publish y found
    obtain ⟨⟨m,le',later⟩,stop⟩ := ih _ rest
    refine ⟨⟨n+m,?_,first.append later⟩,stop⟩
    simp only [List.length_cons,Nat.succ_mul] at le' ⊢
    omega

end Mettapedia.GSLT.Compilation.DeterministicSegments
