module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# A private loop that stops for an answer

An ordinary evaluator can ask a question in the middle of any
turn. An image returns to its host with a request and a suspended
continuation. A found answer and a genuine absence are both possible
reply values. Refusing to answer, failing to encode a reply, and
interrupting a computation are separate cases.

The observation at a finite cut is optional. For a language that can
return no answers, a completed empty result is still a completion.
The model permits an unbounded number of successive questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


inductive Turn (S Q V A : Type) where
  | answer (a : A)
  | next (s : S)
  | ask (q : Q) (cont : V → S)

variable {S T Q V A : Type}

/-- Finite observations of a possibly infinite adaptive computation. -/
def cut (source : S → Turn S Q V A) : ℕ → S → Program Q V (Option A)
  | 0, _ => .pure none
  | n+1, s =>
    match source s with
    | .answer a => .pure (some a)
    | .next t => cut source n t
    | .ask q k => .read q (fun v => cut source n (k v))

theorem final_stays (source : S → Turn S Q V A) (world : Q → V)
    {n s a} (seen : (run world (cut source n s)).answer = some a) (more : ℕ) :
    run world (cut source (n + more) s) = run world (cut source n s) := by
  induction n generalizing s with
  | zero => cases seen
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : source s with
    | answer => simp only [cut,h]
    | next =>
      simp only [cut,h] at seen ⊢
      exact ih seen
    | ask q k =>
      simp only [cut,h,run] at seen ⊢
      rw [ih (s := k (world q)) seen]

inductive Issue (T Q V A : Type) where
  | answer (a : A)
  | next (state : T)
  | ask (q : Q) (fill : V → Option T)
  | decline
  | interrupt

inductive Phase (T Q V A : Type) where
  | executing (s : T)
  | waiting (q : Q) (fill : V → Option T)
  | answered (a : A)
  | declined
  | interrupted

/-- Only the host can discharge a stopped question. A refusal cannot
reach the negative branch of the guest. -/
def tick (issue : T → Issue T Q V A) (service : Q → Option V) :
    Phase T Q V A → Phase T Q V A
  | .executing x =>
    match issue x with
    | .answer a => .answered a
    | .next y => .executing y
    | .ask q k => .waiting q k
    | .decline => .declined
    | .interrupt => .interrupted
  | .waiting q k =>
    match (service q).bind k with
    | some y => .executing y
    | none => .declined
  | other => other

def slice (issue : T → Issue T Q V A) (service : Q → Option V) :
    ℕ → Phase T Q V A → Phase T Q V A
  | 0, p => p
  | n+1, p => slice issue service n (tick issue service p)

variable {source : S → Turn S Q V A} {issue : T → Issue T Q V A}
  {world : Q → V} {service : Q → Option V}

theorem split (i : T → Issue T Q V A) (h : Q → Option V) (x y : ℕ) (p : Phase T Q V A) :
    slice i h (x+y) p = slice i h y (slice i h x p) := by
  induction x generalizing p with
  | zero => simp [slice]
  | succ x ih => simp only [Nat.succ_add, slice, ih]

/-- Count actual requests separately from the image turns. This
logical bound is independent of a scheduler's choice of slice size. -/
structure Visit (T Q V A : Type) where
  atCut : Phase T Q V A
  turns : ℕ
  calls : ℕ

def Visit.add (v : Visit T Q V A) (asked : ℕ) : Visit T Q V A :=
  ⟨v.atCut,v.turns+1,v.calls+asked⟩

def drive (issue : T → Issue T Q V A) (service : Q → Option V) : ℕ → T → Visit T Q V A
  | 0, x => ⟨.executing x,0,0⟩
  | n+1, x =>
    match issue x with
    | .answer a => ⟨.answered a,1,0⟩
    | .next y => (drive issue service n y).add 0
    | .ask q k =>
      match (service q).bind k with
      | none => ⟨.declined,1,1⟩
      | some y => (drive issue service n y).add 1
    | .decline => ⟨.declined,1,0⟩
    | .interrupt => ⟨.interrupted,1,0⟩

theorem drive_cost (issue : T → Issue T Q V A) (service : Q → Option V) (n : ℕ) (x : T) :
    let v := drive issue service n x
    v.calls ≤ v.turns ∧ v.turns ≤ n ∧
      slice issue service (v.turns + v.calls) (.executing x) = v.atCut := by
  induction n generalizing x with
  | zero => exact ⟨le_rfl, le_rfl, rfl⟩
  | succ n ih =>
    cases h : issue x with
    | next y =>
      obtain ⟨a,b,c⟩ := ih y
      simp only [drive,h,Visit.add,Nat.add_zero, Nat.succ_add,slice,tick]
      exact ⟨a.trans (Nat.le_succ _), Nat.succ_le_succ b, c⟩
    | ask q k =>
      cases response : (service q).bind k with
      | none => simp [drive,h,response,slice,tick]
      | some y =>
        obtain ⟨a,b,c⟩ := ih y
        simp only [drive,h,response,Visit.add,Nat.succ_add, Nat.add_succ,slice,tick]
        exact ⟨Nat.succ_le_succ a,Nat.succ_le_succ b,c⟩
    | _ => simp [drive,h,slice,tick]

end Mettapedia.Machines.TIsa.Questions
