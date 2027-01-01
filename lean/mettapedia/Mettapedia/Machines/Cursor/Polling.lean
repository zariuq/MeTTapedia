module

public import Mettapedia.Machines.Cursor.Protocol

/-!
# Polling an occurrence source with first and exhaustive demand

The same consumer can inspect streaming, snapshot or remote sources.
A progress reply advances the provider without exposing a row. A fault
retains the successfully delivered prefix but never certifies exhaustion.
Only the prefix up to and including the first item is needed to cut.

The independent inductive reading below mentions neither scheduler fuel
nor an accumulator. Its length is the number of producer polls. The
implementation is an ordinary client of the indexed cursor protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

open Mettapedia.TypeTheory
open _root_.CategoryTheory

inductive Failure where
  | invalidated
  | incomplete
  | capacity
  deriving DecidableEq, Repr

inductive Reply (A : Type) where
  | progress
  | item (value : A)
  | exhausted
  | failed (reason : Failure)
  deriving DecidableEq, Repr

inductive Demand where
  | first
  | all
  deriving DecidableEq, Repr

inductive Stop where
  | exhausted
  | cut
  | failed (reason : Failure)
  deriving DecidableEq, Repr

variable {S A : Type}

/-- An item includes its occurrence identity and caller bindings when
those are observable. The state includes any captured read view. -/
abbrev Pull (S A : Type) := S → Reply A × S

/-- Finite source observations with the exact residual at the boundary.
There is deliberately no constructor accepting an unanswered request. -/
inductive Reads (p : Pull S A) : Demand → S → Nat → List A → Stop → S → Prop
  | empty {d s t} (step : p s = (.exhausted,t)) :
      Reads p d s 1 [] .exhausted t
  | fault {d s t e} (step : p s = (.failed e,t)) :
      Reads p d s 1 [] (.failed e) t
  | first {s t a} (step : p s = (.item a,t)) :
      Reads p .first s 1 [a] .cut t
  | progress {d s t u n xs reason} (step : p s = (.progress,t))
      (more : Reads p d t n xs reason u) : Reads p d s (n+1) xs reason u
  | item {s t u n xs a reason} (step : p s = (.item a,t))
      (more : Reads p .all t n xs reason u) : Reads p .all s (n+1) (a::xs) reason u

def protocol (A : Type) : IndexedPolynomial Unit (fun _ => Unit) where
  Shape _ _ := Unit
  Position _ := Reply A
  next _ _ := ()

def provider (p : Pull S A) : Provider (protocol A) where
  State _ _ := S
  step s _ := ⟨(p s).1,(p s).2⟩

inductive State (A : Type) where
  | pulling (rev : List A)
  | finished (xs : List A) (reason : Stop)

/-- A reverse list allocates one cell per admitted occurrence and no
cell on a progress poll. It is reversed once on a terminal reply. -/
def consume (d : Demand) (rev : List A) : Reply A → State A
  | .progress => .pulling rev
  | .item a => match d with
    | .first => .finished (a::rev).reverse .cut
    | .all => .pulling (a::rev)
  | .exhausted => .finished rev.reverse .exhausted
  | .failed e => .finished rev.reverse (.failed e)

def client (A : Type) (d : Demand) :
    Client (P := protocol A) (Return := fun _ _ => List A × Stop) where
  V _ _ := State A
  str := fun _ _ => ↾(fun c => match c with
    | .finished xs r => ⟨.inl (xs,r), fun impossible => nomatch impossible⟩
    | .pulling rev => ⟨.inr (), consume d rev⟩)

variable (p : Pull S A) (d : Demand)

abbrev Run := Nat × Outcome (provider p) (client A d) ()

def drive (fuel : Nat) (s : S) (c : State A) : Run p d :=
  advance (provider p) (client A d) (fun _ _ => 1) fuel ⟨(),c,s⟩

def start (fuel : Nat) (s : S) := drive p d fuel s (.pulling [])

def result (n : Nat) (xs : List A) (r : Stop) (t : S) : Run p d :=
  (n,.done ⟨(),(xs,r),t⟩)

def tick (r : Run p d) : Run p d := (1 + r.1,r.2)

theorem poll {s t : S} {reply : Reply A} (h : p s = (reply,t))
    (fuel : Nat) (rev : List A) :
    drive p d (fuel+1) s (.pulling rev) =
      tick p d (drive p d fuel t (consume d rev reply)) := by
  change tick p d (drive p d fuel (p s).2 (consume d rev (p s).1)) = _
  rw [h]

theorem tick_result (n : Nat) (xs : List A) (r : Stop) (s : S) :
    tick p d (result p d n xs r s) = result p d (n+1) xs r s := by
  simp [tick,result,Nat.add_comm]

/-- Every suspended run resumes from its exact accumulator, provider
state and already charged polls. This includes an interrupted final return. -/
theorem split (s : S) (first later : Nat) :
    start p d (first + later) s =
      resume (provider p) (client A d) (fun _ _ => 1) later (start p d first s) :=
  advance_add ..

variable {p d} {s t : S} {n : Nat} {xs : List A} {r : Stop}

theorem Reads.complete (h : Reads p d s n xs r t) (rev : List A) (extra : Nat) :
    drive p d (n+1+extra) s (.pulling rev) = result p d n (rev.reverse ++ xs) r t := by
  induction h generalizing rev with
  | empty step | fault step =>
    rw [Nat.add_right_comm, Nat.add_comm 1 extra, poll _ _ step,List.append_nil]
    rfl
  | first step =>
    rw [Nat.add_right_comm, Nat.add_comm 1 extra, poll _ _ step,← List.reverse_cons]
    rfl
  | progress step _ ih =>
    rw [Nat.add_right_comm,poll _ _ step,consume,ih,tick_result]
  | item step _ ih =>
    rw [Nat.add_right_comm,poll _ _ step,consume,ih,tick_result,
      List.reverse_cons,List.append_assoc,List.singleton_append]

theorem Reads.exact (h : Reads p d s n xs r t) :
    start p d (n+1) s = result p d n xs r t := by
  simpa only [start,List.reverse_nil,List.nil_append,Nat.add_zero] using h.complete [] 0

end Mettapedia.Machines.Cursor.Polling
