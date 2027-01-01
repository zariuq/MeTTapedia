module

public import Mettapedia.Machines.SliceRepair

/-!
# Paying for a prepared region one live turn at a time

A preparation at one store is a prediction. Each grant comes with
the store visible when that turn is actually served. Other workers
may have changed it between grants. A checkpoint sees the residual,
the debit and the reads so far. The trace below is mathematical data,
not a requirement to record every instruction in production.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.AdaptiveSlice.Machine

open ReadOnlyQuery

variable {I S K V : Type} (M : Machine I S K V)

/-- No grant means no observation. A finality probe can read the
store even though it cannot advance and pays no transition charge. -/
def turns : List (K → V) → S → List (Attempt S K V)
  | [], _ => []
  | σ :: more, s =>
      let a := run σ (M.advance s)
      a :: match a.answer with
        | none => []
        | some t => turns more t

theorem turns_take (stores : List (K → V)) (s : S) (n : Nat) :
    (M.turns stores s).take n = M.turns (stores.take n) s := by
  induction n generalizing stores s with
  | zero => simp [turns]
  | succ n ih =>
    cases stores with
    | nil => simp [turns]
    | cons σ more =>
      rw [turns,List.take_succ_cons,List.take_succ_cons,turns]
      cases (run σ (M.advance s)).answer <;> simp [ih]

/-- At each scheduled turn, check only the reads of that very turn.
No future read constrains an earlier store. -/
def Timely : List (Attempt S K V) → List (K → V) → Prop
  | [], _ | _, [] => True
  | a :: rest, σ :: more => Agrees σ a.reads ∧ Timely rest more

theorem timely_iff (base : K → V) (stores : List (K → V)) (s : S) :
    Timely (M.record base stores.length s) stores ↔
      M.record base stores.length s = M.turns stores s := by
  induction stores generalizing s with
  | nil => simp [record,turns,Timely]
  | cons σ more ih =>
    rw [List.length_cons,record,turns,Timely,List.cons.injEq]
    constructor
    · rintro ⟨hit,rest⟩
      have same := run_eq_of_agrees base σ (M.advance s) hit
      rw [same]
      cases ha : (run base (M.advance s)).answer with
      | none => exact ⟨rfl,rfl⟩
      | some t =>
        rw [ha] at rest
        exact ⟨rfl, (ih t).mp rest⟩
    · rintro ⟨same,rest⟩
      refine ⟨by rw [same]; exact run_agrees _ _,?_⟩
      rw [← same] at rest
      cases ha : (run base (M.advance s)).answer with
      | none => exact True.intro
      | some t =>
        rw [ha] at rest
        exact (ih t).mpr rest

/-- A stable preparation can be deoptimized at any granted prefix
by evaluating a bounded slice at its original store. -/
theorem checkpoint (base : K → V) (stores : List (K → V)) (s : S)
    (ok : Timely (M.record base stores.length s) stores) (n : Nat) :
    M.observe base (min n stores.length) s =
      summarize s (M.turns (stores.take n) s) := by
  rw [← summarize_record, ← turns_take, ← (M.timely_iff base stores s).mp ok,
    ← M.record_take base (Nat.min_le_right n stores.length)]
  have len : (M.record base stores.length s).length ≤ stores.length := by
    rw [record_length]
    exact Nat.min_le_left _ _
  rcases le_total n stores.length with short | long
  · rw [min_eq_left short]
  · rw [min_eq_right long, List.take_of_length_le len, List.take_of_length_le (len.trans long)]

/-- Use only the offered grants, even if preparation looked further.
At the first changed dependency, resume the ordinary machine in the
current world with the state already earned. -/
def serve [DecidableEq V] :
    List (K → V) → S → List (Attempt S K V) → List (Attempt S K V)
  | [], _, _ => []
  | σ :: more, s, [] => M.turns (σ :: more) s
  | σ :: more, s, a :: rest =>
      if checkReads σ a.reads then
        a :: match a.answer with
          | none => []
          | some t => serve more t rest
      else M.turns (σ :: more) s

theorem serve_exact [DecidableEq V] (base : K → V) (stores : List (K → V))
    (s : S) (cap : Nat) :
    M.serve stores s (M.record base cap s) = M.turns stores s := by
  induction stores generalizing s cap with
  | nil => rfl
  | cons σ more ih =>
    cases cap with
    | zero => rfl
    | succ cap =>
      rw [record,serve]
      split
      · rename_i hit
        rw [turns,run_eq_of_agrees base σ _ ((checkReads_iff _ _).mp hit)]
        cases (run base (M.advance s)).answer <;> simp [ih]
      · rfl

namespace Controls

inductive Phase where
  | first
  | second (old : Bool)
  | result (changed : Bool)
  deriving DecidableEq

open Phase

/-- Two uses of one helper. A visible edit occurs between them. -/
def compare : Machine Unit Phase Unit Bool where
  start _ := first
  advance
    | first => .read () fun b => .pure (some (second b))
    | second b => .read () fun c => .pure (some (result (b != c)))
    | result _ => .pure none

def before (_ : Unit) := false
def after (_ : Unit) := true

/-- The two prices and the key sequence are identical. Running ahead
in the old world or replaying from scratch in the new world loses the
change. The mixed schedule requires both observations. -/
theorem equal_price_wrong_answer :
    let actual := summarize first (compare.turns [before,after] first)
    let early := compare.observe before 2 first
    let late := compare.observe after 2 first
    actual.answer = (result true,2) ∧ early.answer = (result false,2) ∧
    late.answer = (result false,2) ∧
    actual.reads.map Prod.fst = early.reads.map Prod.fst ∧
    actual.reads.map Prod.fst = late.reads.map Prod.fst := by decide

theorem changed_then_restored :
    ¬ Timely (compare.record before 3 first) [before,after,before] := by
  intro valid
  have wrong := (compare.timely_iff before [before,after,before] first).mp valid
  have := congrArg (fun rs => (summarize first rs).answer) wrong
  contradiction

end Controls

#print axioms timely_iff
#print axioms checkpoint
#print axioms serve_exact
#print axioms Controls.equal_price_wrong_answer

end Mettapedia.Machines.AdaptiveSlice.Machine
