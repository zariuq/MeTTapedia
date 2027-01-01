module

public import Mettapedia.GSLT.Compilation.BottomUp.ResultExclusion

/-!
# Changing the input while revisiting a judgment

Calling the same function on another constructor is a real case.
A summary shared by the two calls needs the terminal of the second.
On a true cycle a requested result may indeed be impossible, yet the
caller cannot report completed absence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Shapes.Controls

open AnswerSearch

inductive Request where
  | start | next | never
  deriving DecidableEq

inductive FunctionName where
  | p | endless
  deriving DecidableEq

def name : Request → FunctionName
  | .start | .next => .p
  | .never => .endless

def program : Equations Request Bool
  | .start => .call .next
  | .next => .quote true
  | .never => .call .never

def precise (want : Bool) : Summary Request Bool Request where
  key q := q
  accepts x := x = want
  hit q := q = .next ∧ want = true
  calls
    | .start => [.next]
    | .next => []
    | .never => [.never]

theorem precise_ok (want : Bool) (q : Request) :
    Accounts (precise want) q (program q) := by
  cases q with
  | next => exact .value fun h => ⟨rfl, h.symm⟩
  | _ => exact .ask List.mem_cons_self

/-- Two distinct keys are expanded. -/
theorem checked (want : Bool) :
    Discovery.Run Eq (precise want).calls [] [.start] (.made [.next,.start]) 2 := by
  apply Discovery.Run.expand (by simp) (by simp)
  apply Discovery.Run.expand (by decide) (by simp)
  exact .done

theorem absent_value (o : Order) (r : Report Bool) (seen : program.runs o .start r) :
    false ∉ r.visible := by
  intro present
  have summary (q) : Accounts (precise false) ((precise false).key q) (program q) :=
    precise_ok false q
  exact prune summary (checked false) (by simp [precise]) List.mem_cons_self seen false present rfl

theorem actual (o : Order) : program.runs o .start (.done [true]) := by
  rw [Equations.unfold_at,program,Code.eval]
  right
  rw [Equations.unfold_at,program,Code.eval]
  exact .inr rfl

/-- A coarse judgment key can be sound, but a cycle check by that
key must include all possible terminal results at the key. -/
def coarse (includeNext : Bool) : Summary Request Bool FunctionName where
  key := name
  accepts x := x = true
  hit k := k = .p ∧ includeNext = true
  calls k := [k]

theorem coarse_ok_iff (keep : Bool) :
    (∀ q, Accounts (coarse keep) (name q) (program q)) ↔ keep = true := by
  constructor
  · intro admits
    have result := visible (s := coarse keep) (program := program) admits .written
      .start (.done [true]) (actual .written) true List.mem_cons_self rfl
    obtain ⟨_,_,_,included⟩ := (May.iff_reached ..).mp result
    exact included
  · rintro rfl q
    cases q with
    | next => exact .value fun _ => ⟨rfl,rfl⟩
    | _ => exact .ask List.mem_cons_self

theorem cyclic (o : Order) (xs : List Bool) :
    ¬ program.runs o .never (.done xs) := by
  let allowed : Replies Request Bool := fun q r => q = .never → r = .more []
  have only : program.runs o ≤ allowed := by
    refine Reported.least (D := allowed) (by simp [allowed]) ?_
    rintro ρ smaller _ r used rfl
    cases used with
    | inl start => exact start
    | inr sub => exact smaller _ r sub rfl
  exact fun h => by cases only _ _ h rfl

theorem no_shortcut (o : Order) :
    (∀ r, program.runs o .never r → true ∉ r.visible) ∧
    ¬ Search.bind (program.runs o .never) (fun _ => Search.exactList ([] : List Bool))
        (.done []) ∧ (Code.empty (Q := Request) (V := Bool)).eval o (program.runs o) (.done []) := by
  refine ⟨?_,?_,.inr rfl⟩
  · intro r seen h
    have all (q) : Accounts (precise true) ((precise true).key q) (program q) :=
      precise_ok true q
    have stuck := visible all o .never r seen true h rfl
    have wrong := stuck.least (may := fun q => q ≠ .never)
      (by simp [precise]) (by intro k m mem; cases k <;> simp [precise] at *; grind)
    exact wrong rfl
  · intro finished
    obtain ⟨xs,observed,_⟩ := Search.bind_done.mp finished
    exact cyclic o xs observed

end Mettapedia.GSLT.Compilation.BottomUp.Shapes.Controls
