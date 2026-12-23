module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

/-!
# Execution and the resources of a live call

Each task carries an address. Only the invocation branch consults that
address. A supplied parameter and decidable equality of the questions
suffice for the evaluator. The bound counts primitive operations and
branch tests on that input. Finding a parameter, the work inside an
entry, and the cost of substitution and equality are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

variable {T O P Q Y S G : Type}
  (inspect : View Q Y S) (s : Access.Readout (T ⊕ Row O P Q Y S) O G)

section DecidableQueries

variable [DecidableEq Q]

def compute : Machine (Ops O P Q Y S G (T ⊕ Row O P Q Y S)) := fun op =>
  match op with
  | .slot => fun i => some (s.slot i)
  | .region => fun r => some (s.region r)
  | .knowledge => fun _ => some s.knowledge
  | .call .start => fun a => beginAt inspect a.1 a.2
  | .call .read => read
  | .call .specialize => fun a => some (specialize a.1 a.2)
  | .call .agree => fun a => if a.1 = a.2 then some PUnit.unit else none
  | .call .resume => fun r => some (resume r)

theorem implements {A B : Type} (op : Ops O P Q Y S G (T ⊕ Row O P Q Y S) A B) (x : A) (y : B) :
    compute inspect s op x = some y ↔ Access.meaning (service inspect) s op x y := by
  cases op with
  | slot | region | knowledge => exact Option.some.injEq _ _ |>.to_iff
  | call c => cases c <;> simp [compute,Access.meaning,service]

def run (input : Args O P) :=
  (body O P Q Y S G _).run (compute inspect s) input

theorem correct (i o : O) (arg : Option P) (j : O) (z : S) :
    (run inspect s (i,o,arg)).1 = some (j,z) ↔ Selected inspect s.slot (i,o,arg) j z := by
  rw [← eval_iff]
  exact Body.correct _ _ (fun _ => true) (fun op _ a b => implements inspect s op a b)
    _ rfl _ _

theorem bound (input : Args O P) : (run inspect s input).2 ≤ 8 :=
  Body.cost _ _ _

/-- An unrelated edit, even an edit at the book address, has no
bearing on this branch. -/
theorem local_step {i j : O} (o : O) {x z : S}
    (task : s.slot i = some (.inr (.task j x))) (h : inspect x = some (.inr z)) :
    run inspect s (i,o,none) = (some (j,z),3) := by
  simp [run,body,Body.run,compute,Expr.get,task,beginAt,h,decideAt]

theorem asked {i j : O} (o : O) {x : S} {q : Q} {k : Y → S} {b : Book P Q Y} (p : P)
    (task : s.slot i = some (.inr (.task j x))) (h : inspect x = some (.inl (q,k)))
    (lib : s.slot j = some (.inr (.library b))) :
    run inspect s (i,o,some p) =
      if q = (b p).1 then (some (j,k (b p).2),8) else (none,7) := by
  by_cases eq : q = (b p).1 <;>
    simp [run,body,Body.run,compute,Expr.get,task,beginAt,h,decideAt,lib,read,specialize,eq,resume]

theorem lost_book {i j : O} (o : O) {x : S} {q : Q} {k : Y → S} (p : P)
    (task : s.slot i = some (.inr (.task j x))) (h : inspect x = some (.inl (q,k)))
    (gone : s.slot j = none) : run inspect s (i,o,some p) = (none,5) := by
  simp [run,body,Body.run,compute,Expr.get,task,beginAt,h,decideAt,gone,read]

end DecidableQueries

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
