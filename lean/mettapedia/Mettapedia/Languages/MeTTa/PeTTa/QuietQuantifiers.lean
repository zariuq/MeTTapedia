module

public import Mettapedia.Languages.MeTTa.PeTTa.QuietStreaming
public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietFold

/-!
# Error placement in universal and accumulator queries

PeTTa's predicate is true when it produces a true Boolean answer. A
failure in the expression that supplies the generator is distinct from a
failure of an invoked generator. Moving the former under a quiet wrapper
can yield an unwarranted universal success.

For `foldall`, three choices must be specified independently. They are
the scope of step recovery, the answer committed per step and the order
in which the generator is consumed. The list specialization gives an
exact condition for arbitrary changes of order and first-versus-last
commit. Effects of the generator itself are observable in the full model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.QuietQuantifiers

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.ConstraintTypes (Trace)

variable {W A B F E : Type}

open Quiet (Run Policy Stop)
open Quiet.Fold (Choice)

def allItems (policy : Policy) (test : A → List (Run Atom F E)) (generator : Run A F E) :
    Run Bool F E :=
  Quiet.allPass QuietLists.predicate (fun x => Quiet.invoke policy (test x)) generator

theorem all_items_iff (policy : Policy) (test : A → List (Run Atom F E))
    (generator : Run A F E) :
    Quiet.report (allItems policy test generator) = .done [true] ↔
      generator.terminalFault = none ∧
        ∀ x ∈ generator.answers, Effects.boolean true ∈ (Quiet.invoke policy (test x)).answers := by
  rw [allItems, Quiet.all_true_iff]
  simp [List.any_eq_true, QuietLists.predicate]

/-- Wrapping the computation of the operands changes the scope in which
the error arises. The condition accounts for already produced items. -/
theorem wrapper_iff (policy : Policy) (test : A → List (Run Atom F E))
    (generator : Run A F E) :
    (Quiet.report (allItems policy test (Quiet.quiet generator)) = .done [true] ∧
        Quiet.report (allItems policy test generator) ≠ .done [true]) ↔
      Quiet.raised? generator ≠ none ∧
        ∀ x ∈ generator.answers, Effects.boolean true ∈ (Quiet.invoke policy (test x)).answers := by
  rw [allItems, allItems, Quiet.wrapped_truth_iff]
  simp [List.any_eq_true, QuietLists.predicate]

/-- A direct raise during argument construction cannot be recovered as
a missing generator occurrence. In contrast, the same error arising in
the sole alternative of a dynamically invoked body can be recovered. -/
theorem raised_before_invocation (test : A → List (Run Atom F E)) (error : F) (x : B) :
    let failing : B → List (Run A F E) := fun _ => [.fault (.raised error)]
    let before := Quiet.call .eachScope (.fault (.raised error)) failing
    let inside := Quiet.call .eachScope (Quiet.yields x) failing
    allItems .eachScope test before = .fault (.raised error) ∧
      allItems .eachScope test inside = Quiet.yields true := by
  exact ⟨rfl, rfl⟩

def foldall (choice : Choice) (policy : Policy) (step : A → B → List (Run B F E))
    (gen : Run A F E) (initial : B) : Run B F E :=
  Quiet.Fold.drive choice (fun x b => Quiet.invoke policy (step x b)) gen initial

theorem choice_iff (policy : Policy) (step : A → B → List (Run B F E)) :
    (∀ g b, foldall .first policy step g b = foldall .last policy step g b) ↔
      ∀ a b, Quiet.Fold.Compatible (Quiet.invoke policy (step a b)) :=
  Quiet.Fold.drive_iff _

/-- A finite list of step outcomes may also be empty, in which case
the old accumulator is retained. The observation includes all final states. -/
def pureFold (E F : Type) (choice : Choice) (step : A → B → List B) (xs : List A) (b : B) :
    Run B F E :=
  Quiet.Fold.drive choice (fun a z => Trace.ofAnswers (step a z)) (Trace.ofAnswers xs) b

theorem pure_bag_exact (E F : Type) (step : A → B → List B) :
    (∀ b xs ys, List.Perm xs ys → pureFold E F .first step xs b = pureFold E F .last step ys b) ↔
      (∀ a b, (step a b).head? = (step a b).getLast?) ∧
      (∀ x y b, Quiet.Fold.next step .last y (Quiet.Fold.next step .last x b) =
        Quiet.Fold.next step .last x (Quiet.Fold.next step .last y b)) := by
  rw [← Quiet.Fold.exchange_and_choice]
  simp [pureFold, Quiet.Fold.drive_word, Quiet.yields]

namespace Controls

abbrev Query (A : Type) := Run A Effects.Fault Nat

def alwaysPass (_ : Nat) : List (Query Atom) := [Quiet.yields (Effects.boolean true)]

theorem wrapper_changes_truth :
    let bad : Query Nat := .fault (.raised .zeroDivisor)
    allItems .eachScope alwaysPass bad = .fault (.raised .zeroDivisor) ∧
      allItems .eachScope alwaysPass (Quiet.quiet bad) = Quiet.yields true := by
  exact ⟨rfl, rfl⟩

theorem error_in_predicate :
    let predicate : Nat → List (Query Atom) := fun _ => [.fault (.raised .zeroDivisor)]
    allItems .direct predicate (Quiet.yields 1) = .fault (.raised .zeroDivisor) ∧
      allItems .eachScope predicate (Quiet.yields 1) = Quiet.yields false := by
  exact ⟨rfl, rfl⟩

/-- Each answer of the callback reads the original accumulator for
that item. The last callback answer is not computed from the first. -/
def twoUpdates (x b : Nat) : List (Query Nat) := [Quiet.yields (b+x), Quiet.yields (b+100)]

theorem singleton_choice :
    foldall .first .direct twoUpdates (Quiet.yields 1) 0 = Quiet.yields 1 ∧
    foldall .last .direct twoUpdates (Quiet.yields 1) 0 = Quiet.yields 100 ∧
    foldall .first .direct twoUpdates (Trace.ofAnswers [1,2]) 0 = Quiet.yields 3 ∧
    foldall .last .direct twoUpdates (Trace.ofAnswers [1,2]) 0 = Quiet.yields 200 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem state_after_failure :
    let step : Nat → Nat → List (Query Nat) := fun x b =>
      if x = 0 then [.fault (.raised .zeroDivisor)] else [Quiet.yields (b / x)]
    foldall .first .direct step (Trace.ofAnswers [1,0,2]) 12 = .fault (.raised .zeroDivisor) ∧
      foldall .last .eachScope step (Trace.ofAnswers [1,0,2]) 12 = Quiet.yields 6 := by
  exact ⟨rfl, rfl⟩

theorem order_matters :
    let step : Nat → Nat → List Nat := fun x b => [10*b+x]
    pureFold Nat Effects.Fault .first step [1,2] 0 = Quiet.yields 12 ∧
      pureFold Nat Effects.Fault .last step [2,1] 0 = Quiet.yields 21 := by
  exact ⟨rfl, rfl⟩

theorem skipping_effects :
    let callback : Query Nat := .answer 7 (.effect 1 (Quiet.yields 7))
    Quiet.Fold.commit .first 0 callback = Quiet.yields 7 ∧
      Quiet.Fold.commit .last 0 callback = .effect 1 (Quiet.yields 7) := by
  exact ⟨rfl, rfl⟩

/-- Even equal choices and the same listing need not justify collecting
a producer first. Doing so can move a generator effect before a step. -/
theorem interleaving :
    let g : Query Nat := .answer 1 (.effect 2 .done)
    let step : Nat → Nat → List (Query Nat) := fun x b => [.effect 1 (Quiet.yields (b+x))]
    foldall .last .direct step g 0 = .effect 1 (.effect 2 (Quiet.yields 1)) ∧
      Quiet.collectInto g (fun xs => foldall .last .direct step (Trace.ofAnswers xs) 0) =
        .effect 2 (.effect 1 (Quiet.yields 1)) := by
  exact ⟨rfl, rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.QuietQuantifiers
