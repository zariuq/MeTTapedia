module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ObservedDerivations
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution
public import Mettapedia.GSLT.Compilation.AnswerSearch.Replacement

/-!
# Completed runs of realized equation programs

The hypotheses on an implementation concern clause selection and the
syntax under each local matching environment. They can be proved by
inspection of the equations, without reasoning about recursion. The
conclusions concern completed runs of the PeTTa declarative machine.

These statements are for the pure equation fragment of that machine.
The first-success observation in the streaming machine has a separate
realization. Erasing fault and interruption to an empty answer would
invalidate both readings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution

open Mettapedia.Languages.MeTTa.PeTTa
open CompletedEquations
open SpaceSemantics (Program)

universe u v w z

variable {Q : Type u} {V : Type v} {R : Type w} {C : Type z}
variable {L : Layout Q V} {p : Program} {D : Definition Q V}
variable {q : Q} {w z : World} {b : Multiset V}

theorem source_counts [DecidableEq V] (shape : Implements L p (compile D))
    (inj : Function.Injective L.encode) (h : ReturnsBag L p q w b z) (v : V) :
    let proves := DerivesUsing D (Reported (D.step .written)) (D q) v
    w = z ∧ Finite {t // proves t} ∧ b.count v = Nat.card {t // proves t} ∧
      (v ∈ b ↔ ∃ t, proves t) := by
  obtain ⟨answers,eq⟩ := (shape.bag_iff inj b).mp h
  exact ⟨eq,count_observed D q answers v⟩

/-- The selected calls may be unfolded a different number of times in
different parts of a mutually recursive program. -/
def unfoldCalls : List (Q → Q → Bool) → Equations Q V → Equations Q V
  | [], P => P
  | select :: rest, P => unfoldCalls rest (P.inlineProgram select)

theorem unfolding (passes : List (Q → Q → Bool)) (P : Equations Q V) (o : Order) :
    (unfoldCalls passes P).runs o = P.runs o := by
  induction passes generalizing P with
  | nil => rfl
  | cons _ rest ih => rw [unfoldCalls,ih,Equations.inline_correct]

theorem unfolded_source (passes : List (Q → Q → Bool))
    (shape : Implements L p (unfoldCalls passes (compile D))) (inj : Function.Injective L.encode) :
    ReturnsBag L p q w b z ↔ D.Ends .written q b ∧ w = z := by
  rw [shape.bag_iff inj,Equations.Returns,unfolding,compile_reports]
  rfl

theorem unfolded_counts [DecidableEq V] (passes : List (Q → Q → Bool))
    (shape : Implements L p (unfoldCalls passes (compile D))) (inj : Function.Injective L.encode)
    (h : ReturnsBag L p q w b z) (v : V) :
    let proves := DerivesUsing D (Reported (D.step .written)) (D q) v
    Finite {t // proves t} ∧ b.count v = Nat.card {t // proves t} ∧
      (v ∈ b ↔ ∃ t, proves t) :=
  count_observed D q ((compile_iff ..).mpr ((unfolded_source passes shape inj).mp h).1) v

variable {Q' : Type*} {L' : Layout Q' V} {p' : Program}
    {P : Equations Q V} {P' : Equations Q' V}

/-- An arbitrary *recursive* client using completed bags may change
libraries even if the implementations present different local rows or
private names, or enumerate equal results in a different order. Only
the public questions are compared. -/
theorem replace_modules (a : R → Q) (b' : R → Q')
    (left : Implements L p P) (right : Implements L' p' P')
    (inj : Function.Injective L.encode) (inj' : Function.Injective L'.encode)
    (initial : World)
    (public_eq : ∀ r m, ReturnsBag L p (a r) initial m initial ↔
      ReturnsBag L' p' (b' r) initial m initial)
    (client : C → Code (R ⊕ C) V) (safe : ∀ c, Bags.UsesBags (client c))
    {l : Layout (Q ⊕ C) V} {l' : Layout (Q' ⊕ C) V} {s s' : Program}
    (whole : Implements l s (P.link a client)) (whole' : Implements l' s' (P'.link b' client))
    (read : Function.Injective l.encode) (read' : Function.Injective l'.encode) (c : C) :
    ReturnsBag l s (.inr c) w b z ↔ ReturnsBag l' s' (.inr c) w b z := by
  have exports (r : R) (m : Multiset V) :
      P.Returns .written (a r) m ↔ P'.Returns .written (b' r) m := by
    simpa only [left.bag_iff inj, right.bag_iff inj',and_true] using public_eq r m
  rw [whole.bag_iff read,whole'.bag_iff read',Bags.replace_library P P' a b' _ _ exports client safe]

end Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaExecution
