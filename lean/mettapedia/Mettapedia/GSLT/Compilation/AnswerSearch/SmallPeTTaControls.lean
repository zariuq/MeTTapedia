module

public import Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa

/-!
# Controls for the eleven-inference Small PeTTa definition

Each computation below is justified in the source and carried through
the general theorem to the actual PeTTa run judgment. The absence of a
completed run for the recursive term goes in the opposite direction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Eval (Control clauses)
open CompletedEquations

universe u v
variable {Q : Type u} {V : Type v}
open PeTTaExecution

variable {swap : Bool} {q a b c x : Term} {xs ys : List Term}

def reports (swap : Bool) : Replies Term Term :=
  Reported (Definition.step (value swap) .written)

def AnswersTo (swap : Bool) (q : Term) (xs : List Term) : Prop :=
  reports swap q (.done xs)

theorem AnswersTo.yields (h : AnswersTo swap q xs) :
    Yields (program swap) (layout.request (program swap) q) (xs.map encode) := by
  apply (implements swap).forward
  rw [compile_reports]
  exact h

theorem AnswersTo.returns (h : AnswersTo swap q xs) (w : World) :
    ReturnsBag layout (program swap) q w xs w :=
  (bag_iff swap q w w xs).mpr ⟨⟨xs, h, rfl⟩, rfl⟩

private theorem answer (h : (value swap q).read .written (reports swap) (.done xs)) :
    AnswersTo swap q xs :=
  .step (ρ := reports swap) (fun _ _ h => h) h

theorem literal_yes : AnswersTo swap .yes [.yes] := answer (Or.inr rfl)
theorem literal_no : AnswersTo swap .no [.no] := answer (Or.inr rfl)
theorem literal_red : AnswersTo swap .red [.red] := answer (Or.inr rfl)
theorem literal_blue : AnswersTo swap .blue [.blue] := answer (Or.inr rfl)
theorem held : AnswersTo swap (.quote a) [a] := answer (Or.inr rfl)
theorem no_answer : AnswersTo swap .none [] := answer (Or.inr rfl)

private theorem ask_answers (h : AnswersTo swap q xs) :
    (ask q).read .written (reports swap) (.done xs) := by
  refine Search.bind_done.mpr ⟨xs, Or.inr h, ?_⟩
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ⟨[x], xs, Or.inr rfl, ih, rfl⟩

private theorem use_one {k : Term → Clause Term Term} (h : AnswersTo swap q [x])
    (next : (k x).read .written (reports swap) (.done xs)) :
    (Clause.use q k).read .written (reports swap) (.done xs) :=
  Search.bind_done.mpr ⟨[x], Or.inr h, ⟨xs, [], next, rfl, by simp⟩⟩

theorem evaluated (h : AnswersTo swap a xs) : AnswersTo swap (.eval (.quote a)) xs :=
  answer (use_one (k := ask) held (ask_answers h))

theorem chosen (test : AnswersTo swap c [.yes])
    (h : AnswersTo swap (if swap then b else a) xs) : AnswersTo swap (.cond c a b) xs := by
  have yes : (guardYes c (if swap then b else a)).read .written (reports swap) (.done xs) := by
    apply use_one test
    simpa using ask_answers h
  have other : (guardOther c (if swap then a else b)).read .written (reports swap) (.done []) := by
    apply use_one test
    exact Or.inr rfl
  exact answer (Or.inl ⟨xs, [], yes, other, by simp⟩)

theorem other (test : AnswersTo swap c [x]) (nontrue : x ≠ .yes)
    (h : AnswersTo swap (if swap then a else b) xs) : AnswersTo swap (.cond c a b) xs := by
  have yes : (guardYes c (if swap then b else a)).read .written (reports swap) (.done []) := by
    apply use_one test
    simp [nontrue, Clause.read, Search.start, Search.exactList]
  have no : (guardOther c (if swap then a else b)).read .written (reports swap) (.done xs) := by
    apply use_one test
    simpa [nontrue] using ask_answers h
  exact answer (Or.inl ⟨[], xs, yes, no, rfl⟩)

theorem both (left : AnswersTo swap a xs) (right : AnswersTo swap b ys) :
    AnswersTo swap (.either a b) (xs ++ ys) :=
  answer (Or.inl ⟨xs, ys, ask_answers left, ask_answers right, rfl⟩)

theorem loop_never_ends : ¬ AnswersTo swap .loop xs := by
  let safe : Replies Term Term := fun q r => q = .loop → ∀ vs, r ≠ .done vs
  have noLoop : reports swap ≤ safe := by
    refine Reported.least (fun _ _ _ h => by cases h) ?_
    rintro ρ smaller _ _ body rfl vs rfl
    obtain ⟨ys, askLoop, _⟩ := Search.bind_done.mp body
    rcases askLoop with bad | child
    · cases bad
    · exact smaller _ _ child rfl ys rfl
  intro h
  exact noLoop _ _ h rfl xs rfl

theorem loop_never_completes (w z : World) (out : Answers) :
    ¬ Completes (program swap) (layout.request (program swap) .loop) w out z := by
  intro done
  obtain ⟨xs, h, _, _⟩ := (implements swap).reflect done
  rw [compile_reports] at h
  exact loop_never_ends h

theorem duplicate_has_two_proofs :
    Nat.card { t // Derives (value swap) (value swap (.either .red .red)) .red t } = 2 := by
  have run := both (literal_red (swap := swap)) literal_red
  have multiplicity := count swap (run.returns ⟨Effects.empty, [], []⟩) .red
  rw [← multiplicity.2, Multiset.coe_count]
  decide

theorem duplicate : Yields (program swap)
    (layout.request (program swap) (.either .red .red)) [encode .red, encode .red] :=
  (both literal_red literal_red).yields

theorem true_skips_loop : Yields (program false)
    (layout.request (program false) (.cond .yes .blue .loop)) [encode .blue] :=
  (chosen (a := .blue) (b := .loop) (literal_yes (swap := false)) literal_blue).yields

theorem nontrue_skips_loop : Yields (program false)
    (layout.request (program false) (.cond .red .loop .blue)) [encode .blue] :=
  (other (a := .loop) (b := .blue) (literal_red (swap := false)) (by decide) literal_blue).yields

theorem hold_loop : Yields (program swap)
    (layout.request (program swap) (.quote .loop)) [encode .loop] :=
  (held (a := .loop) (swap := swap)).yields

theorem exchange_changes_result :
    let q := Term.eval (.quote (.cond .yes .red .blue))
    Yields (program false) (layout.request (program false) q) [encode .red] ∧
    Yields (program true) (layout.request (program true) q) [encode .blue] ∧
    ¬ Yields (program true) (layout.request (program true) q) [encode .red] := by
  have orig := evaluated (chosen (a := .red) (b := .blue) (literal_yes (swap := false)) literal_red)
  have change := evaluated (chosen (a := .red) (b := .blue) (literal_yes (swap := true)) literal_blue)
  refine ⟨orig.yields, change.yields, ?_⟩
  intro wrong
  have bad := change.yields.unique wrong
  simp [encode] at bad

end Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa.Controls
