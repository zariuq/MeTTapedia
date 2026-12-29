module

public import Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTaSharing
public import Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTaControls

/-!
# One PeTTa conditional for two source inferences

The two clauses for `If` are replaced by one equation. Its body runs one
condition producer under PeTTa's native branch frame. The remaining nine
equations and every calling convention are unchanged. The resulting program
preserves the full source bag for every closed term, including multiplicity
and the distinction between divergence and an empty answer. Its ordering
can differ from that of the eleven-equation program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa.SharedProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Eval (Control clauses)
open CompletedEquations

universe u v
variable {Q : Type u} {V : Type v}
open PeTTaExecution Sharing

def combined (swap : Bool) : Atom :=
  branch (receive (.var (if swap then "b" else "a")))
    (receive (.var (if swap then "a" else "b")))

def shared (swap : Bool) : Program := programWith [combined swap]

theorem equation_counts (swap : Bool) :
    (program swap).equations.length = 11 ∧ (shared swap).equations.length = 10 :=
  ⟨rfl, rfl⟩

theorem implements_shared (swap : Bool) : Implements layout (shared swap) (compile (sharedValue swap)) := by
  unfold shared sharedValue
  apply implements_with
  intro c a b
  refine .one (.branch (invoke_var rfl) (fun v => ?_))
  cases v <;> cases swap <;> exact receive_correct (invoke_var rfl) rfl

theorem shared_bag_iff (swap : Bool) (q : Term) (w z : World) (m : Multiset Term) :
    ReturnsBag layout (shared swap) q w m z ↔ (value swap).Ends .written q m ∧ w = z := by
  rw [compiled_bag_iff (implements_shared swap) encode_injective, share_iff]

theorem same_bag (swap : Bool) (q : Term) (w z : World) (m : Multiset Term) :
    ReturnsBag layout (program swap) q w m z ↔ ReturnsBag layout (shared swap) q w m z :=
  (bag_iff swap q w z m).trans (shared_bag_iff swap q w z m).symm

/-- Count derivations of the original two source inferences, not the
number of times the shared condition happened to execute. -/
theorem shared_count (swap : Bool) {q : Term} {w z : World} {m : Multiset Term}
    (run : ReturnsBag layout (shared swap) q w m z) (v : Term) :
    Finite {t // Derives (value swap) (value swap q) v t} ∧
      m.count v = Nat.card {t // Derives (value swap) (value swap q) v t} :=
  count swap ((same_bag swap q w z m).mpr run) v

theorem singleton {swap : Bool} {q v : Term} (h : Controls.AnswersTo swap q [v]) :
    Yields (shared swap) (layout.request (shared swap) q) [encode v] := by
  have source := ((shared_bag_iff swap q _ _ _).mp
    ((same_bag swap q _ _ _).mp (h.returns ⟨Effects.empty, [], []⟩))).1
  obtain ⟨ys, trace, eq⟩ := (share_iff swap q _).mp source
  have same : ys = [v] := by simpa [Multiset.coe_singleton] using eq
  subst ys
  have running : (compile (sharedValue swap)).runs .written q (.done [v]) := by
    rw [compile_reports]
    exact trace
  exact (implements_shared swap).forward running

/-- Both true and non-true conditions skip an unbounded branch. -/
theorem skip_unused :
    Yields (shared false) (layout.request (shared false) (.cond .yes .blue .loop)) [encode .blue] ∧
    Yields (shared false) (layout.request (shared false) (.cond .red .loop .blue)) [encode .blue] := by
  exact ⟨singleton (Controls.chosen (a := .blue) (b := .loop)
            (Controls.literal_yes (swap := false)) Controls.literal_blue),
    singleton (Controls.other (a := .loop) (b := .blue)
            (Controls.literal_red (swap := false)) (by decide) Controls.literal_blue)⟩

theorem exchange_changes_result :
    let q := Term.cond .yes .red .blue
    Yields (shared false) (layout.request (shared false) q) [encode .red] ∧
    Yields (shared true) (layout.request (shared true) q) [encode .blue] :=
  ⟨singleton (Controls.chosen (a := .red) (b := .blue)
            (Controls.literal_yes (swap := false)) Controls.literal_red),
   singleton (Controls.chosen (a := .red) (b := .blue)
            (Controls.literal_yes (swap := true)) Controls.literal_blue)⟩

/-! ## Exact observation boundary -/

def mixed := Term.cond (.either .no .yes) .red .blue

private def reads (D : Definition Term Term) := Reported (Definition.step D .written)

private theorem leaves (D : Definition Term Term)
    (red : D .red = .give .red) (blue : D .blue = .give .blue)
    (pos : D .yes = .give .yes) (neg : D .no = .give .no)
    (pair : D (.either .no .yes) = .alt (ask .no) (ask .yes)) :
    reads D (.either .no .yes) (.done [.no, .yes]) ∧
    (ask .red).read .written (reads D) (.done [.red]) ∧
    (ask .blue).read .written (reads D) (.done [.blue]) := by
  have leaf (a : Term) (eq : D a = .give a) : (ask a).read .written (reads D) (.done [a]) := by
    have report : reads D a (.done [a]) := by
      apply Reported.step (ρ := reads D) (fun _ _ h => h)
      rw [Definition.step, eq]
      exact Or.inr rfl
    exact Search.bind_done.mpr ⟨[a], Or.inr report, ⟨[a], [], Or.inr rfl, rfl, rfl⟩⟩
  refine ⟨?_, leaf .red red, leaf .blue blue⟩
  apply Reported.step (ρ := reads D) (fun _ _ h => h)
  rw [Definition.step, pair]
  exact Or.inl ⟨[.no], [.yes], leaf .no neg, leaf .yes pos, rfl⟩

theorem before_sharing :
    Yields (program false) (layout.request (program false) mixed) [encode .red, encode .blue] := by
  obtain ⟨c, a, b⟩ := leaves (value false) rfl rfl rfl rfl rfl
  have first : (guardYes (.either .no .yes) .red).read .written (reads (value false))
      (.done [.red]) :=
    Search.bind_done.mpr ⟨[.no, .yes], Or.inr c,
      ⟨[], [.red], Or.inr rfl, ⟨[.red], [], a, rfl, rfl⟩, rfl⟩⟩
  have second : (guardOther (.either .no .yes) .blue).read .written (reads (value false))
      (.done [.blue]) :=
    Search.bind_done.mpr ⟨[.no, .yes], Or.inr c,
      ⟨[.blue], [], b, ⟨[], [], Or.inr rfl, rfl, rfl⟩, rfl⟩⟩
  have run : Controls.AnswersTo false mixed [.red, .blue] :=
    Reported.step (ρ := reads (value false)) (fun _ _ h => h) (q := mixed)
      (Or.inl ⟨[.red], [.blue], first, second, rfl⟩)
  exact run.yields

theorem after_sharing :
    Yields (shared false) (layout.request (shared false) mixed) [encode .blue, encode .red] := by
  obtain ⟨c, a, b⟩ := leaves (sharedValue false) rfl rfl rfl rfl rfl
  have run : (compile (sharedValue false)).runs .written mixed (.done [.blue, .red]) := by
    rw [compile_reports]
    apply Reported.step (ρ := reads (sharedValue false)) (fun _ _ h => h)
    exact Search.bind_done.mpr ⟨[.no, .yes], Or.inr c,
      ⟨[.blue], [.red], b, ⟨[.red], [], a, rfl, rfl⟩, rfl⟩⟩
  exact (implements_shared false).forward run

/-- A caller observing the first result can distinguish the programs. -/
theorem cannot_preserve_order :
    ¬ Yields (shared false) (layout.request (shared false) mixed) [encode .red, encode .blue] := by
  intro same
  have swapped := after_sharing.unique same
  simp [encode] at swapped

end Mettapedia.GSLT.Compilation.AnswerSearch.SmallPeTTa.SharedProgram
