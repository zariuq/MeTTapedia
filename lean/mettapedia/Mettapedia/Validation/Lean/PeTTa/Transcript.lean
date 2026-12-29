module

public import Mettapedia.Validation.Lean.PeTTa.Replay
public import Mathlib.Logic.Relation

/-!
# A single pass through the messages of a Lean proof

The input records belong to the receiving checker. The second stream
can supply only the next witness. A step takes a record, asks for a
message, or closes a declaration. The two inputs need no indexing or
advance division into blocks. A complete transcript must have no
residual messages, even after the last declaration has been settled.

The file and the messages here have already been decoded. The result
relates the protocol to Reads and Session for arbitrary kernel programs.
It does not assume that a program proves its own soundness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Transcript

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (Invokes Aligned)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

inductive Cursor where
  | rows (s : State) (records messages : List Atom) (count : Nat)
  | ask (s : State) (question : Atom) (records messages : List Atom) (count : Nat)

inductive Step (p : Program) (policy : Atom) : Cursor → Cursor → Prop
  | store {s u : State} {r : Atom} {rs ws : List Atom} {n : Nat} :
      Invokes p s "kernel:hear" [record r] u [stored] →
      Step p policy (.rows s (r :: rs) ws n) (.rows u rs ws n)
  | request {s u : State} {r goal : Atom} {rs ws : List Atom} {n : Nat} :
      Invokes p s "kernel:hear" [record r] u [goal] → goal ≠ stored →
      Step p policy (.rows s (r :: rs) ws n) (.ask u goal rs ws n)
  | issue {s u : State} {goal w reply : Atom} {mode : Response}
      {rs ws : List Atom} {n : Nat} :
      goal ≠ accepted → route w = some mode → Invokes p s "kernel:hear-with" [policy,w] u [reply] →
      Step p policy (.ask s goal rs (w :: ws) n) (.ask u (mode.next goal reply) rs ws n)
  | close {s : State} {rs ws : List Atom} {n : Nat} :
      Step p policy (.ask s accepted rs ws n) (.rows s rs ws (n+1))

abbrev Run (p : Program) (policy : Atom) := Relation.ReflTransGen (Step p policy)

variable {p : Program} {policy goal : Atom} {s t : State} {rs ws extra : List Atom}
  {n : Nat} {first last : Cursor}

/-- Each step consumes at least one unit of the two finite inputs or
discharges the one pending question. This says nothing about the time
needed by the kernel for an individual invocation. -/
def remaining : Cursor → Nat
  | .rows _ rows messages _ => 2 * rows.length + messages.length
  | .ask _ _ rows messages _ => 2 * rows.length + messages.length + 1

theorem decreases (step : Step p policy first last) : remaining last < remaining first := by
  cases step <;> simp only [remaining, List.length_cons] <;> omega

theorem terminates (p : Program) (policy : Atom) :
    WellFounded (fun a b => Step p policy b a) :=
  Subrelation.wf (fun h => decreases h) (measure remaining).wf

theorem one (answers : Settles p policy s goal ws t) (rs extra : List Atom) (k : Nat) :
    Run p policy (.ask s goal rs (ws ++ extra) k) (.rows t rs extra (k+1)) := by
  induction answers with
  | done => exact .single .close
  | forward pending mode call _ ih => exact ih.head (.issue pending mode call)

theorem supply (read : Reads p policy s rs ws n t) (extra : List Atom) (k : Nat) :
    Run p policy (.rows s rs (ws ++ extra) k) (.rows t [] extra (k+n)) := by
  induction read generalizing k with
  | endFile => exact .refl
  | store call _ ih => exact (ih k).head (.store call)
  | declare call pending answer _ ih =>
    rw [List.append_assoc, Nat.add_succ, ← Nat.succ_add]
    exact ((one answer _ _ k).trans (ih (k+1))).head (.request call pending)

/-- A possible continuation at a row boundary. The delivered prefix
and the number of further declarations are existential. -/
def Rest (p : Program) (policy : Atom) (t : State) (extra : List Atom) (n : Nat)
    (s : State) (rs ws : List Atom) (k : Nat) : Prop :=
  ∃ segment m, ws = segment ++ extra ∧ k + m = n ∧ Reads p policy s rs segment m t

def Continues (p : Program) (policy : Atom) (t : State) (extra : List Atom) (n : Nat) :
    Cursor → Prop
  | .rows s rs ws k => Rest p policy t extra n s rs ws k
  | .ask s q rs ws k => ∃ v segment more, ws = segment ++ more ∧
      Settles p policy s q segment v ∧ Rest p policy t extra n v rs more (k+1)

theorem before (step : Step p policy first last) (h : Continues p policy t extra n last) :
    Continues p policy t extra n first := by
  cases step with
  | store call =>
    obtain ⟨segment, m, eq, count, reads⟩ := h
    exact ⟨segment, m, eq, count, .store call reads⟩
  | request call pending =>
    obtain ⟨v, part, more, eq, answer, tail, m, ends, count, reads⟩ := h
    exact ⟨part ++ tail, m+1, by rw [eq, ends, List.append_assoc], by omega,
      .declare call pending answer reads⟩
  | @issue _ _ _ w _ _ _ _ _ pending mode call =>
    obtain ⟨v, part, more, eq, answer, next⟩ := h
    exact ⟨v, w :: part, more, by rw [eq, List.cons_append], .forward pending mode call answer, next⟩
  | close => exact ⟨_, [], _, rfl, .done _, h⟩

theorem recover (run : Run p policy first (.rows t [] extra n)) :
    Continues p policy t extra n first := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], 0, rfl, rfl, .endFile t⟩
  | head step _ ih => exact before step ih

theorem prefix_iff :
    Run p policy (.rows s rs ws 0) (.rows t [] extra n) ↔
      ∃ used, ws = used ++ extra ∧ Reads p policy s rs used n t := by
  constructor
  · intro run
    obtain ⟨used, m, cut, count, read⟩ := recover run
    rw [Nat.zero_add] at count
    exact ⟨used, cut, count ▸ read⟩
  · rintro ⟨used, rfl, read⟩
    simpa using supply read extra 0

theorem complete_iff :
    Run p policy (.rows s rs ws 0) (.rows t [] [] n) ↔ Reads p policy s rs ws n t := by
  simp [prefix_iff]

/-- At the document boundary, a complete stream gives the same
verified dialogue and the same assumptions as the list protocol. -/
theorem replay {began initial final : State} {header startup : Atom} {assumptions : Option Atom}
    (source : ReplayCode p) (aligned : Aligned s tables) (recognized : Recognized policy)
    (start : Invokes p s "kernel:start" [] began [startup])
    (format : Invokes p began "check:header" [header] initial [Effects.boolean true])
    (run : Run p policy (.rows initial rs ws 0) (.rows final [] [] n))
    (endFile : DocumentEnd p final rs n t (verified n assumptions)) :
    Replay p policy s (header :: rs) ws t n assumptions := by
  apply Session.replay source aligned
  have checked := Session.checked (rest := []) recognized start format
    (complete_iff.mp run) endFile
  simpa only [List.append_nil] using checked

theorem empty : Run p policy (.rows s [] [] 0) (.rows s [] [] 0) := .refl

theorem trailing (w : Atom) : ¬ Run p policy (.rows s [] (w :: ws) 0) (.rows t [] [] n) := by
  rw [complete_iff]
  intro h
  cases h

theorem truncated (pending : goal ≠ accepted) :
    ¬ Step p policy (.ask s goal rs [] n) last := by
  intro h
  cases h
  exact pending rfl

end Mettapedia.Validation.Lean.PeTTa.Transcript
