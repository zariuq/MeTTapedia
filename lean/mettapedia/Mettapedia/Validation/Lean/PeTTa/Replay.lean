module

public import Mettapedia.Validation.Lean.PeTTa.Names

/-!
# Replay of a decoded Lean export

A successful run on either execution model leaves a trace from the same
fresh tables. Every record is processed. The witnesses used form a prefix
of those offered. A zero count requires a valid header with no records.
The final names are the complete readout of the assumptions table.

This result concerns the dialogue with the kernel. Inferring the logical
meaning of the entries subsequently requires invariants for the equations
that update the tables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


open Serial (Aligned Invokes)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)

structure ReplayCode (p : Program) : Prop where
  start : checksStart p = true
  header : HeaderCode p
  answer : ResponseCode p
  spelling : NameCode p

/-- The state after the last source record is the final state observed by
the caller. Reading out the assumptions has no effects. -/
inductive Replay (p : Program) (policy : Atom) (s : State) :
    List Atom → List Atom → State → Nat → Option Atom → Prop
  | file {header : Atom} {rs used rest : List Atom} {initial t : State} {n : Nat}
      {names : List (List Atom)} :
      Recognized policy → Initial (restart s) →
      Selected p (restart s) header initial →
      (∀ a ∈ rs, isGroundAtom a = true) →
      (∀ w ∈ used, isGroundAtom w = true ∧ (route w).isSome) →
      Reads p policy initial rs used n t →
      (n = 0 → rs = [] ∧ names = []) →
      t.cells "&kernel:asked" = some (.symbol "Nothing") →
      List.Forall₂ (Spells t) (idsAt t) names →
      Replay p policy s (header :: rs) (used ++ rest) t n (displayed names)

variable {p : Program} {policy : Atom} {s t : State} {input witnesses : List Atom} {n : Nat}
  {extra : Option Atom}

theorem DocumentEnd.ready {rs : List Atom} {ans : Atom} (answer : ResponseCode p)
    (finish : DocumentEnd p s rs n t ans) :
    s.cells "&kernel:asked" = some (.symbol "Nothing") := by
  cases finish with
  | header heard => exact (answer.end_exact heard).1
  | declared done => exact done.nothing_pending answer

theorem DocumentEnd.summary {rs : List Atom} (answer : ResponseCode p) (spelling : NameCode p)
    (finish : DocumentEnd p s rs n t (verified n extra)) :
    ∃ names, extra = displayed names ∧ List.Forall₂ (Spells s) (idsAt s) names ∧ t = s := by
  generalize eq : verified n extra = a at finish
  cases finish with
  | header heard =>
    obtain ⟨_, values⟩ := verified_inj eq
    obtain ⟨_, names, same⟩ := answer.end_exact heard
    simp [assuming, form] at names
    exact ⟨[], values, by rw [names]; exact .nil, same⟩
  | declared done =>
    subst a
    exact done.names_exact answer spelling

theorem Session.replay (source : ReplayCode p) (aligned : Aligned s tables)
    (accepted : Session p policy s input witnesses t (verified n extra)) :
    Replay p policy s input witnesses t n extra := by
  obtain ⟨header, rs, used, rest, began, initial, final, answer, rfl, rfl,
    routes, start, check, reads, finished⟩ := accepted.messages
  obtain ⟨same, _⟩ := restart_eq source.start aligned start
  subst began
  have format := source.header.read check
  have zero := finished.count.2
  obtain ⟨names, result, spells, same⟩ :=
    finished.summary source.answer source.spelling
  subst extra final
  obtain ⟨records, evidence⟩ := reads.ground_inputs source.answer.ground
  refine .file accepted.authority (restart_initial s) format records (fun w h => ⟨evidence w h, routes w h⟩)
    reads (fun h => ⟨(zero h).1, ?_⟩) (finished.ready source.answer) spells
  have none := (zero h).2
  cases names <;> simp [displayed] at *

theorem Replay.recognized (ok : Replay p policy s input witnesses t n extra) : Recognized policy := by
  cases ok with
  | file known _ _ _ _ _ _ _ _ => exact known

theorem Replay.assumptions (h : Replay p policy s input witnesses t n extra) :
    extra = none ↔ idsAt t = [] := by
  cases h with
  | @file _ _ _ _ _ _ _ names _ _ _ _ _ _ _ _ spelling =>
    generalize idsAt t = ids at spelling
    cases spelling <;> simp [displayed]

theorem Replay.printed {a : Atom} (h : Replay p policy s input witnesses t n (some a)) :
    ∃ names, a = .expression (names.map Atom.expression) ∧
      0 < names.length ∧ names.length = (idsAt t).length ∧
      List.Forall₂ (Spells t) (idsAt t) names := by
  generalize eq : some a = extra' at h
  cases h with
  | @file _ _ _ _ _ _ _ names _ _ _ _ _ _ _ _ spelling =>
    cases names with
    | nil => cases eq
    | cons hd tl =>
      simp only [displayed, List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.some.injEq] at eq
      exact ⟨_, eq, Nat.zero_lt_succ _, spelling.length_eq.symm, spelling⟩

/-- A successful zero count certifies exactly one input row and no
subsequent change to the state selected by its header. -/
theorem Replay.zero (h : Replay p policy s input witnesses t 0 extra) :
    ∃ header, input = [header] ∧ extra = none ∧
      Selected p (restart s) header t ∧ idsAt t = [] ∧
      t.cells "&kernel:asked" = some (.symbol "Nothing") := by
  cases h with
  | file _ _ format _ _ read valid ready names =>
    obtain ⟨rfl, rfl⟩ := valid rfl
    cases read
    exact ⟨_, rfl, rfl, format, List.length_eq_zero_iff.mp names.length_eq, ready⟩

theorem Replay.positive {header r : Atom} {rs : List Atom}
    (h : Replay p policy s (header :: r :: rs) witnesses t n extra) : 0 < n := by
  cases h with
  | file _ _ _ _ _ _ valid _ _ =>
    exact Nat.pos_of_ne_zero fun eq => List.cons_ne_nil _ _ (valid eq).1

theorem Replay.no_empty : ¬ Replay p policy s [] witnesses t n extra := by
  intro replay
  cases replay

end Mettapedia.Validation.Lean.PeTTa
