module

public import Mettapedia.Validation.Lean.PeTTa.Names

/-!
# Replay of a decoded Lean export

A successful run on either execution model leaves a trace from the same
fresh tables. Every record is processed. The witnesses used form a prefix
of those offered, and only the five evidence constructors can occur in it.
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
  version : VersionCode p
  answer : ResponseCode p
  spelling : NameCode p

/-- The state after the last source record is the final state observed by
the caller. Reading out the assumptions has no effects. -/
inductive Replay (p : Program) (s : State) :
    List Atom → List Atom → State → Nat → Option Atom → Prop
  | file {header : Atom} {rs used rest : List Atom} {t : State} {n : Nat}
      {names : List (List Atom)} :
      Initial (restart s) →
      Format header →
      (∀ a ∈ rs, isGroundAtom a = true) →
      (∀ w ∈ used, isGroundAtom w = true ∧ (route w).isSome) →
      Reads p (restart s) rs used n t →
      0 < n →
      t.cells "&kernel:asked" = some (.symbol "Nothing") →
      List.Forall₂ (Spells t) (idsAt t) names →
      Replay p s (header :: rs) (used ++ rest) t n (displayed names)

variable {p : Program} {s t : State} {input witnesses : List Atom} {n : Nat}
  {extra : Option Atom}

theorem Session.replay (source : ReplayCode p) (aligned : Aligned s tables)
    (accepted : Session p s input witnesses t (verified n extra)) :
    Replay p s input witnesses t n extra := by
  have pos := accepted.nonempty.1
  obtain ⟨header, rs, used, rest, began, initial, final, answer, rfl, rfl,
    routes, start, check, reads, finished⟩ := accepted.messages
  obtain ⟨same, _⟩ := restart_eq source.start aligned start
  subst began
  obtain ⟨format, same⟩ := source.version.read check
  subst initial
  obtain ⟨names, result, spells, same⟩ :=
    finished.names_exact source.answer source.spelling
  subst extra final
  obtain ⟨records, evidence⟩ := reads.ground_inputs source.answer.ground
  exact .file (restart_initial s) format records (fun w h => ⟨evidence w h, routes w h⟩)
    reads pos (finished.nothing_pending source.answer) spells

theorem Replay.assumptions (h : Replay p s input witnesses t n extra) :
    extra = none ↔ idsAt t = [] := by
  cases h with
  | @file _ _ _ _ _ _ names _ _ _ _ _ _ _ spelling =>
    generalize idsAt t = ids at spelling
    cases spelling <;> simp [displayed]

theorem Replay.printed {a : Atom} (h : Replay p s input witnesses t n (some a)) :
    ∃ names, a = .expression (names.map Atom.expression) ∧
      0 < names.length ∧ names.length = (idsAt t).length ∧
      List.Forall₂ (Spells t) (idsAt t) names := by
  generalize eq : some a = extra' at h
  cases h with
  | @file _ _ _ _ _ _ names _ _ _ _ _ _ _ spelling =>
    cases names with
    | nil => cases eq
    | cons hd tl =>
      simp only [displayed, List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.some.injEq] at eq
      exact ⟨_, eq, Nat.zero_lt_succ _, spelling.length_eq.symm, spelling⟩

end Mettapedia.Validation.Lean.PeTTa
