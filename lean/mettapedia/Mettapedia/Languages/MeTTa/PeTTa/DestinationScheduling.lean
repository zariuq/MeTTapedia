module

public import Mettapedia.Languages.MeTTa.PeTTa.DestinationProtectedSlots
public import Mettapedia.Logic.ConstraintTypes.Execution

/-!
# When may a producer compute before meeting its destination?

The relational source can discover a clash with an output skeleton
before executing the goals below it. A prepared value machine computes
those goals first. A successful answer as a set of first-order models
alone cannot tell these orders apart. Effects, errors and suspension can.

We use the existing destination solver on both schedules and independent
occurrence traces for the goals under the skeleton. Each occurrence
returns additional equations. The observation retains the full set of
joint solutions of each surviving occurrence, in order, and all intervening
effects and the terminal channel. F can for instance distinguish a
suspension from an exception. The sufficient input condition is determined
operands at this site, not groundness of the entire result or caller.

This local law applies to the explicit equate and child-work parts of
Destination.dataGoals. It does not reorder the computation of a branch
condition or the selection of a clause.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.EagerDFS.Destination.Scheduling

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.ConstraintTypes (Trace)
open ProtectedSlots

variable {A F E : Type}

/-- An observation retains the association between each result and all
its bindings. Distinct proofs can still yield equal rows. -/
abbrev Packet (A : Type) := A × (Environment → Prop)
abbrev Work (A F E : Type) := List Atom → Trace (A × Equations) F E

def models (es : Equations) : Environment → Prop := fun σ => Solves σ es

def deliver (x : A) (es : Equations) : Option (Packet A) :=
  if (resolve es).isSome then some (x,models es) else none

def before (initial : Equations) (lhs rhs : Atom) (args : List Atom)
    (work : Work A F E) : Trace (Packet A) F E :=
  match refine initial lhs rhs with
  | none => .done
  | some accepted =>
    match resolve accepted with
    | none => .done
    | some σ => (work (args.map (read σ))).filterMap
        (fun row => deliver row.1 (accepted ++ row.2))

def after (σ : Environment) (initial : Equations) (lhs rhs : Atom) (args : List Atom)
    (work : Work A F E) : Trace (Packet A) F E :=
  (work (args.map (read σ))).filterMap fun row =>
    deliver row.1 ((initial ++ row.2) ++ [(lhs,rhs)])

def Inert (t : Trace A F E) : Prop := t.effects = [] ∧ t.terminalFault = none

def Meets (initial : Equations) (lhs rhs : Atom) : Prop :=
  ∃ σ, Solves σ initial ∧ read σ lhs = read σ rhs

theorem solved_append (σ : Environment) (a b : Equations) :
    Solves σ (a ++ b) ↔ Solves σ a ∧ Solves σ b := by
  simp only [Solves,List.forall_mem_append]

theorem reorder (a : A) (c d : Equations) (l r : Atom) :
    deliver a ((c ++ [(l,r)]) ++ d) = deliver a ((c ++ d) ++ [(l,r)]) := by
  have same (σ : Environment) :
      Solves σ ((c ++ [(l,r)]) ++ d) ↔ Solves σ ((c ++ d) ++ [(l,r)]) := by
    rw [solved_append,solves_append_equation,solves_append_equation,solved_append]
    tauto
  have miss : resolve ((c ++ [(l,r)]) ++ d) = none ↔
      resolve ((c ++ d) ++ [(l,r)]) = none := by
    rw [resolve_none_iff,resolve_none_iff]
    exact not_congr (exists_congr same)
  have sets : models ((c ++ [(l,r)]) ++ d) = models ((c ++ d) ++ [(l,r)]) :=
    funext fun σ => propext (same σ)
  unfold deliver
  simp only [Option.isSome_iff_ne_none,ne_eq,miss,sets]

private theorem filter_dead {B : Type} (t : Trace A F E) :
    t.filterMap (fun _ => (none : Option B)) = .done ↔ Inert t := by
  induction t with
  | done | effect | fault =>
    simp [Trace.filterMap,Inert,Trace.effects,Trace.terminalFault]
  | answer _ _ ih => exact ih

theorem hit {c : Equations} {l r : Atom} {σ : Environment}
    (initial : resolve c = some σ) (args : List Atom)
    (fixed : ∀ a ∈ args, GroundRead c a) (work : Work A F E)
    (yes : Meets c l r) :
    before c l r args work = after σ c l r args work := by
  have ok := (refine_iff c (c ++ [(l,r)]) l r).mpr ⟨rfl,yes⟩
  obtain ⟨τ,accept⟩ := resolve_complete (source := c ++ [(l,r)]) (by
    obtain ⟨model,old,e⟩ := yes
    exact ⟨model,(solves_append_equation ..).mpr ⟨old,e⟩⟩)
  have agree : args.map (read τ) = args.map (read σ) := by
    refine List.map_congr_left ?_
    intro a ha
    obtain ⟨v,_,unique⟩ := fixed a ha
    exact (unique τ ((solves_append_equation ..).mp (resolve_sound accept)).1).trans
      (unique σ (resolve_sound initial)).symm
  simp only [before,after,ok,accept,agree,reorder]

theorem clash {c : Equations} {l r : Atom} (σ : Environment) (args : List Atom)
    (work : Work A F E) (no : ¬Meets c l r) :
    before c l r args work = after σ c l r args work ↔
      Inert (work (args.map (read σ))) := by
  have rejected : refine c l r = none := by
    cases h : refine c l r with
    | none => rfl
    | some next => exact (no ((refine_iff ..).mp h).2).elim
  have dead (row : A × Equations) :
      deliver row.1 ((c ++ row.2) ++ [(l,r)]) = none := by
    have nothing : resolve ((c ++ row.2) ++ [(l,r)]) = none := by
      rw [resolve_none_iff]
      rintro ⟨model,h⟩
      obtain ⟨prior,e⟩ := (solves_append_equation ..).mp h
      exact no ⟨model,((solved_append ..).mp prior).1,e⟩
    unfold deliver
    rw [nothing]
    rfl
  simp only [before,after,rejected,dead]
  exact eq_comm.trans (filter_dead _)

/-- Exact admission at a site. The alternative to a successful match is
that all the suppressed work is silent and complete. Mere finiteness of
the producer, or absence of delivered rows, is insufficient. -/
theorem admissible_iff {c : Equations} {l r : Atom} {σ : Environment}
    (initial : resolve c = some σ) (args : List Atom)
    (fixed : ∀ a ∈ args, GroundRead c a) (work : Work A F E) :
    before c l r args work = after σ c l r args work ↔
      Meets c l r ∨ Inert (work (args.map (read σ))) := by
  by_cases yes : Meets c l r
  · exact iff_of_true (hit initial args fixed work yes) (Or.inl yes)
  · rw [clash _ _ _ yes, or_iff_right yes]

theorem from_operands {c : Equations} {l r : Atom} {σ : Environment}
    (initial : resolve c = some σ) (args : List Atom)
    (fixed : ∀ a ∈ args, (encode (read σ a)).isGround) (work : Work A F E)
    (safe : Meets c l r ∨ Inert (work (args.map (read σ)))) :
    before c l r args work = after σ c l r args work :=
  (admissible_iff initial args
    (fun a ha => ⟨_,fixed a ha,fixed_of_resolved initial a (fixed a ha)⟩) work).mpr safe

end Mettapedia.Languages.MeTTa.PeTTa.EagerDFS.Destination.Scheduling
