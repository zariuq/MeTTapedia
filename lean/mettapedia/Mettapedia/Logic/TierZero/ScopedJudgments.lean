module

public import Mettapedia.Logic.TierZero.Dataflow

/-!
# Inference with premise-local contexts

An installed rule instance supplies an ordered list of premises. Each premise may
extend the caller's context. Its proof is checked under that extension, while the
conclusion is published in the caller's context. Rule arguments (including any
shared answer substitution) are part of the witness. `lookupLocal` gives the
guest interpretation of a local reference, such as a de Bruijn position or a name.

The lowering uses sequents as the judgments of the existing tier-zero walk. Its
nodes retain hypothesis and earlier-node addresses, so the same node may supply
more than one premise. Imported facts carry their scope as well as their claim.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped
open Mettapedia.Logic.TierZero
universe u

structure Theory where
  Decl : Type u
  J : Type u
  Rule : Type u
  lookupLocal : List Decl → Nat → Option J
  instanceAt : List Decl → Rule → Option (List (List Decl × J) × J)

abbrev Sequent (T : Theory.{u}) := List T.Decl × T.J

variable {T : Theory.{u}}

def under (Γ : List T.Decl) (premise : Sequent T) : Sequent T :=
  (premise.1 ++ Γ, premise.2)

inductive Derives (T : Theory.{u}) (lib : List (Sequent T)) : Sequent T → Prop
  | imported {s} : s ∈ lib → Derives T lib s
  | localAt {Γ i j} : T.lookupLocal Γ i = some j → Derives T lib (Γ,j)
  | applyRule {Γ r ps j} : T.instanceAt Γ r = some (ps,j) →
      (∀ p ∈ ps, Derives T lib (under Γ p)) → Derives T lib (Γ,j)

inductive Reason (R : Type u) where
  | localAt (index : Nat)
  | applyRule (rule : R)
  deriving DecidableEq, Repr

abbrev presentation (T : Theory.{u}) : Presentation.{u} where
  J := Sequent T
  R := Reason T.Rule
  A := List T.Decl
  inst reason Γ := match reason with
    | .localAt i => (T.lookupLocal Γ i).map fun j => ([], (Γ,j))
    | .applyRule r => (T.instanceAt Γ r).map fun (ps,j) => (ps.map (under Γ), (Γ,j))
  side _ := false

abbrev Graph (T : Theory.{u}) := List (Node (presentation T))

theorem derivable_iff {lib : List (Sequent T)} {s : Sequent T} :
    Derivable (presentation T) lib s ↔ Derives T lib s := by
  constructor
  · intro h
    refine Derivable.rec (P := presentation T) (hyps := lib) (motive := fun q _ => Derives T lib q)
      (fun mem => .imported mem) ?_ h
    intro reason Γ ps c inst _ ih
    cases reason with
    | localAt i =>
      cases read : T.lookupLocal Γ i with
      | none => simp [presentation,read] at inst
      | some j =>
        simp [presentation,read] at inst
        obtain ⟨rfl,rfl⟩ := inst
        exact .localAt read
    | applyRule r =>
      cases read : T.instanceAt Γ r with
      | none => simp [presentation,read] at inst
      | some pair =>
        obtain ⟨children,j⟩ := pair
        simp [presentation,read] at inst
        obtain ⟨rfl,rfl⟩ := inst
        exact .applyRule read (fun p mem => ih _ (List.mem_map.mpr ⟨p,mem,rfl⟩) rfl)
  · intro h
    induction h with
    | imported mem => exact .hyp mem
    | @localAt Γ i j read => exact Derivable.rule (P := presentation T) (r := Reason.localAt i) (a := Γ) (ps := []) (by simp [presentation,read]) (by simp)
    | @applyRule Γ r ps j inst _ ih =>
      refine Derivable.rule (P := presentation T) (r := Reason.applyRule r) (a := Γ) (ps := ps.map (under Γ)) (by simp [presentation,inst]) ?_
      intro p mem _
      obtain ⟨child,inside,rfl⟩ := List.mem_map.mp mem
      exact ih child inside

variable [DecidableEq T.Decl] [DecidableEq T.J]

def checkGraph (lib : List (Sequent T)) (g : Graph T) (root : Kid) (s : Sequent T) :=
  check (P := presentation T) lib g root s

theorem graph_iff (lib : List (Sequent T)) (s : Sequent T) :
    (∃ g root, checkGraph lib g root s = true) ↔ Derives T lib s :=
  (check_iff_derivable (P := presentation T) lib s).trans derivable_iff

theorem dataflow_iff (lib : List (Sequent T)) (s : Sequent T) :
    (∃ (g : Graph T) (root : Kid), DAccepts (P := presentation T) lib g root s) ↔ Derives T lib s :=
  (daccepts_iff_derivable (P := presentation T) (hyps := lib) s).trans derivable_iff

end Mettapedia.Logic.TierZero.Scoped
