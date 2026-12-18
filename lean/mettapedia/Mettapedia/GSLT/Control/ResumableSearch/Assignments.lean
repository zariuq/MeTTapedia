module

public import Mettapedia.GSLT.Control.ResumableSearch.Derivations

/-!
# Unknown functions and premise-only inputs under the complete supply

The supply of `ContextualEnumeration` lists every well-scoped assignment of every rule, so the
search never has to solve its unknowns. Two consequences are separated here.

- **An unknown function.** The rule `choose` has an unknown `F` of two points, a premise
  `seen(F(a,b))` and the conclusion `picked(F(b,a))`. The first projection and the constant `a`
  make the premise the same judgment `seen(a)`; at the conclusion the projection exposes the
  argument `b` that the premise erased, and the constant does not (`premise_agrees`,
  `conclusion_separates`). A search that fixed `F` once the premise was solved would lose one
  of the two answers. Each assignment gives its own proof, and both are published
  (`both_published`).
- **A premise-only input.** The rule `relay` concludes `reached(x)` from `seen(m)` and `edge(m,x)`.
  The input `m` occurs in no conclusion (`relay_ignores_input`); the complete supply still lists
  the instance with `m := a`, so the proof is published (`relay_published`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch.Assignments

open Mettapedia.OSLF.Binding (Signature Ctx Term Args Var)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open PresentationSearch (Supply Choice Code)
open Derivations

/-- One sort of points, `a` (false) and `b` (true). -/
abbrev points : Signature := ⟨Unit, fun _ => Bool, fun _ => []⟩

local instance : ∀ t, Encodable (points.Op t) := fun _ => inferInstanceAs (Encodable Bool)
local instance : ∀ t, DecidableEq (points.Op t) := fun _ => inferInstanceAs (DecidableEq Bool)
local instance : DecidableEq points.Srt := inferInstanceAs (DecidableEq Unit)

inductive Head where | seen | picked | reached | edge deriving DecidableEq

abbrev heads : Head → List (Ctx points × points.Srt)
  | .edge => [([], ()), ([], ())]
  | _ => [([], ())]

/-- A frame of first-order unknowns. -/
abbrev plain (n : Nat) : Frame points := ⟨Fin n, fun _ => ([], ())⟩

/-- One unknown function of two points. -/
abbrev binary : Frame points := ⟨Fin 1, fun _ => ([(), ()], ())⟩

variable {A : Frame points}

def pt (p : Bool) : Term (signature points A.arity) [] () := .op (.inl p) .nil

def seen (x : Term (signature points A.arity) [] ()) : Judgment heads A := ⟨.seen, [], .cons x .nil⟩
def picked (x : Term (signature points A.arity) [] ()) : Judgment heads A := ⟨.picked, [], .cons x .nil⟩
def reached (x : Term (signature points A.arity) [] ()) : Judgment heads A := ⟨.reached, [], .cons x .nil⟩
def edge (x y : Term (signature points A.arity) [] ()) : Judgment heads A :=
  ⟨.edge, [], .cons x (.cons y .nil)⟩

/-- The unknown function applied to two points. -/
def unknown (x y : Term (signature points binary.arity) [] ()) : Term (signature points binary.arity) [] () :=
  .op (.inr (.mk 0)) (.cons x (.cons y .nil))

/-- A first-order unknown of a plain frame. -/
def var {n : Nat} (i : Fin n) : Term (signature points (plain n).arity) [] () := .op (.inr (.mk i)) .nil

def rule : Fin 4 → ContextualInference (S := points) heads
  | ⟨0, _⟩ => ⟨plain 0, [], seen (pt false)⟩
  | ⟨1, _⟩ => ⟨plain 0, [], edge (pt false) (pt true)⟩
  | ⟨2, _⟩ => ⟨binary, [seen (unknown (pt false) (pt true))], picked (unknown (pt true) (pt false))⟩
  | ⟨3, _⟩ => ⟨plain 2, [seen (var 1), edge (var 1) (var 0)], reached (var 0)⟩

def language : Mettapedia.GSLT.Compilation.Correctness.Presentation (S := points) heads := ⟨Fin 4, rule⟩

local instance : Encodable language.Site := inferInstanceAs (Encodable (Fin 4))

abbrev closed : Frame points := plain 0

local instance : DecidableEq (Judgment heads closed) := PresentationSearch.judgmentEq heads closed

def order : ∀ i, ContextualEnumeration.Slots (language.rule i).frame
  | ⟨0, _⟩ => ⟨0, Equiv.refl _⟩
  | ⟨1, _⟩ => ⟨0, Equiv.refl _⟩
  | ⟨2, _⟩ => ⟨1, Equiv.refl _⟩
  | ⟨3, _⟩ => ⟨2, Equiv.refl _⟩

/-- **The complete supply**: every well-scoped assignment of every rule. -/
def supply : Supply language closed := ContextualEnumeration.supply closed language order

/-- The first projection: it exposes its first argument. -/
def projection : Assignment binary.arity closed.arity := fun _ => .var .zero

/-- The constant `a`: it erases both arguments. -/
def constant : Assignment binary.arity closed.arity := fun _ => .op (.inl false) .nil

/-- **Both solutions agree on the premise.** -/
theorem premise_agrees :
    (seen (unknown (pt false) (pt true)) : Judgment heads binary).instantiate projection = seen (pt false) ∧
      (seen (unknown (pt false) (pt true)) : Judgment heads binary).instantiate constant = seen (pt false) := by
  constructor <;> rfl

/-- **The conclusion separates them**: the projection exposes the argument the premise erased. -/
theorem conclusion_separates :
    (picked (unknown (pt true) (pt false)) : Judgment heads binary).instantiate projection = picked (pt true) ∧
      (picked (unknown (pt true) (pt false)) : Judgment heads binary).instantiate constant = picked (pt false) ∧
      (picked (pt true) : Judgment heads closed) ≠ picked (pt false) := by
  refine ⟨rfl, rfl, by decide⟩

theorem holds_seen : language.Holds (seen (pt false) : Judgment heads closed) := by
  have holds := Mettapedia.GSLT.Compilation.Correctness.Presentation.Holds.rule (G := language) (B := closed)
    (0 : Fin 4) (fun i => Fin.elim0 i) (fun _ member => nomatch member)
  exact holds

theorem holds_edge : language.Holds (edge (pt false) (pt true) : Judgment heads closed) := by
  have holds := Mettapedia.GSLT.Compilation.Correctness.Presentation.Holds.rule (G := language) (B := closed)
    (1 : Fin 4) (fun i => Fin.elim0 i) (fun _ member => nomatch member)
  exact holds

theorem holds_by (assignment : Assignment binary.arity closed.arity)
    (premise : (seen (unknown (pt false) (pt true)) : Judgment heads binary).instantiate assignment = seen (pt false)) :
    language.Holds ((picked (unknown (pt true) (pt false)) : Judgment heads binary).instantiate assignment) := by
  have holds := Mettapedia.GSLT.Compilation.Correctness.Presentation.Holds.rule (G := language) (B := closed)
    (2 : Fin 4) assignment (by
      intro p member
      change p ∈ [(seen (unknown (pt false) (pt true)) : Judgment heads binary)] at member
      obtain rfl := List.mem_singleton.mp member
      exact (congrArg language.Holds premise).mpr holds_seen)
  exact holds

/-- `relay` with `x := b` and `m := a`. -/
def relayInputs : Assignment (plain 2).arity closed.arity := fun (i : Fin 2) => if i = 0 then pt true else pt false

/-- **The input of `relay` occurs in no conclusion**: changing it leaves the conclusion. -/
theorem relay_ignores_input :
    (reached (var 0) : Judgment heads (plain 2)).instantiate relayInputs =
      (reached (var 0) : Judgment heads (plain 2)).instantiate
        (fun (_ : Fin 2) => (pt true : Term (signature points closed.arity) [] ())) := rfl

theorem holds_reached : language.Holds (reached (pt true) : Judgment heads closed) := by
  have holds := Mettapedia.GSLT.Compilation.Correctness.Presentation.Holds.rule (G := language) (B := closed)
    (3 : Fin 4) relayInputs (by
      intro p member
      change p ∈ [(seen (var 1) : Judgment heads (plain 2)), edge (var 1) (var 0)] at member
      rcases List.mem_cons.mp member with rfl | rest
      · exact holds_seen
      · obtain rfl := List.mem_singleton.mp rest
        exact holds_edge)
  exact holds

/-- Dovetailing over every graph description. -/
def codes (k : Nat) : Option Code := Encodable.decode k

theorem codes_onto (c : Code) : ∃ k, codes k = some c := ⟨Encodable.encode c, Encodable.encodek c⟩

/-- Some proof of a derived judgment is published by every cursor over the complete supply. -/
theorem published_of_holds {j : Judgment heads closed} (holds : language.Holds j)
    (c : Cursor (batchOf (proofs supply j) (Schedule.diagonal codes))) :
    ∃ k d, d ∈ (c.resume k).published :=
  let ⟨d, proves⟩ := exists_proof supply (ContextualEnumeration.covers closed language order) holds
  let ⟨k, seen⟩ := (proofs supply j).eventually (Schedule.diagonal_covers codes_onto) c proves
  ⟨k, d, seen⟩

/-- **Both answers of the unknown function are published**: the one that needs the projection and
the one that needs the constant. -/
theorem both_published
    (left : Cursor (batchOf (proofs supply (picked (pt true))) (Schedule.diagonal codes)))
    (right : Cursor (batchOf (proofs supply (picked (pt false))) (Schedule.diagonal codes))) :
    (∃ k d, d ∈ (left.resume k).published) ∧ (∃ k d, d ∈ (right.resume k).published) := by
  constructor
  · have holds := holds_by projection premise_agrees.1
    rw [conclusion_separates.1] at holds
    exact published_of_holds holds left
  · have holds := holds_by constant premise_agrees.2
    rw [conclusion_separates.2.1] at holds
    exact published_of_holds holds right

/-- **A proof that needs a premise-only input is published.** -/
theorem relay_published (c : Cursor (batchOf (proofs supply (reached (pt true))) (Schedule.diagonal codes))) :
    ∃ k d, d ∈ (c.resume k).published :=
  published_of_holds holds_reached c

#print axioms premise_agrees
#print axioms conclusion_separates
#print axioms relay_ignores_input
#print axioms both_published
#print axioms relay_published

end Mettapedia.GSLT.Control.ResumableSearch.Assignments
