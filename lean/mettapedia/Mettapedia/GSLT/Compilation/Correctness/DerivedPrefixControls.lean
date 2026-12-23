module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTrials
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixExecution
public import Mettapedia.GSLT.Compilation.Correctness.DerivedExchangeBinder

/-!
# Failure of endpoint-only and composition-first tests

In the first example, licensing the raw composite hides a missing
obligation in its intermediate language. In the second, two checked
events with the same endpoints are different requests even after
the result has been installed in the live program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

namespace Trials

def left : Table L L := [(h 0,h 1)]
def direct : Table L L := [(h 0,h 2)]

abbrev both : State L → State L := id

theorem raw (p r : History L) :
    (p,r) ∈ direct ↔ ∃ q, (p,q) ∈ left ∧ (q,r) ∈ missing := by
  simp [direct,left,missing]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem initial :
    (uncovered both left).isEmpty = true ∧ (uncovered both direct).isEmpty = true ∧
    ((uncovered both missing).length = 1) := by
  decide +kernel

theorem bad : (h 1,h 2) ∈ uncovered both missing := by
  rw [uncovered]
  apply List.mem_filter.mpr
  refine ⟨List.mem_cons_self,?_⟩
  change (accepted (lookup missing) both (h 1) (h 2)).isEmpty = true
  have small := alternatives.1
  unfold sizes at small
  have empty := List.map_eq_nil_iff.mp small
  rw [empty];rfl

theorem stage_required :
    (interpreter both direct).carries (h 0) (h 2) ∧
    ¬ (compose (interpreter both left) (interpreter both missing)).carries (h 0) (h 2) := by
  refine ⟨(full both direct initial.2.1 ..).mpr List.mem_cons_self,?_⟩
  rintro ⟨q,hq,last⟩
  have first := licensed both left _ _ hq
  have same := (Prod.mk.inj (List.mem_singleton.mp first)).2
  subst q
  exact ((refusal_iff both missing (h 1) (h 2)).mp bad).2 last

theorem no_completion (u : Set (Controller L L both)) :
    ¬ ∀ p q, (p,q) ∈ missing ↔ ∃ m ∈ u, m.image p = some q := by
  intro valid
  have meets := (decides both missing).mpr ⟨u,valid⟩
  rw [tables.1] at meets
  contradiction

end Trials

namespace Binders
open Exchange.Box

def input : History installed := ⟨before,after,single direct rfl⟩
def atName (n : String) : History installed := ⟨before,after,single (atPort n) rfl⟩

def policy : Table installed installed := [(input,atName "s"),(atName "s",input)]
abbrev plain : State installed → State installed := id

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem generated : (uncovered plain policy).isEmpty = true ∧ (compile plain policy).length = 2 := by
  decide +kernel

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

abbrev submission (p : History installed) := Live.encode X a prior ⟨installed⟩ p

theorem named :
    let send := Live.translates X a prior (interpreter plain policy)
    let submit := submission X a prior
    send (submit input) (submit (atName "s")) ∧
    send (submit (atName "s")) (submit input) ∧
    ¬ send (submit input) (submit input) ∧
    ¬ send (submit (atName "t")) (submit input) := by
  dsimp only [submission]
  simp only [live_full _ _ _ _ _ generated.1]
  have no (x : String) : atName x ≠ input := by
    intro eq
    have same := congrArg (fun p => word (History.block (A := installed) p).val) eq
    exact different x (Subtype.ext (List.cons.inj same).1)
  have differentNames : atName "t" ≠ atName "s" := by
    intro eq
    have same := congrArg (fun p => word (History.block (A := installed) p).val) eq
    have wrong := congrArg Event.focus (List.cons.inj same).1
    have name : [["t"]] = [["s"]] := congrArg Focus.openings wrong
    contradiction
  simp [policy,no,Ne.symm (no "s"),differentNames]

end Binders

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
