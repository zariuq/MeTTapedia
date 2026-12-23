module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineComposition
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineExecution
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTrials

/-!
# Two tie orders and a partial continuation

The first stage may preserve one retry or emit two. Both controllers
serve its entire domain. A second stage accepts exactly one. Only the
order that chooses a single retry implements the composite policy.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Transfer

open Trials (h L)

def delayed : Table L L := [(h 0,h 1),(h 0,h 0)]
def direct : Table L L := [(h 0,h 0),(h 0,h 1)]
def downstream : Table L L := [(h 0,h 0)]
abbrev noChange : State L → State L := id
abbrev service := translator noChange

def answers (t : Table L L) (p q : History L) :=
  ((service t).image p).map (same q) = some true

theorem answers_iff (t : Table L L) (p q : History L) :
    answers t p q ↔ (service t).image p = some q := by
  unfold answers
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨r,sent,eq⟩
    rwa [(same_iff ..).mp eq]
  exact fun h => ⟨q,h,(same_iff ..).mpr rfl⟩

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 16384 in
theorem run :
    decideTable noChange delayed = true ∧ decideTable noChange direct = true ∧
    decideTable noChange downstream = true ∧
    ((service delayed).image (h 0)).map (same (h 1)) = some true ∧
    ((service direct).image (h 0)).map (same (h 0)) = some true ∧
    ((service downstream).image (h 0)).map (same (h 0)) = some true ∧
    ((service downstream).image (h 1)).isSome = false := by
  decide +kernel

theorem equal_policies : allows delayed = allows direct := by
  funext p q
  exact propext (by simp [allows,delayed,direct,or_comm])

abbrev composite := through (allows delayed) (allows downstream)

theorem rejected : ¬ Selects composite ((service delayed).compose (service downstream)) := by
  obtain ⟨_,_,_,delayedReply,_,_,reject⟩ := run
  have sent := (answers_iff ..).mp delayedReply
  intro valid
  obtain ⟨q,hit⟩ := valid.covers (h 0) (h 0)
    ⟨h 0,by simp [allows,delayed],by simp [allows,downstream]⟩
  rw [Controller.images,sent,Option.bind_some] at hit
  rw [hit] at reject
  contradiction

theorem accepted : Selects composite ((service direct).compose (service downstream)) := by
  obtain ⟨_,before,last,_,immediate,_,_⟩ := run
  rw [composite,equal_policies]
  apply (composition_iff (selects _ _ before) (selects _ _ last)).mpr
  rintro p q z ⟨x,yes,_⟩ choice
  have initial : p = h 0 := by
    simp [allows,direct] at yes
    exact yes.elim And.left And.left
  subst p
  have eq := Option.some.inj (choice.symm.trans ((answers_iff ..).mp immediate))
  subst q
  exact ⟨h 0,List.mem_cons_self⟩

theorem first_arrow :
    Selects (allows delayed) (service delayed) ∧ Selects (allows delayed) (service direct) :=
  ⟨selects _ _ run.1,by rw [equal_policies]; exact selects _ _ run.2.1⟩

theorem different_domains : ¬ Compatible (allows delayed) (allows downstream) := by
  intro same
  exact rejected (same.compose first_arrow.1 (selects _ _ run.2.2.1))

end Transfer

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
