module

public import Mettapedia.Machines.ReadOnlyQueryExecution
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Serving a retained adaptive query at a reached snapshot

Retained decisions belong to their exact programs. Validation cannot
reuse a decision for a different program, even when its read stamp
would agree. The retained answer and its reads are served by the
existing versioned strategy, including restamping and recomputation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.ReadOnlyQuery (Execution Observation Program run)

universe u v w x z

variable {steps : Nat} {Key : Type u} {Reply : Type v} {Class : Type w}
  {store : History steps Key Reply} {classify : Key → Class} {version : Cut steps → Class → Nat}
  {Output : Type x}
variable [DecidableEq Class] [DecidableEq Reply]

structure RetainedDecision (store : History steps Key Reply) (classify : Key → Class)
    (version : Cut steps → Class → Nat) (program : Program Key Reply Output) (reached : Cut steps) where
  earlier : Cut steps
  ordered : earlier ≤ reached
  saved : Decision Class Key Reply Output
  recorded : saved = record classify version store program earlier

def RetainedDecision.save (store : History steps Key Reply) (classify : Key → Class)
    (version : Cut steps → Class → Nat) (program : Program Key Reply Output)
    {earlier reached : Cut steps} (ordered : earlier ≤ reached) :
    RetainedDecision store classify version program reached :=
  ⟨earlier,ordered,record classify version store program earlier,rfl⟩

def resolve (program : Program Key Reply Output) (reached : Cut steps)
    (available : Option (RetainedDecision store classify version program reached)) :
    Decision Class Key Reply Output × Outcome :=
  match available with
  | none => (record classify version store program reached,.recomputed)
  | some kept => use classify version store program reached kept.saved

theorem resolve_exact (discipline : IsVersioning store classify version) (program : Program Key Reply Output)
    (reached : Cut steps) (available : Option (RetainedDecision store classify version program reached)) :
    (resolve program reached available).1 = record classify version store program reached := by
  cases available with
  | none => rfl
  | some kept =>
    simpa only [resolve,kept.recorded] using use_record discipline program kept.ordered

theorem resolve_reused_iff (program : Program Key Reply Output) {reached : Cut steps}
    (kept : RetainedDecision store classify version program reached) :
    (resolve program reached (some kept)).2 = .reused ↔
      StampAgrees version reached kept.saved.stamp := by
  simp only [resolve,kept.recorded]
  exact use_reused_iff program kept.earlier reached

/-- The world supplies the current snapshot, not a frozen point selected
when the runner was installed. Its available records are indexed by
both that snapshot and the exact query being served. -/
def execution {World : Type z} (current : World → Cut steps) (discipline : IsVersioning store classify version)
    (available : {A : Type x} → (world : World) → (program : Program Key Reply A) →
      Option (RetainedDecision store classify version program (current world))) :
    Execution (fun world => store (current world)) where
  observe world query := (resolve query (current world) (available world query)).1.observation
  exact world query := congrArg Decision.observation (resolve_exact discipline query (current world) (available world query))

#print axioms resolve_exact
#print axioms resolve_reused_iff
#print axioms execution

end Mettapedia.Machines.VersionedValidation
