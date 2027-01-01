module

public import Mettapedia.Languages.Lean.Spec.ModuleProofRights
public import Mettapedia.Languages.Lean.Spec.ModuleSurfaceSharingControls
public import Mettapedia.Machines.DependencyWalkMinimum

/-!
# Reduction using the current importer's numbered view

The path semantics determines what the caller may see. The shared
implementation looks up a positive provider number and an access bit
from the actual file. A later client can have the same term and name
with a different result. Queries that make no visibility observations
are independent of the selected viewer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Rights

open _root_.Lean (Name)
open Mettapedia.Languages.Lean.ModuleManifest.ExportSupport (Headers)
open Mettapedia.Machines.ReadOnlyQuery (Program run)
open Queries (compile Question Reply answer)

abbrev Owners := Name → Origin

def grant (h : Headers) (names : List Name) (owners : Owners) (caller : Viewer) : Permission :=
  let keys := select h names caller
  fun n => permits keys (packed names (owners n))

/-- The caller sees the declarations it is licensed to read. The
semantic definition uses arbitrary paths, without a search bound. -/
noncomputable def permitted (h : Headers) (owners : Owners) (v : Viewer) : Permission := by
  classical
  exact fun n => decide (Allows h v (owners n))

variable {h : Headers} {ns : List Name} {v w : Viewer} {owners : Owners}
    {r : Revision} {e : Env} {A : Type}

theorem grant_eq (available : Loaded h ns v) (known : ∀ n, Present ns (owners n)) :
    grant h ns owners v = permitted h owners v := by
  classical
  funext n
  exact Bool.eq_iff_iff.mpr ((exact available (known n)).trans (by simp [permitted]))

theorem execute (client : Program Question Reply A)
    (available : Loaded h ns v) (known : ∀ n, Present ns (owners n)) :
    (run (grant h ns owners v) (compile r e client)).answer =
      (run (answer r (restrict e (permitted h owners v))) client).answer := by
  rw [Queries.correct, grant_eq available known]

/-- The import table can grow while a proof is being checked. Two
caller tables need cover only their own private import closures. -/
theorem reuse {other : List Name} (client : Program Question Reply A)
    (available : Loaded h other w) (known : ∀ n, Present other (owners n))
    (untouched : (run (grant h ns owners v) (compile r e client)).reads = []) :
    (run (grant h ns owners v) (compile r e client)).answer =
      (run (answer r (restrict e (permitted h owners w))) client).answer := by
  rw [← execute client available known]
  exact congrArg (·.answer)
    (((Queries.all_callers_iff _ _).mpr untouched) (grant h other owners w)).symm

/-- This access request has an actual body to observe. It arises in
the checked theory of the identity proof, without an extra axiom. -/
def probe : Program Question Reply Reply :=
  .read (.bodyOf 0 .safe `propIdentity []) .pure

open Revision.OpacityControls

theorem private_only (h : Headers) (ns : List Name) (provider : Name) :
    let owners : Owners := fun _ => .restricted provider false
    (run (grant h ns owners .unrestricted) (compile .v436 history probe)).answer =
      .bodyOf (some (evidence, Revision.OpacityControls.statement)) ∧
    (run (grant h ns owners .file) (compile .v436 history probe)).answer =
      .bodyOf none := by
  dsimp only
  constructor
  · have full : grant h ns (fun _ => .restricted provider false) .unrestricted =
        fun _ => true := by
      funext n
      simp [grant, permits, select, packed, slot]
    simp only [probe, compile, Queries.lower, demand, found, asserted, run,
      Mettapedia.Machines.ReadOnlyQuery.run_map,
      Mettapedia.Machines.ReadOnlyQuery.run_bind, full, ite_true, old_step]
  · have hidden : grant h ns (fun _ => .restricted provider false) .file =
        fun _ => false := by
      funext n
      simp [grant, permits, select, packed, slot]
    simp only [probe, compile, Queries.lower, demand, found, asserted, run,
      Mettapedia.Machines.ReadOnlyQuery.run_map,
      Mettapedia.Machines.ReadOnlyQuery.run_bind, hidden, Bool.false_eq_true, ite_false]

theorem later_no_proof (h : Headers) (ns : List Name) (v : Viewer) (owners : Owners) :
    (run (grant h ns owners v) (compile .v438 history probe)).answer = .bodyOf none := by
  simp only [probe, compile, Queries.lower, demand, run,
    Mettapedia.Machines.ReadOnlyQuery.run_map, Mettapedia.Machines.ReadOnlyQuery.run_bind, new_stop]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Rights
