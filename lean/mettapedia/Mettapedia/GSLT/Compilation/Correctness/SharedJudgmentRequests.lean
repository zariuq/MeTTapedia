module

public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentRun
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardCalls

/-!
# Supplying a judgment in the caller's dependent context

Read the displayed argument tuple under the caller's actual telescope.
The caller supplies the hypotheses, and bound variables refer to
precisely those positions. Collection arguments are read directly against
their expected collection types in the unified dependent signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open RelationReads (Use)

namespace Reading

variable {files : Files Atom} (r : Reading files)

abbrev Caller := DependentJudgments.Guards.Caller r.language

def empty : r.Caller := DependentJudgments.Guards.Caller.empty r.language

def request (g : r.Caller) (u : Use) : Option r.Request :=
  DependentJudgments.Guards.request g u

def replay (g : r.Caller) (u : Use) (e : r.Evidence) (proof : r.Record) : Bool :=
  (r.request g u).any fun q => r.accepts e q proof

theorem replay_iff (g : r.Caller) (u : Use) :
    (∃ e proof, r.replay g u e proof) ↔
      ∃ q, r.request g u = some q ∧ r.Formed ∧ r.Derives q := by
  cases h : r.request g u with
  | none => simp [replay,h]
  | some q => simpa [replay,h] using r.accepts_iff q

end Reading

#print axioms Reading.replay_iff

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments
