module

public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentRequests
public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardReplay

/-!
# Direct judgment calls inside the unified dependent signature

Because collection-bearing predicates and dependent-indexed predicates
share one `DependentJudgments.Language`, calling any declared predicate
from any inference uses its native request and replay directly with no
cross-signature transfer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files)
open RelationReads (Use)

variable {files : Files Atom} (r : Reading files)

abbrev Reply := DependentJudgments.Guards.CitationFor r.language

def approved (γ : r.Caller) (a : r.Reply) : Bool :=
  DependentJudgments.Guards.verified γ a

theorem approved_iff (γ : r.Caller) (u : Use) :
    (∃ proof : r.Record, r.approved γ ⟨u,proof⟩) ↔
      ∃ q, r.request γ u = some q ∧ r.Derives q :=
  DependentJudgments.Guards.verified_iff γ u

theorem derives_of_approved {γ : r.Caller} {a : r.Reply} (ok : r.approved γ a) :
    ∃ q, r.request γ a.use = some q ∧ r.Derives q :=
  (r.approved_iff γ a.use).mp ⟨a.proof,ok⟩

#print axioms approved_iff
#print axioms derives_of_approved

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading
