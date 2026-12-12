module

public import Mettapedia.Languages.MeTTa.PeTTa.IntrinsicTypeFacts
public import Mettapedia.Machines.RevisionedQueryFacts

/-!
# Cache admission for intrinsic type facts

Revisioned reuse is downstream of the source judgments. A language which
uses only the type terms or intrinsic facts need not import a cache protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.IntrinsicTypeFacts

open Mettapedia.Machines

structure Authority where
  owner : Nat
  declarationRevision : Nat
  equationRevision : Nat
  deriving DecidableEq

/-- An immutable history interprets each owner/revision stamp once. -/
abbrev History := Authority → Inventory

abbrev Context (history : History) :=
  { authority : Authority // SymbolOnly (history authority) }

def leafAdmission (history : History) :
    RevisionedQueryFacts.Factorization (Context history) Query Authority Query TypeTerm where
  stamp context _ := context.val
  key _ query := query
  compute authority query := indexedFacts (history authority).rows query
  service context query := sourceFacts (history context.val).rows query
  correct context query := (indexed_facts_exact (history context.val).rows query).symm

theorem cached_materialization_exact (history : History) (context : Context history)
    (query : Query) (invocation : Nat)
    (cache : RevisionedQueryFacts.Cache Authority Query TypeTerm)
    (valid : RevisionedQueryFacts.Valid (leafAdmission history).compute cache) :
    letI : DecidableEq Query := Classical.decEq _
    ((RevisionedQueryFacts.request (leafAdmission history).compute
      ⟨context.val, query⟩ cache).facts).map (scope invocation) =
      sourceAnswers (history context.val).rows invocation query := by
  classical
  rw [RevisionedQueryFacts.request_exact _ _ _ valid]
  exact materialization_exact _ _ _

end Mettapedia.Languages.MeTTa.PeTTa.IntrinsicTypeFacts
