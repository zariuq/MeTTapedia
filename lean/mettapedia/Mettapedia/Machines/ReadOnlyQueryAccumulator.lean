module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Accumulating state along the actual reads of a query

A read-only program can thread a ledger through the questions it
actually reaches. It returns the original answer and the ledger,
without issuing an extra read or changing the continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v w x
variable {Key : Type u} {Reply : Type v} {Answer : Type w} {Ledger : Type x}

def accumulateReads (note : Ledger → Key → Reply → Ledger) :
    Program Key Reply Answer → Ledger → Program Key Reply (Answer × Ledger)
  | .pure answer, start => .pure (answer,start)
  | .read key resume, start => .read key fun reply =>
      accumulateReads note (resume reply) (note start key reply)

theorem run_accumulateReads (store : Key → Reply) (note : Ledger → Key → Reply → Ledger)
    (query : Program Key Reply Answer) (start : Ledger) :
    run store (accumulateReads note query start) =
      let seen := run store query
      ⟨(seen.answer,seen.reads.foldl (fun ledger event => note ledger event.1 event.2) start),seen.reads⟩ := by
  induction query generalizing start with
  | pure answer => rfl
  | read key resume ih =>
    simp only [accumulateReads,run,ih,List.foldl_cons]

#print axioms run_accumulateReads

end Mettapedia.Machines.ReadOnlyQuery
