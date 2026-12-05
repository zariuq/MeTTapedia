module

public import Mettapedia.Data.List.FirstByKey
public import Mettapedia.Machines.ReadOnlyQuery

/-! # Checking a pure read trace once per key -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v
variable {Key : Type u} {Value : Type v} [BEq Key] [LawfulBEq Key] [Hashable Key] [DecidableEq Value]

/-- In a trace from one store, a repeated query has the same recorded answer.
Checking its first occurrence preserves the result of validating the whole trace. -/
theorem checkReads_select_eq (prior current : Key → Value) (reads : Reads Key Value)
    (coherent : Agrees prior reads) :
    checkReads current (List.FirstByKey.select Prod.fst reads) = checkReads current reads := by
  rw [Bool.eq_iff_iff, checkReads_iff, checkReads_iff]
  apply List.FirstByKey.forall_select
  intro a ha b hb equal accepted
  exact (congrArg current equal.symm).trans
    (accepted.trans ((coherent a ha).symm.trans ((congrArg prior equal).trans (coherent b hb))))

/-- Revalidate the first occurrence of each key and stop at the first mismatch. -/
def checkReadsOnce (current : Key → Value) (reads : Reads Key Value) : Bool :=
  List.FirstByKey.all Prod.fst (fun read => decide (current read.1 = read.2)) reads

theorem checkReadsOnce_eq (prior current : Key → Value) (reads : Reads Key Value)
    (coherent : Agrees prior reads) :
    checkReadsOnce current reads = checkReads current reads := by
  rw [checkReadsOnce, List.FirstByKey.all_eq_select]
  exact checkReads_select_eq prior current reads coherent

end Mettapedia.Machines.ReadOnlyQuery
