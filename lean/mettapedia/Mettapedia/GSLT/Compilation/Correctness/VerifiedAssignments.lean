module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsCertificates
meta import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsCertificates

/-!
# Reading open substitutions at installed sites

`AuthoredStages.Derived.Ordered.Split.OpenJob.Verified` specializes
the general typed occurrence and substitution lemmas to SplitRequests.

* `independent_iff` characterizes the three separate readings.
  `carried_iff` adds agreement of the three actions on the assigned
  term. `any_chain` allows arbitrary receiving readings.
* `choices_iff` recovers the explicit formation records using the
  fixed middle sort T. `eventual` retains them at every larger level.
* `check` uses open typing search. `at_zero` proves that level zero
  suffices for assignments free of explicit substitution nodes.
* `verify` reads finite domain receipts in preorder. `receipts_iff`
  covers arbitrary raw assignments. `VerifiedAssignments.Domains`
  provides the underlying checker for any authored language.
* `admit` checks the canonical open object carrier. `endpoints_iff`
  covers both source endpoints and both endpoints at each phase.

The computations below exercise the installed schedule and the two
finite checkers. The corresponding kernel proofs are in Controls
and Certificates.
-/

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

#guard admit [] replaceB
#guard !admit [] untyped.val.val
#guard !admit [] collision.val
#guard check [] displayed 0 && !admit [] displayed
#guard !check [] pending 0 && verify [] pending [T]
#guard !verify [] pending []
#guard verify context nested context
#guard !verify context nested context.reverse
#guard !verify context nested (context ++ [T])

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
