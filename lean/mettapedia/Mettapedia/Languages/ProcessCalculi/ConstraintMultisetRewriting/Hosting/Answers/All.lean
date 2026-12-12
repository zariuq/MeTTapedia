module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Answers.Sets
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Answers.Bags
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Hosting.Answers.SameStart

/-!
# The answers of a hosted program, read from the step

* `Sets`: the step's relation determines the **set** of answers: `answers_as_sets` (first fragment)
  and `arrow_answers_as_sets` (the fragment with `let`, under the clauses the run theorems use).
* `Bags`: two programs with different bags of answers have one set of rules and two bags of rules
  (`same_support`, `counts_duplicate`, `p1_answers`, `p2_answers`; their start states differ), and the
  larger bag is read off one reachable state counted twice (`one_state_twice`); one reachable state
  represents two alternatives (`two_alternatives`). A frontier's multiplicities are those of the
  source's live alternatives. That the relation does not determine the bag, with the same set of
  rules and the same start state, is `Answers.SameStart.bags_differ`.
* `SameStart`: two programs with the same set of rules and the same start state have different bags
  of answers (`bags_differ`) and different bags of rules (`counts_differ`); the hypothesis of the bag
  theorem by words of rules of `Hosting/Alternatives/` that fails is the one of pairwise distinct
  schemas. The bag theorem by words of sites asks no such hypothesis (`Alternatives.SiteClasses`).
-/
