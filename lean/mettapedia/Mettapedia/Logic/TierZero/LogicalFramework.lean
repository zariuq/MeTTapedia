module

public import Mettapedia.Logic.TierZero.LogicalFramework.Syntax
public import Mettapedia.Logic.TierZero.LogicalFramework.Rules
public import Mettapedia.Logic.TierZero.LogicalFramework.Claims
public import Mettapedia.Logic.TierZero.LogicalFramework.Walk
public import Mettapedia.Logic.TierZero.LogicalFramework.StoreOps
public import Mettapedia.Logic.TierZero.LogicalFramework.Shared
public import Mettapedia.Logic.TierZero.LogicalFramework.Declared
public import Mettapedia.Logic.TierZero.LogicalFramework.Spaces
public import Mettapedia.Logic.TierZero.LogicalFramework.FireWhenReady
public import Mettapedia.Logic.TierZero.LogicalFramework.Protocol
public import Mettapedia.Logic.TierZero.LogicalFramework.Render
public import Mettapedia.Logic.TierZero.LogicalFramework.Examples

/-!
# The tier-0 kernel in Lean, on thinned terms

* `LogicalFramework.Syntax`: terms (binding trees over MeTTa-shaped heads), patterns, and the side
  conditions' term functions, binder-correct.
* `LogicalFramework.Rules`: rules as data, the presentation of a rule table, the kernel's matching
  walking premises in order (F1), side conditions consuming no child (F2); `accepts_iff_derivable`.
* `LogicalFramework.Claims`: claims (formals freshened by kind: names, scope variables, names over
  scope variables), their reading and admission checks (F4), `verdict_sound`, `verdict_complete`.
* `LogicalFramework.Walk`: the kernel's step at a node, and the walk in order equal to
  `ProofReconstruction.replayImplicit`.
* `LogicalFramework.StoreOps`, `LogicalFramework.Shared`: the kernel on a canonical thinned store,
  refined to the tree kernel (`Claim.verdictR_eq_verdict`, `verdictR_sound`, `verdictR_complete`).
* `LogicalFramework.Declared`: when an accepted claim may become a rule (finding F5): the declared
  discipline for every formal kind and dummies, and every instance of the rule it becomes is
  derivable without it (`derived_instance_derivable`, `derived_conservative`).
* `LogicalFramework.Spaces`: the five spaces, rights, admissions and claims; a claim step adds no
  theorems (`kernelStep_claim_conservative`).
* `LogicalFramework.FireWhenReady`: the walk that fires a node when its children are ready
  (`checkF_iff_derivable`).
* `LogicalFramework.Protocol`: the lines of a program of the MeTTa logical framework (boot, send,
  run, read the boards), and the program of a loader.
* `LogicalFramework.Render`, `LogicalFramework.Examples`: MeTTa source of the messages, and the
  test worlds of the MeTTa logical framework as Lean data with kernel-checked verdicts.
-/

@[expose] public section
