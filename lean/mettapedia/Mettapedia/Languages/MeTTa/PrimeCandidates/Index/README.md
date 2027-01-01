# Prime specification evidence and research questions

[Specification](Specification.lean) indexes six connected question families:
observation, identity, admission, evaluation, mathematical host and reasoning.
Each checked claim retains an actual Lean theorem term. Descriptions and
suggested experiments are metadata; the theorem's own parameters determine its
scope. [DevelopmentPlan](DevelopmentPlan.lean) retains stable obligation IDs,
acceptance statements and dependencies.

[Requirements](Requirements.lean) provides bookkeeping for predicates on an
explicitly supplied system or assembly type. `Specification.Evidence` keeps one
assembly index throughout; `Evidence.complete` checks all required predicates
there. `pullback` reads the component actually present in that assembly, and
`conjoin` combines requirements at the same index. These operations supply no
implicit class of Prime systems and impose no type theory or strategy.

[DecisionSurface](DecisionSurface.lean) connects concrete separating examples
to the questions. Its `Sharing.no_observation_recovery_from_value_support`
shows why value support cannot recover a richer execution observation.
[ScopedIdentityStatus](ScopedIdentityStatus.lean) records the actual J/iota
bridge and the limits of the available identity interpretations.

Start with `Specification.relayDirection` for the integration decision and
`Specification.policyReview` for the six families. Each has a sourced policy,
an example, a limit and remaining questions. `policy_links_and_open_questions`
checks that the evidence keys resolve inside their own family. The terms of
those claims give their mathematical scope. `DevelopmentPlan.relay_pending`
checks the three outstanding joint obligations against the plan.

`Specification.unselected_families` lists the five families without a separate
assembly selection. Scoped identity has one. A missing selection can coexist
with a settled policy, such as counting occurrences in the open answer bag.
Run `PRIME_POLICIES_ONLY=1 lake env lean scripts/prime_study_status.lean`
to read the decisions and questions. Omit the environment setting for the
full inventory with fresh source checks.
The option graph in `PrimeOptions/Manifest.lean` records further distinctions.
The sharing results are linked as EVAL-028 through EVAL-030.
OBS-067 through OBS-070 distinguish what a solver, a proof reader and a
resuming caller can recover. OBS-071 and OBS-072 identify the set of
partial results and recover the number of copies from each history.
OBS-073 through OBS-075 give the corresponding result after a change,
show why depth is needed and distinguish read guards from hidden ones.
EVAL-031 through EVAL-034 cover permutations and ordered match revision.
EVAL-035 through EVAL-037 cover ordered repair and the number of guard
slots inspected when one reply disappears.

`RegularIntegrationBuild`, `NativeCandidateTheoryCrown` and the motivation
curriculum are import/qualification boundaries. Their presence in one gate
does not assert a joint model of all imported profiles. TRACE-004 and ASM-005
retain the remaining shared-assembly obligations under their original scope.

The paper's specification-space map distinguishes universal interface laws,
actual joint witnesses, separating examples and open kernel/candidate links.
