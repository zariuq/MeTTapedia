module

public import Std

/-!
# Evaluation and typing obligations in HE conversion

Three small models accompany HE's symbolic conversion and argument checker.
They isolate equality of evaluated values, the identity of a suspended
evaluation, and the difference between learning an index and checking a
constraint that uses it. Results concern the finite observations and Boolean
index fragment defined here. The interpreter regression programs exercise
the corresponding boundaries in Rust and C.

The distinction between syntax, a demanded computation, and a delivered
value follows Levy's call-by-push-value account
(<https://pblevy.github.io/papers/tlca99.pdf>). Moggi's computational semantics
explains why rewrites need an account of effects
(<https://doi.org/10.1016/0890-5401(91)90052-4>). Gathering index evidence before
discharging pending equalities follows the constraint-based organization of
OutsideIn(X) (<https://simon.peytonjones.org/assets/pdfs/outsideinx.pdf>).
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.HE.ConversionObligations

universe u

/-- Each operand of an eager comparison can produce any of its own results. -/
def independentEquality {α : Type u} [DecidableEq α] (results : List α) : List Bool :=
  results.flatMap fun left => results.map fun right => decide (left = right)

/-- Reading a delivered value twice uses the same result of one evaluation. -/
def sharedEquality {α : Type u} [DecidableEq α] (results : List α) : List Bool :=
  results.map fun value => decide (value = value)

/-- A resolved comparison has one observed answer across all its outcomes. -/
def consensus : List Bool → Option Bool
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

theorem consensus_sound {answers : List Bool} {answer observed : Bool}
    (resolved : consensus answers = some answer) (member : observed ∈ answers) :
    observed = answer := by
  cases answers with
  | nil => simp [consensus] at resolved
  | cons first rest =>
    simp only [consensus] at resolved
    split at resolved
    next agreement =>
      cases resolved
      simp only [List.mem_cons] at member
      rcases member with head | tail
      · exact head
      · simpa using List.all_eq_true.mp agreement observed tail
    next => contradiction

theorem independent_comparisons_can_disagree {α : Type u} [DecidableEq α]
    {results : List α} {x y : α} (hasX : x ∈ results) (hasY : y ∈ results) (hne : x ≠ y) :
    true ∈ independentEquality results ∧ false ∈ independentEquality results := by
  constructor
  · exact List.mem_flatMap.mpr ⟨x, hasX, List.mem_map.mpr ⟨x, hasX, by simp⟩⟩
  · exact List.mem_flatMap.mpr ⟨x, hasX, List.mem_map.mpr ⟨y, hasY, by simp [hne]⟩⟩

theorem consensus_rejects_conflict {answers : List Bool}
    (yes : true ∈ answers) (no : false ∈ answers) : consensus answers = none := by
  cases result : consensus answers with
  | none => rfl
  | some decided =>
    have agreesTrue := consensus_sound result yes
    have agreesFalse := consensus_sound result no
    cases decided <;> simp_all

theorem branching_equality_remains_open {α : Type u} [DecidableEq α]
    {results : List α} {x y : α} (hasX : x ∈ results) (hasY : y ∈ results) (hne : x ≠ y) :
    consensus (independentEquality results) = none := by
  rcases independent_comparisons_can_disagree hasX hasY hne with ⟨yes, no⟩
  exact consensus_rejects_conflict yes no

/-- When a symbolic call still has both a held and an eager calling
convention, its argument demand remains undecided. -/
theorem mixed_overload_demand_remains_open {demands : List Bool}
    (held : true ∈ demands) (eager : false ∈ demands) : consensus demands = none :=
  consensus_rejects_conflict held eager

theorem shared_value_equality {α : Type u} [DecidableEq α] (first : α) (rest : List α) :
    consensus (sharedEquality (first :: rest)) = some true := by
  simp [consensus, sharedEquality, List.all_map]

/-- Equal syntax can have two independent evaluations with different results. -/
theorem syntax_shortcut_counterexample :
    decide ("Choice" = "Choice") = true ∧
      consensus (independentEquality ([1, 2] : List Nat)) = none := by decide

/-! ## Identity and multiplicity of demanded evaluations -/

structure Demand where
  occurrence : Nat
  sourceText : String
  deriving DecidableEq

/-- The old test allowed every requirement with this spelling to share one
occurrence in the residual. -/
def coveredBySpelling (required residual : List Demand) : Bool :=
  required.all fun demand => (residual.map Demand.sourceText).contains demand.sourceText

/-- The residual must preserve each demanded occurrence exactly once. -/
def preservedOccurrences (required residual : List Demand) : Bool :=
  required.all fun demand => (residual.map Demand.occurrence).count demand.occurrence == 1

theorem preservation_exactly_once {required residual : List Demand} {demand : Demand}
    (preserved : preservedOccurrences required residual = true) (member : demand ∈ required) :
    (residual.map Demand.occurrence).count demand.occurrence = 1 := by
  simpa using List.all_eq_true.mp preserved demand member

def firstChoice : Demand := ⟨0, "Choice"⟩
def secondChoice : Demand := ⟨1, "Choice"⟩

theorem spelling_can_hide_a_discarded_evaluation :
    coveredBySpelling [firstChoice, secondChoice] [firstChoice] = true ∧
      preservedOccurrences [firstChoice, secondChoice] [firstChoice] = false := by decide

theorem an_evaluation_cannot_be_duplicated :
    preservedOccurrences [firstChoice] [firstChoice, firstChoice] = false := by decide

/-! ## Restoring suspensions by occurrence identity

This leaf-list model follows the evaluator's newest-first expansion. The
body of a later suspension can refer to an earlier one. At each expansion
the corresponding marker needs to occur once in the current residual.
-/

inductive ResidualPiece where
  | literal (text : String)
  | marker (occurrence : Nat)
  deriving DecidableEq

structure Suspension where
  occurrence : Nat
  body : List ResidualPiece

def expand (suspension : Suspension) (residual : List ResidualPiece) : List ResidualPiece :=
  residual.flatMap fun piece =>
    if piece = .marker suspension.occurrence then suspension.body else [piece]

def restore (residual : List ResidualPiece) : List Suspension → Option (List ResidualPiece)
  | [] => some residual
  | suspension :: older =>
    if residual.count (.marker suspension.occurrence) = 1 then
      restore (expand suspension residual) older
    else none

inductive LinearRestore : List Suspension → List ResidualPiece → List ResidualPiece → Prop where
  | done (residual) : LinearRestore [] residual residual
  | step {suspension older residual result} :
      residual.count (.marker suspension.occurrence) = 1 →
      LinearRestore older (expand suspension residual) result →
      LinearRestore (suspension :: older) residual result

theorem restore_sound {suspensions : List Suspension} {residual result : List ResidualPiece}
    (h : restore residual suspensions = some result) : LinearRestore suspensions residual result := by
  induction suspensions generalizing residual with
  | nil =>
    cases h
    exact .done _
  | cons suspension older ih =>
    simp only [restore] at h
    split at h
    next once => exact .step once (ih h)
    next => contradiction

theorem restore_complete {suspensions : List Suspension} {residual result : List ResidualPiece}
    (h : LinearRestore suspensions residual result) : restore residual suspensions = some result := by
  induction h with
  | done => rfl
  | step once _ restored => simp [restore, once, restored]

theorem restores_nested_evaluation :
    restore [.marker 1] [⟨1, [.literal "S", .marker 0]⟩, ⟨0, [.literal "Choice"]⟩] =
      some [.literal "S", .literal "Choice"] := by decide

theorem restore_checks_identity_and_multiplicity :
    restore [.marker 0] [⟨1, [.literal "Choice"]⟩, ⟨0, [.literal "Choice"]⟩] = none ∧
    restore [.marker 0, .marker 0] [⟨0, [.literal "Choice"]⟩] = none := by decide

/-! ## Gathering index facts before checking pending equalities -/

abbrev IndexEnv := Nat → Option Bool
abbrev Fact := Nat × Bool

def satisfiesFact (env : IndexEnv) (fact : Fact) : Prop := env fact.1 = some fact.2

def preservesFacts (first last : IndexEnv) : Prop :=
  ∀ fact, satisfiesFact first fact → satisfiesFact last fact

def addFact (env : IndexEnv) (fact : Fact) : Option IndexEnv :=
  match env fact.1 with
  | none => some fun index => if index = fact.1 then some fact.2 else env index
  | some value => if value = fact.2 then some env else none

theorem addFact_sound {env next : IndexEnv} {fact : Fact} (h : addFact env fact = some next) :
    preservesFacts env next ∧ satisfiesFact next fact := by
  unfold addFact at h
  split at h
  next empty =>
    cases h
    constructor
    · intro prior known
      unfold satisfiesFact at known ⊢
      by_cases same : prior.1 = fact.1
      · simp [same, empty] at known
      · simp [same, known]
    · simp [satisfiesFact]
  next value known =>
    split at h
    next yes =>
      cases h
      exact ⟨fun _ factHeld => factHeld, by simpa [satisfiesFact, yes] using known⟩
    next => contradiction

def collectFacts (env : IndexEnv) : List Fact → Option IndexEnv
  | [] => some env
  | fact :: rest => do
    let next ← addFact env fact
    collectFacts next rest

theorem collectFacts_sound {env final : IndexEnv} {facts : List Fact}
    (h : collectFacts env facts = some final) :
    preservesFacts env final ∧ ∀ fact ∈ facts, satisfiesFact final fact := by
  induction facts generalizing env with
  | nil =>
    cases h
    exact ⟨fun _ known => known, by simp⟩
  | cons fact rest ih =>
    cases step : addFact env fact with
    | none => simp [collectFacts, step] at h
    | some next =>
      have tail : collectFacts next rest = some final := by simpa [collectFacts, step] using h
      obtain ⟨keeps, new⟩ := addFact_sound step
      obtain ⟨keepsNext, known⟩ := ih tail
      refine ⟨fun prior held => keepsNext prior (keeps prior held), ?_⟩
      intro checked member
      rcases List.mem_cons.mp member with same | inRest
      · exact keepsNext checked (same ▸ new)
      · exact known checked inRest

structure Obligation where
  index : Nat
  agrees : Bool → Bool

def Obligation.check (obligation : Obligation) (env : IndexEnv) : Bool :=
  (env obligation.index).elim false obligation.agrees

structure Argument where
  facts : List Fact
  pending : List Obligation

def solveArguments (arguments : List Argument) : Option IndexEnv :=
  match collectFacts (fun _ => none) (arguments.flatMap Argument.facts) with
  | none => none
  | some env =>
    if (arguments.flatMap Argument.pending).all (·.check env) then some env else none

theorem solveArguments_sound {arguments : List Argument} {env : IndexEnv}
    (h : solveArguments arguments = some env) :
    ∀ argument ∈ arguments,
      (∀ fact ∈ argument.facts, satisfiesFact env fact) ∧
      (∀ obligation ∈ argument.pending, obligation.check env = true) := by
  unfold solveArguments at h
  cases step : collectFacts (fun _ => none) (arguments.flatMap Argument.facts) with
  | none => simp [step] at h
  | some final =>
    simp only [step] at h
    split at h
    next all =>
      cases h
      intro argument member
      exact ⟨fun fact hfact => (collectFacts_sound step).2 fact
        (List.mem_flatMap.mpr ⟨argument, member, hfact⟩),
        fun obligation hobs => List.all_eq_true.mp all obligation
          (List.mem_flatMap.mpr ⟨argument, member, hobs⟩)⟩
    next => contradiction

/-- The typing judgment depends on the argument evidence, independent of how
the checker schedules the constraints. -/
theorem argument_constraints_permute {left right : List Argument} (order : left.Perm right)
    (env : IndexEnv) :
    (∀ argument ∈ left,
      (∀ fact ∈ argument.facts, satisfiesFact env fact) ∧
      (∀ obligation ∈ argument.pending, obligation.check env = true)) ↔
    (∀ argument ∈ right,
      (∀ fact ∈ argument.facts, satisfiesFact env fact) ∧
      (∀ obligation ∈ argument.pending, obligation.check env = true)) := by
  constructor <;> intro check argument member
  · exact check argument (order.mem_iff.mpr member)
  · exact check argument (order.mem_iff.mp member)

def leftArgument : Argument := ⟨[(0, true)], [⟨1, not⟩]⟩
def rightArgument : Argument := ⟨[(1, false)], [⟨0, id⟩]⟩

def inferredPair (arguments : List Argument) : Option (Option Bool × Option Bool) :=
  (solveArguments arguments).map fun env => (env 0, env 1)

theorem jointly_blocked_arguments_solve_in_both_orders :
    inferredPair [leftArgument, rightArgument] = some (some true, some false) ∧
      inferredPair [rightArgument, leftArgument] = some (some true, some false) := by decide

end Mettapedia.Languages.MeTTa.HE.ConversionObligations
