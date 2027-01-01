module

public import Mettapedia.GSLT.Compilation.Correctness.ExplicitContexts
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.NamesAsTerms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement

/-!
# Applying a rule to an open judgment

A rule unknown takes its declared parameters followed by the ambient object
context. A field of the judgment can bind further variables. These reach a
rule unknown only through the arguments written at that occurrence.

The caller and the rule have disjoint names. The solver receives the two
judgments before either assignment is known. Its remaining equations
describe possible pairs of assignments into every subsequent frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)
open RuleSyntax.Contextual (extend weakenNames canonicalOpening copair)
open HypotheticalJudgments (JudgmentAt)
open ContextualResidual (Problem Models)
open ContextualRigidSolver (ModelsResult)
open ContextualFrameWorklist (Result)
open ContextualAnswerRefinement (Recovered recovered_iff)

section Judgments

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
  {D B E : Frame S} {Γ : Ctx S}

/-- Each unknown of the rule gets access to the caller's object context. -/
abbrev raised (D : Frame S) (Γ : Ctx S) : Frame S :=
  ⟨D.Names, fun i => ((D.arity i).1 ++ Γ, (D.arity i).2)⟩

abbrev joint (D B : Frame S) (Γ : Ctx S) := extend S B (raised D Γ)

def together (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ) :
    Assignment (joint D B Γ).arity E.arity :=
  copair (N := raised D Γ) S a θ

def vacant (B : Frame S) (Γ : Ctx S) : Sub (signature S B.arity) [] Γ :=
  fun _ x => nomatch x

def applyRule (θ : OpenAssignment D.arity E.arity Γ) (rule : JudgmentAt arity D []) :
    JudgmentAt arity E Γ :=
  ⟨rule.head, OpenAssignment.actArgs θ (fun _ x => .var x) (vacant E Γ) rule.arguments⟩

def opened (B : Frame S) (Γ : Ctx S) (rule : JudgmentAt arity D []) :
    JudgmentAt arity (joint D B Γ) Γ :=
  applyRule (canonicalOpening S B (raised D Γ)) rule

theorem read_opened (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ)
    (rule : JudgmentAt arity D []) :
    (opened B Γ rule).instantiate (together a θ) = applyRule θ rule := by
  refine congrArg (JudgmentAt.mk rule.head) ?_
  unfold opened applyRule
  rw [OpenAssignment.instantiateArgs_actArgs]
  exact congrArg₂ (fun η κ => OpenAssignment.actArgs η (fun _ x => .var x) κ rule.arguments)
    (HypotheticalJudgments.copair_opening (N := raised D Γ) a θ)
    (funext fun _ => funext fun v => nomatch v)

theorem read_goal (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ)
    (goal : JudgmentAt arity B Γ) :
    (goal.instantiate (weakenNames S B (raised D Γ))).instantiate (together a θ) =
      goal.instantiate a := by
  rw [JudgmentAt.instantiate_instantiate, together, HypotheticalJudgments.copair_own]

section Solving

variable [DecidableEq Head] [∀ s, DecidableEq (S.Op s)]

/-- A head mismatch or a rigid clash rules out this particular occurrence.
Otherwise the remaining equations keep their original binding contexts. -/
def compareFields (p q : JudgmentAt arity B Γ) : Option (Problem B.arity) :=
  if h : p.head = q.head then
    ContextualRigidSolver.arguments (S := S) p.arguments (h.symm ▸ q.arguments)
  else none

theorem compare_iff (a : Assignment B.arity E.arity) (p q : JudgmentAt arity B Γ) :
    ModelsResult a (compareFields p q) ↔ p.instantiate a = q.instantiate a := by
  obtain ⟨i,xs⟩ := p
  obtain ⟨j,ys⟩ := q
  by_cases same : i = j
  · subst j
    simp [compareFields, ContextualRigidSolver.models_arguments, JudgmentAt.instantiate]
  · simp [compareFields, same, ModelsResult, JudgmentAt.instantiate]

def prepare (rule : JudgmentAt arity D []) (goal : JudgmentAt arity B Γ) :
    Option (Problem (joint D B Γ).arity) :=
  compareFields (opened B Γ rule) (goal.instantiate (weakenNames S B (raised D Γ)))

theorem prepare_iff (rule : JudgmentAt arity D []) (goal : JudgmentAt arity B Γ)
    (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ) :
    ModelsResult (together a θ) (prepare rule goal) ↔ applyRule θ rule = goal.instantiate a := by
  rw [prepare, compare_iff, read_opened, read_goal]

/-- A suspended rule application. Its frame can change during solving.
The original names are still read through the returned substitution. -/
abbrev Attempt (F : Frame S) := Option (Σ p : Problem F.arity, Result p)

def represents {F : Frame S} (job : Attempt F) (w : Assignment F.arity E.arity) : Prop :=
  match job with
  | none => False
  | some q => Recovered q.2 w

variable [DecidableEq S.Srt] [DecidableEq B.Names] [DecidableEq D.Names]

/-- First expose the conclusion equations. Later constraints on any
of the original unknowns pass through the solver's actual residual. -/
def search (rule : JudgmentAt arity D []) (goal : JudgmentAt arity B Γ)
    (first later : Nat) (extra : Problem (joint D B Γ).arity) : Attempt (joint D B Γ) :=
  (prepare rule goal).map fun p =>
    ⟨p ++ extra, (ContextualFrameWorklist.run first (joint D B Γ).arity p).resume later extra⟩

theorem solutions (rule : JudgmentAt arity D []) (goal : JudgmentAt arity B Γ)
    (first later : Nat) (extra : Problem (joint D B Γ).arity)
    (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ) :
    represents (search rule goal first later extra) (together a θ) ↔
      applyRule θ rule = goal.instantiate a ∧ Models (together a θ) extra := by
  rw [← prepare_iff, search]
  cases prepare rule goal with
  | none => simp [represents, ModelsResult]
  | some p =>
    simp only [Option.map_some, represents, recovered_iff,
      ContextualResidual.models_append, ModelsResult]

/-- Derivation checking fixes the caller even if the solver can also
find a solution by specializing one of its names. -/
theorem fixed (rule : JudgmentAt arity D []) (goal : JudgmentAt arity B Γ)
    (fuel : Nat) (θ : OpenAssignment D.arity B.arity Γ) :
    represents (search rule goal fuel 0 []) (together (generator B.arity) θ) ↔
      applyRule θ rule = goal := by
  rw [solutions, and_iff_left (by simp [Models])]
  have id : goal.instantiate (generator B.arity) = goal :=
    congrArg (JudgmentAt.mk goal.head) (instantiateArgs_identity goal.arguments)
  rw [id]

end Solving

/-- A completion is an assignment to the *returned* frame, including
any helpers introduced by the solver. It produces both original maps. -/
structure Completion {F : Frame S} (job : Attempt F) (E : Frame S) where
  equations : Problem F.arity
  update : ContextualFrameUpdate.Update equations
  returned : job = some ⟨equations, .residual update⟩
  fill : Assignment update.declaration E.arity
  solves : Models fill update.remaining

namespace Completion

variable {F : Frame S} {job : Attempt F} (c : Completion job E)

def read : Assignment F.arity E.arity := Assignment.compose c.fill c.update.answer

theorem represented : represents job c.read := by
  obtain ⟨p, u, rfl, τ, model⟩ := c
  exact ⟨u, rfl, τ, model, rfl⟩

theorem exists_iff (w : Assignment F.arity E.arity) :
    (∃ c : Completion job E, c.read = w) ↔ represents job w := by
  constructor
  · rintro ⟨c, rfl⟩
    exact c.represented
  · cases job with
    | none => exact False.elim
    | some q =>
      obtain ⟨p, r⟩ := q
      change Recovered r w → _
      rintro ⟨u, rfl, τ, model, rfl⟩
      exact ⟨⟨p, u, rfl, τ, model⟩, rfl⟩

variable {j : Attempt (joint D B Γ)} (b : Completion j E)

def caller : Assignment B.arity E.arity := fun i => b.read (.inl i)

def localValues : OpenAssignment D.arity E.arity Γ := fun i => b.read (.inr i)

theorem both : together b.caller b.localValues = b.read := by
  funext i
  cases i <;> rfl

theorem pair_iff (a : Assignment B.arity E.arity) (θ : OpenAssignment D.arity E.arity Γ) :
    (∃ b : Completion j E, b.caller = a ∧ b.localValues = θ) ↔ represents j (together a θ) := by
  rw [← exists_iff]
  apply exists_congr
  intro b
  constructor
  · rintro ⟨rfl, rfl⟩
    exact b.both.symm
  · intro eq
    exact ⟨funext fun i => congrFun eq (.inl i), funext fun i => congrFun eq (.inr i)⟩

end Completion

end Judgments

section Rules

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Query Facts Test Code supply unit empty)
open FamilyFormation
open ExplicitContexts (Task Label Body Fact thread)
open Hosting.Premises

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}
  (F : ElaboratedFamily cs rs)
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

private theorem supplied (s : F.Site) {Ω : List (Ty H V)} (σ : ArgumentsOf F (V := V) s)
    (θ : AssignmentOf F B Ω s σ) :
    applyRule θ (SortInstantiation.atContext σ (F.conclusion s)) =
      supply θ (unit B) (empty B) (SortInstantiation.atContext σ (F.conclusion s)) := by
  have eq : vacant B Ω = empty B := funext fun _ => funext fun x => nomatch x
  unfold applyRule
  rw [eq]
  rfl

variable [DecidableEq V] [DecidableEq B.Names] [DecidableEq (Occurrence rs V)]
  [∀ s, DecidableEq ((Constructor.signature (CollectionSplices.extend cs) V).Op s)]
  [∀ s, DecidableEq (F.frame s).Names]
  (C : GuardedPremises.Interpretation B) (fuel : Nat)

/-- The compiler of the premises takes the values recovered from the
worklist. The caller must be unchanged. The label keeps the occurrence
and its whole assignment, including names used only in the premises. -/
inductive Entry : Task rs B → Label F B → Body rs B → Prop where
  | start {Γ} (j : Fact rs B Γ) :
      Entry (.start j) .start (.invoke (.ask [] j) fun _ => .yield ())
  | given {Γ} (h : Fact rs B Γ) (hs : Facts rs B Γ) (j : Fact rs B Γ) :
      Entry (.ask (h :: hs) j) .given (.invoke (.lookup (h :: hs) j) fun _ => .yield ())
  | here {Γ} (h : Fact rs B Γ) (hs : Facts rs B Γ) :
      Entry (.lookup (h :: hs) h) .here (.yield ())
  | there {Γ} (h : Fact rs B Γ) (hs : Facts rs B Γ) (j : Fact rs B Γ) :
      Entry (.lookup (h :: hs) j) .there (.invoke (.lookup hs j) fun _ => .yield ())
  | rule (s : F.Site) (Ω : List (Ty H V)) (σ : ArgumentsOf F (V := V) s)
      (hs : Facts rs B Ω) (j : Fact rs B Ω)
      (c : Completion (search (SortInstantiation.atContext σ (F.conclusion s)) j fuel 0 []) B)
      (kept : c.caller = generator B.arity)
      (b : Code rs B)
      (ready : GuardedPremises.compile C σ c.localValues (F.premises s) hs = some b) :
      Entry (.ask hs j) (.rule s Ω σ c.localValues) (thread b)

abbrev program : CallReturn.Program (Task rs B) Unit (Test B) (Label F B) where
  entry := Entry F B C fuel
  holds := Test.holds

theorem entry_iff (q : Task rs B) (r : Label F B) (code : Body rs B) :
    Entry F B C fuel q r code ↔ ExplicitContexts.Entry F B C q r code := by
  constructor
  · intro step
    cases step with
    | start => exact .start _
    | given => exact .given _ _ _
    | here => exact .here _ _
    | there => exact .there _ _ _
    | rule s Ω σ hs j c kept b ready =>
      have same := (fixed (SortInstantiation.atContext σ (F.conclusion s)) j fuel c.localValues).mp
        (Completion.pair_iff _ _ |>.mp ⟨c,kept,rfl⟩)
      rw (occs := .pos [1]) [← same, supplied F B s σ]
      exact .rule s Ω σ c.localValues hs b ready
  · intro step
    cases step with
    | start => exact .start _
    | given => exact .given _ _ _
    | here => exact .here _ _
    | there => exact .there _ _ _
    | rule s Ω σ θ hs b ready =>
      let p := SortInstantiation.atContext σ (F.conclusion s)
      obtain ⟨c,kept,values⟩ := (Completion.pair_iff _ _).mpr
        ((fixed p (applyRule θ p) fuel θ).mpr rfl)
      have usable : GuardedPremises.compile C σ c.localValues (F.premises s) hs = some b := by
        rw [values]
        exact ready
      have step := Entry.rule (F := F) (B := B) (C := C) (fuel := fuel) s Ω σ hs (applyRule θ p) c kept b usable
      unfold p at step
      rw [values, supplied F B s σ] at step
      exact step

/-- At the public call boundary all continuations, repeated hypotheses,
inference sites and answers agree. Work internal to solving is hidden. -/
theorem program_eq : program F B C fuel = ExplicitContexts.program F B C := by
  have same : Entry F B C fuel = ExplicitContexts.Entry F B C :=
    funext fun q => funext fun r => funext fun code => propext (entry_iff F B C fuel q r code)
  unfold program
  rw [same]

/-- The answer relation is the least family closed under the authored
inferences. This compares completed runs, including their local hypotheses. -/
theorem execution_iff (q : Query rs B) :
    (∃ tr, CallReturn.Evaluation (program F B C fuel) (.call (ExplicitContexts.call q)) () tr) ↔
      DerivesOf F B C q := by
  rw [program_eq, ExplicitContexts.execution_iff]

end Rules

#print axioms solutions
#print axioms fixed
#print axioms Completion.pair_iff
#print axioms program_eq
#print axioms execution_iff

end Mettapedia.GSLT.Compilation.Correctness.OpenRuleMatching
