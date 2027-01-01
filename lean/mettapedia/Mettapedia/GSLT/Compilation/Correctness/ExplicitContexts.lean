module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DefinitionCheckers
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentContinuations

/-!
# Local hypotheses as arguments of ordinary calls

A page can be run with a list of typed facts as an extra argument. Each
authored rule still has its own site and substitutions. The public entry
supplies the empty list. A premise receives its own facts in front of the
weakened list of the caller. A separate pair of rules searches this list
without firing the authored rules again at every suffix.

The proof uses the shared compilation of the premises of a firing. In the
target, no transition tests list membership or cites an arbitrary index.
Every successful lookup visits the chosen occurrence by a finite sequence
of steps. `checker_iff` applies this construction to the computed proof
family for the inferences of a definition.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ExplicitContexts

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Query Facts Test Code supply unit empty)
open FamilyFormation
open Hosting.Premises

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {rs : Schemes H Relation}

section Calls
variable {B : Frame (Constructor.signature cs V)}

abbrev Fact (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V))
    (Γ : List (Ty H V)) := JudgmentAt (SortInstantiation.arities cs rs V) B Γ

/-- All the operands of an assumed judgment travel together. This includes
the proof field when the page is the computed checker. -/
inductive Task (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) where
  | start {Γ} (j : Fact rs B Γ)
  | ask {Γ} (stack : Facts rs B Γ) (j : Fact rs B Γ)
  | lookup {Γ} (stack : Facts rs B Γ) (j : Fact rs B Γ)

def call (q : Query rs B) : Task rs B := .ask q.hypotheses q.conclusion

abbrev Body (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  CallReturn.Body (Task rs B) Unit (Test B)

def thread : Code rs B → Body rs B
  | .refuse => .refuse
  | .yield u => .yield u
  | .check t b => .check t (thread b)
  | .invoke q k => .invoke (call q) fun u => thread (k u)
  | .fresh k b => .fresh (fun i => thread (k i)) (thread b)

private theorem thread_iff (D : Task rs B → Prop) (b : Code rs B) :
    (CallReturn.withoutFresh (thread b)).holdsIn Test.holds (fun t _ => D t) () ↔
    (CallReturn.withoutFresh b).holdsIn Test.holds (fun q _ => D (call q)) () := by
  induction b with
  | refuse | yield | fresh => simp [thread, CallReturn.withoutFresh, CallReturn.Body.holdsIn]
  | check _ _ ih => simp only [thread, CallReturn.withoutFresh, CallReturn.Body.holdsIn, ih]
  | invoke _ _ ih => simp only [thread, CallReturn.withoutFresh, CallReturn.Body.holdsIn, ih]

/-- Crossing the binder prefix of a premise weakens every older fact.
The premises to its right still receive their own arguments. -/
theorem premise_stack {F : Frame (Constructor.signature cs V)} {Ω Δ Ξ : List (Ty H V)}
    (θ : Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment F.arity B.arity Ω)
    (ρ : GuardedPremises.Local B Ω Δ) (κ : GuardedPremises.Local B Ξ Δ)
    (hs : Facts rs B Δ)
    (p : HypotheticalJudgments.HypotheticalPremise (SortInstantiation.arities cs rs V) F Ξ)
    (j : Fact rs B (p.binders ++ Δ)) :
    j ∈ (GuardedPremises.request θ ρ κ hs p).hypotheses ↔
      (∃ h ∈ p.hypotheses, supply (rs := rs) θ (GuardedPremises.liftCaller p.binders ρ)
         (Mettapedia.OSLF.Binding.liftSub κ p.binders) h = j) ∨
      ∃ h ∈ hs, h.weaken p.binders = j := by
  exact List.mem_append.trans (or_congr List.mem_map List.mem_map)

end Calls

variable (F : ElaboratedFamily cs rs)
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

inductive Label where
  | start | given | here | there
  | rule (s : F.Site) (Ω : List (Ty H V)) (σ : ArgumentsOf F (V := V) s)
      (θ : AssignmentOf F B Ω s σ)

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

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
      (θ : AssignmentOf F B Ω s σ) (hs : Facts rs B Ω) (b : Code rs B)
      (ready : GuardedPremises.compile C σ θ (F.premises s) hs = some b) :
      Entry (.ask hs (supply θ (unit B) (empty B) (SortInstantiation.atContext σ (F.conclusion s))))
        (.rule s Ω σ θ) (thread b)

abbrev program : CallReturn.Program (Task rs B) Unit (Test B) (Label F B) where
  entry := Entry F B C
  holds := Test.holds

private def meaning (D : Query rs B → Prop) : Task rs B → Prop
  | .start j => D ⟨_, [], j⟩
  | .ask hs j => D ⟨_, hs, j⟩
  | .lookup hs j => j ∈ hs

private theorem sound (D : Query rs B → Prop) (closed : ClosedOf F B C (fun _ _ => True) D) :
    (program F B C).leastModel ≤ fun t _ => meaning B D t := by
  refine (program F B C).leastModel_le (answers := fun t _ => meaning B D t) ?_
  rintro t ⟨⟩ ⟨r, b, step, enabled⟩
  cases step with
  | start => exact (Exists.choose_spec enabled).1
  | given => exact closed.hypothesis (Exists.choose_spec enabled).1
  | here => exact List.mem_cons_self
  | there => exact List.mem_cons_of_mem _ (Exists.choose_spec enabled).1
  | rule s Ω σ θ hs b ready =>
    apply closed.rule s Ω trivial σ θ hs
    apply (GuardedPremises.compile_iff C σ θ D (F.premises s) hs).mp
    exact ⟨b, ready, (thread_iff (meaning B D) b).mp enabled⟩

private theorem found {Γ} (hs : Facts rs B Γ) (j : Fact rs B Γ) (mem : j ∈ hs) :
    (program F B C).leastModel (.lookup hs j) () := by
  induction hs with
  | nil => cases mem
  | cons h hs ih =>
    apply (program F B C).consequence_leastModel.le
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨_, _, .here _ _, rfl⟩
    · exact ⟨_, _, .there _ _ _, (), ih m, rfl⟩

theorem lookup_iff {Γ} (hs : Facts rs B Γ) (j : Fact rs B Γ) :
    (∃ tr, CallReturn.Evaluation (program F B C) (.call (.lookup hs j)) () tr) ↔ j ∈ hs := by
  refine ((program F B C).leastModel_iff_derivable _ ()).symm.trans ?_
  exact ⟨sound F B C _ (closedOf_derives F B C (fun _ _ => True)) _ (), found F B C hs j⟩

theorem execution_iff (q : Query rs B) :
    (∃ tr, CallReturn.Evaluation (program F B C) (.call (call q)) () tr) ↔ DerivesOf F B C q := by
  refine ((program F B C).leastModel_iff_derivable _ ()).symm.trans ?_
  constructor
  · exact sound F B C _ (closedOf_derives F B C (fun _ _ => True)) _ ()
  · intro h
    apply h (fun u => (program F B C).leastModel (call u) ())
    constructor
    · intro Γ hs j mem
      cases hs with
      | nil => cases mem
      | cons f fs =>
        exact (program F B C).consequence_leastModel.le _ ()
          ⟨_, _, .given _ _ _, (), found F B C _ j mem, rfl⟩
    · intro s Ω _ σ θ hs all
      obtain ⟨b, ready, ok⟩ := (GuardedPremises.compile_iff C σ θ
        (fun u => (program F B C).leastModel (call u) ()) (F.premises s) hs).mpr all
      exact (program F B C).consequence_leastModel.le _ ()
        ⟨_, _, .rule s Ω σ θ hs b ready, (thread_iff (fun t => (program F B C).leastModel t ()) b).mpr ok⟩

/-- A local occurrence can be selected past any prefix. The trace
length distinguishes two occurrences of the very same judgment. -/
theorem lookup_position {Γ} (j : Fact rs B Γ) (left right : Facts rs B Γ) :
    ∃ tr, CallReturn.Evaluation (program F B C)
      (.call (.lookup (left ++ j :: right) j)) () tr ∧ tr.length = 4 * left.length + 2 := by
  induction left with
  | nil => exact ⟨_, .enter (.here _ _) (.yield ()), rfl⟩
  | cons h hs ih =>
    obtain ⟨tr, run, len⟩ := ih
    refine ⟨_, .enter (.there _ _ _) (.invoke run (.yield ())), ?_⟩
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-- An empty environment never supplies a hypothesis, even if a rule
of the page could independently establish the same conclusion. -/
theorem lookup_empty {Γ} (j : Fact rs B Γ) :
    ¬ ∃ tr, CallReturn.Evaluation (program F B C) (.call (.lookup [] j)) () tr := by
  rw [lookup_iff]
  exact List.not_mem_nil

theorem start_iff {Γ} (j : Fact rs B Γ) :
    (∃ tr, CallReturn.Evaluation (program F B C) (.call (.start j)) () tr) ↔
      DerivesOf F B C ⟨Γ, [], j⟩ := by
  constructor
  · intro run
    exact sound F B C _ (closedOf_derives F B C (fun _ _ => True)) (.start j) ()
      (((program F B C).leastModel_iff_derivable _ ()).mpr run)
  · intro proof
    obtain ⟨_, run⟩ := (execution_iff F B C _).mpr proof
    exact ⟨_, .enter (.start j) (.invoke run (.yield ()))⟩

open JudgmentContinuations (Run)

/-- The site fixes a sort instance and one open assignment. Each premise
may bring its own binders and local facts, but every one uses that same
assignment. The continuation carries the caller's value unchanged. -/
theorem first_rule_iff (s : F.Site) (Ω : List (Ty H V))
    (σ : ArgumentsOf F (V := V) s) (θ : AssignmentOf F B Ω s σ)
    (hs : Facts rs B Ω) {X : Type} (x : X) :
    (∃ rest, Run (JudgmentContinuations.Answers.layout (program F B C))
      (.goal (.reply (.ask hs
        (supply θ (unit B) (empty B) (SortInstantiation.atContext σ (F.conclusion s)))) ())
        (.answer x))
      (some (.rule s Ω σ θ) :: rest) (.answer x)) ↔
      ∀ p ∈ F.premises s,
        GuardedPremises.Requires C σ θ (DerivesOf F B C) p (unit B) (empty B) hs := by
  rw [JudgmentContinuations.Answers.first_iff _ rfl]
  have calls : DerivesOf F B C = fun q => (program F B C).leastModel (call q) () := by
    funext q
    exact propext ((execution_iff F B C q).symm.trans
      ((program F B C).leastModel_iff_derivable _ ()).symm)
  rw [calls, ← GuardedPremises.compile_iff]
  constructor
  · rintro ⟨b,entry,held⟩
    generalize supply θ (unit B) (empty B) (SortInstantiation.atContext σ (F.conclusion s)) = j at entry
    cases entry with
    | rule s Ω σ θ hs b ready =>
      exact ⟨b,ready,(thread_iff (fun t => (program F B C).leastModel t ()) b).mp held⟩
  · rintro ⟨b,ready,held⟩
    exact ⟨_, .rule s Ω σ θ hs b ready, (thread_iff (fun t => (program F B C).leastModel t ()) b).mpr held⟩

/-- A direct lookup visits one site for each skipped occurrence, then
the site reading the chosen fact. The prefix counts repeated copies. -/
theorem lookup_steps_iff {Γ} (j : Fact rs B Γ) (hs : Facts rs B Γ)
    (sites : List (Option (Label F B))) {X : Type} (x y : X) :
    Run (JudgmentContinuations.Answers.layout (program F B C))
      (.goal (.reply (.lookup hs j) ()) (.answer x)) sites (.answer y) ↔
      x = y ∧ ∃ left right, hs = left ++ j :: right ∧
        sites = List.replicate left.length (some .there) ++ [some .here] := by
  induction hs generalizing sites with
  | nil =>
    rw [JudgmentContinuations.Answers.front_iff]
    constructor
    · rintro ⟨_,_,_,_,entry,_⟩
      cases entry
    · rintro ⟨_,left,right,empty,_⟩
      cases left <;> cases empty
  | cons h hs ih =>
    rw [JudgmentContinuations.Answers.front_iff]
    constructor
    · rintro ⟨_,_,_,rest,entry,path,rfl,finish⟩
      cases entry with
      | here =>
        cases path
        obtain ⟨value,rfl⟩ := (JudgmentContinuations.Answers.done_iff _ _ _ _).mp finish
        exact ⟨value,[],hs,rfl,rfl⟩
      | there =>
        cases path with
        | invoke _ w tail =>
          cases w
          cases tail
          obtain ⟨value,left,right,eq,trace⟩ := (ih rest).mp finish
          refine ⟨value,h :: left,right,congrArg (h :: ·) eq,?_⟩
          simp [trace,List.replicate_succ]
    · rintro ⟨rfl,left,right,eq,rfl⟩
      cases left with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨_,_,_,[],.here _ _,.yield (),rfl,.nil _⟩
      | cons a left =>
        have tails : hs = left ++ j :: right := (List.cons.inj eq).2
        refine ⟨_,_,_,_,.there _ _ _,.invoke _ () (.yield ()),?_,(ih _).mpr ⟨rfl,left,right,tails,rfl⟩⟩
        simp [List.replicate_succ]

open JudgmentsWithProofs

/-- For a definition whose premises fit its declarations, the public
entry of the computed checker succeeds with some proof exactly when the
inferences derive the declared judgment without hypotheses. Equations
here receive no extra axioms. -/
theorem checker_iff {name : String} {d : ParametricDecode.Declarations H}
    (fit : fits d = true) (fresh : H name = none) (a : Ty H V)
    {A : Frame (ParametricSource.objects d V)} (I : GuardedPremises.Interpretation A)
    (J : GuardedPremises.Interpretation (checkerFrame d fresh A))
    {Γ : List (Ty H V)} (j : DeclaredAt d A Γ) :
    (∃ p tr, CallReturn.Evaluation (program (checkerOf d fresh) (checkerFrame d fresh A) J)
      (.call (.start (proves d fresh [] p j).conclusion)) () tr) ↔
      DerivesOf (reconstructed d) A I ⟨Γ, [], stated j⟩ := by
  rw [← checkedByInferences_iff fit fresh a I J, checkedByInferences_stated_iff]
  refine exists_congr fun p => ?_
  rw [noLaws_instances, derivesWith_none]
  exact start_iff _ _ _ _

/-- Direct Transform firings for the inference-only checker. The payload
can carry the inferred statement. The two sides use the same premise
fragment and freshness conditions as the source definition. -/
theorem direct_checker_iff {name : String} {d : ParametricDecode.Declarations H}
    (fit : fits d = true) (fresh : H name = none) (a : Ty H V)
    {A : Frame (ParametricSource.objects d V)} (I : GuardedPremises.Interpretation A)
    (J : GuardedPremises.Interpretation (checkerFrame d fresh A))
    {Γ : List (Ty H V)} (j : DeclaredAt d A Γ) {X : Type} (x y : X) :
    (∃ p sites, Run (JudgmentContinuations.Answers.layout
      (program (checkerOf d fresh) (checkerFrame d fresh A) J))
      (.goal (.reply (.start (proves d fresh [] p j).conclusion) ()) (.answer x))
      sites (.answer y)) ↔
      DerivesOf (reconstructed d) A I ⟨Γ, [], stated j⟩ ∧ x = y := by
  rw [← checker_iff fit fresh a I J, ← exists_and_right]
  exact exists_congr fun p => JudgmentContinuations.Answers.run_iff _ rfl _ _ x y

/-! ## A supplied proof, with its local assumptions -/

section Supplied
set_option smartUnfolding false
variable {name : String} {d : ParametricDecode.Declarations H}
  (fresh : H name = none) (plain : untested d = true)
  {A : Frame (ParametricSource.objects d V)} [DecidableEq A.Names]
  (J : GuardedPremises.Interpretation (checkerFrame d fresh A))
  {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) A Γ)
  (j : DeclaredAt d A Γ) (p : ProofIn fresh ⟨Γ, hs, stated j⟩)
include plain

/-- A fixed term passes the Boolean proof reader exactly when the
checker inferences derive the sequent carrying this very term. -/
theorem supplied_iff :
    DerivesOf (checkerOf d fresh) (checkerFrame d fresh A) J (proves d fresh hs p j) ↔
      approves fresh ⟨Γ, hs, stated j⟩ p = true := by
  have term := (pageOf d).proves_iff_tests fresh (shownOf d) (spelling d) mem_shownOf
    (B := A) (Γ := Γ) J (E' := noLaws _) hs j p
  rw [noLaws_instances, derivesWith_none] at term
  refine term.trans (((pageOf d).isProof_iff fresh (shownOf d) (spelling d) mem_shownOf).trans ?_).symm
  refine exists_congr fun ts => and_congr_right fun left => ?_
  obtain rfl := (pageOf d).testsOf_untested fresh (shownOf d) (spelling d) mem_shownOf
    left (checks_of_untested plain)
  simp

/-- The direct machine and the proof reader agree for each proposed
proof, even under local hypotheses. The answer retains its payload. -/
theorem direct_proof_iff {X : Type} (x y : X) :
    (∃ sites, Run (JudgmentContinuations.Answers.layout
      (program (checkerOf d fresh) (checkerFrame d fresh A) J))
      (.goal (.reply (call (proves d fresh hs p j)) ()) (.answer x)) sites (.answer y)) ↔
      approves fresh ⟨Γ, hs, stated j⟩ p = true ∧ x = y := by
  rw [JudgmentContinuations.Answers.run_iff _ rfl, execution_iff, supplied_iff fresh plain]

/-- Recover the statement from the proof before consulting the proposed
conclusion. A successful firing recovers that exact statement and leaves
no test for an external solver. -/
theorem recovery_iff :
    (∃ sites, Run (JudgmentContinuations.Answers.layout
      (program (checkerOf d fresh) (checkerFrame d fresh A) J))
      (.goal (.reply (call (proves d fresh hs p j)) ()) (.answer ())) sites (.answer ())) ↔
      (pageOf d).statementOf fresh (shownOf d) (spelling d) mem_shownOf
        (suppositions d fresh hs) p =
          some ((((pageOf d).declaredThere fresh (shownOf d) (spelling d) j).weaken
            (Page.proofVariables H name V (hs.map ((pageOf d).restated fresh (shownOf d) (spelling d))).length)),
            []) := by
  rw [direct_proof_iff fresh plain, and_iff_left rfl, ← supplied_iff fresh plain J]
  have term := (pageOf d).computed_iff fresh (shownOf d) (spelling d) mem_shownOf
    (C := J) (E := noLaws _) (B' := checkerFrame d fresh A) (hs := suppositions d fresh hs)
    (p := p) (j := ((pageOf d).declaredThere fresh (shownOf d) (spelling d) j).weaken
      (Page.proofVariables H name V (hs.map ((pageOf d).restated fresh (shownOf d) (spelling d))).length))
    (assumed_named _ _)
  rw [noLaws_instances, derivesWith_none] at term
  refine term.trans ?_
  constructor
  · rintro ⟨ts, found, _⟩
    have empty := Page.Operations.statement_untested
      (L := (pageOf d).enlarged fresh (shownOf d) (spelling d)) mem_shownOf
      ((pageOf d).readable fresh (shownOf d) (spelling d) V)
      (fun s => congrArg (List.map _) (checks_of_untested plain s)) found
    exact empty ▸ found
  · intro found
    exact ⟨[], found, by simp⟩

/-- A bounded observer may decide the proof when no alternative
at the cutoff still has a pending goal. -/
theorem decision_at (n : ℕ) :
    let machine := program (checkerOf d fresh) (checkerFrame d fresh A) J
    let layout := JudgmentContinuations.Answers.layout machine
    let request : JudgmentContinuations.Job (JudgmentContinuations.Answers.signature machine) Unit :=
      .goal (.reply (call (proves d fresh hs p j)) ()) (.answer ())
    (∀ g k, ¬ JudgmentContinuations.Residual layout n request g k) →
      (JudgmentContinuations.Reached layout n request () ↔
       approves fresh ⟨Γ, hs, stated j⟩ p = true) := by
  intro machine layout request closed
  rw [← JudgmentContinuations.exhausted _ _ _ _ closed]
  exact (direct_proof_iff fresh plain J hs j p () ()).trans (and_iff_left rfl)

end Supplied

#print axioms direct_checker_iff
#print axioms direct_proof_iff
#print axioms recovery_iff
#print axioms decision_at

#print axioms lookup_steps_iff
#print axioms first_rule_iff

end Mettapedia.GSLT.Compilation.Correctness.ExplicitContexts
