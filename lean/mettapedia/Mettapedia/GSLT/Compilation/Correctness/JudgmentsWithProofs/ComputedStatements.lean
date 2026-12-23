module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.StatementProgram
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.RecordedEquality

/-!
# The computed checker finds the statement of a proof

The operations of the checker that is computed from a page can be read back: each of them shows its inference and the
sorts of this inference (`readable`). So the program of `StatementProgram` finds the statements of its proofs
(`computed_iff`).

For a sequent of the page the statement is given, and the question is whether a term proves it. `testsOf` answers with
the list of the tests that are left, or with nothing if the term is no proof of the sequent (`proves_iff_tests`,
`accepted_iff_tests`). `isProof` is a function to the truth values. It also takes a function `holds` for the tests. What
it approves is accepted if `holds` says yes only to tests that are derivable (`accepted_of_isProof`), and it is the
checker if `holds` is right about the tests that are left (`accepted_iff_isProof`).

For a definition the tests are the equations `l == r` that its inferences ask for:

* The checker that finds equalities itself accepts a sequent exactly when some term leaves a list of equations for it
  and all of them are derivable (`checked_iff_equations`). For a given term this is `accepts_iff_equations`.
* If the equations that are left can be decided, the program is the checker (`checked_iff_approves`). Whether they can
  be decided depends on the definition. If it assumes no equation, which is computed (`assumesNoEquation`), then the
  equations are left under declared judgments only (`equationsOf_hypotheses`).
* If a definition asks for no equation, which is computed (`untested`), nothing has to be decided
  (`checkedByInferences_iff_approves`). Then the definition itself derives a judgment exactly when the program approves
  some proof of it (`derivesOf_iff_approves`), also over a library of closed judgments
  (`derivesOf_library_iff_approves`).
* For proofs that show their equalities the program is the checker, for every definition and for every sequent
  (`checkedInSteps_iff_approves`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities)
open GuardedPremises (Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open RecordedProofs (Known)
open SuppliedJudgments
open FamilyFormation

variable {H : Sorts} {name : String}

/-- Hypotheses that have variables for their proofs are judgments with proofs, if none of them is a claim that is
tested. -/
theorem proved_assumed {V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {P : ProofSort H}
    {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ}
    (given : ∀ h ∈ hs, Proved h) : ∀ h ∈ assumed P hs, Proved h := by
  intro h mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
  exact (proved_decorate _ _).mpr (given _ (List.get_mem hs i))

namespace Page
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (L : Page cs decl tests) (fresh : H name = none)
  [∀ s, DecidableEq (L.Parameters s)] [∀ s, DecidableEq (L.frame s).Names]
  (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)

section Readback
variable {V : Type} [DecidableEq V]

/-- The inference that an operation of the computed checker stands for, with its sorts. The operations of the page stand
for no inference. -/
def inferenceOf : Occurrence (CollectionSplices.extend (L.vocabulary fresh rest N)) V →
    Option (Σ s : L.Site, L.Parameters s → Ty (withSort H name) V)
  | ⟨.inl (.inr s), τ⟩ =>
      if (N.names s.1).attach.all fun x => decide (τ (N.write s.1 (N.read s.1 x)) = τ x) then
        some ⟨s.1, fun u => τ (N.write s.1 u)⟩
      else none
  | ⟨.inl (.inl _), _⟩ => none
  | ⟨.inr _, _⟩ => none

theorem inferenceOf_useAt (s : L.Site) (proved : Proved (L.conclusion s))
    (σ : L.Parameters s → Ty (withSort H name) V) :
    L.inferenceOf fresh rest N ((L.useAt fresh rest N s proved).subst σ) = some ⟨s, σ⟩ := by
  change (if (N.names s).attach.all fun x => decide (σ (N.read s (N.write s (N.read s x))) = σ (N.read s x)) then
    some (⟨s, fun u => σ (N.read s (N.write s u))⟩ : Σ s : L.Site, L.Parameters s → Ty (withSort H name) V)
      else none) = _
  simp only [N.read_write, decide_true, List.all_eq_true, implies_true, ↓reduceIte]

theorem of_inferenceOf : ∀ {o : Occurrence (CollectionSplices.extend (L.vocabulary fresh rest N)) V} {s : L.Site}
    {σ : L.Parameters s → Ty (withSort H name) V}, L.inferenceOf fresh rest N o = some ⟨s, σ⟩ →
      ∃ proved, (L.useAt fresh rest N s proved).subst σ = o
  | ⟨.inl (.inr ⟨s', proved⟩), τ⟩, s, σ, found => by
      change (if (N.names s').attach.all fun x => decide (τ (N.write s' (N.read s' x)) = τ x) then
        some (⟨s', fun u => τ (N.write s' u)⟩ : Σ s : L.Site, L.Parameters s → Ty (withSort H name) V) else none) =
          some ⟨s, σ⟩ at found
      split at found
      · rename_i shows
        obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp (Option.some.inj found)
        obtain rfl := eq_of_heq same
        exact ⟨proved, congrArg (Occurrence.mk _) (funext fun x =>
          of_decide_eq_true (List.all_eq_true.mp shows x (List.mem_attach _ x)))⟩
      · cases found
  | ⟨.inl (.inl _), _⟩, _, _, found => by cases found
  | ⟨.inr _, _⟩, _, _, found => by cases found

omit [DecidableEq V] in
/-- An operation shows no unknown twice. -/
theorem nodup_shownAt (s : L.Site) : (L.shownAt fresh rest N s).Nodup := by
  refine List.nodup_append.mpr ⟨?_, (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
  · exact (nodup_record (L.claims s) (L.conclusion s) (rest s)).map Sum.inl_injective
  · intro a mem b mem' same
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp mem
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem'
    cases same

/-- **The operations of the computed checker can be read back.** -/
def readable (V : Type) [DecidableEq V] : (L.writing fresh rest N).Readable V where
  read := L.inferenceOf fresh rest N
  read_iff := ⟨L.of_inferenceOf fresh rest N, fun ⟨proved, same⟩ => same ▸ L.inferenceOf_useAt fresh rest N _ proved _⟩
  nodup := L.nodup_shownAt fresh rest N
end Readback

/-! ## The program -/

section Program
variable [DecidableEq cs.Site] [DecidableEq decl.Site] [DecidableEq L.Site]

instance : DecidableEq (L.vocabulary fresh rest N).Site :=
  inferInstanceAs (DecidableEq (cs.Site ⊕ {s : L.Site // Proved (L.conclusion s)}))

variable (every : ∀ s n, n ∈ (rest s).terms) {V : Type} [DecidableEq V]

section Statement
variable {B' : Frame (Constructor.signature (CollectionSplices.extend (L.vocabulary fresh rest N)) V)}
  [DecidableEq B'.Names] {Γ : List (Ty (withSort H name) V)}

/-- **The statement of a proof for the computed checker**, together with the tests that are left. -/
def statementOf (hs : Facts (table (withProofs (proofSort H name) (weakened (extends_withSort fresh) decl))
      (weakened (extends_withSort fresh) tests)) B' Γ)
    (p : Term (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) B') Γ ((proofSort H name).at V)) :
    Option (Answer (proofSort H name) (weakened (extends_withSort fresh) decl) (weakened (extends_withSort fresh) tests)
      B' Γ) :=
  Operations.statement (L := L.enlarged fresh rest N) every (L.readable fresh rest N V) hs p

/-- **What is left to check in a proof is a finite list of tests, and it is computed from the proof.** -/
theorem computed_iff {C : GuardedPremises.Interpretation B'} {E : Laws (weakened (extends_withSort fresh) tests) B'}
    {hs : Facts (table (withProofs (proofSort H name) (weakened (extends_withSort fresh) decl))
      (weakened (extends_withSort fresh) tests)) B' Γ} (named : Named hs) {p j} :
    DerivesWith (L.computed fresh rest N) B' C (E.instances _) ⟨Γ, hs, asked p j⟩ ↔
      ∃ ts, L.statementOf fresh rest N every hs p = some (j, ts) ∧
        ∀ test ∈ ts, DerivesWith (L.computed fresh rest N) B' C (E.instances _) test.query :=
  Operations.derivable_iff (L := L.enlarged fresh rest N) every (L.readable fresh rest N V) C E named
end Statement

section Sequents
variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} [DecidableEq B.Names]

/-- The terms that can prove the conclusion of the sequent `q`: they may use the variables for the proofs of its
hypotheses. -/
abbrev ProofFor (q : Query (table decl tests) B) :=
  Term (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) (movedFrame (L.included fresh rest N) B))
    (proofVariables H name V (q.hypotheses.map (L.restated fresh rest N)).length ++
      q.context.map (Ty.weaken (extends_withSort fresh))) ((proofSort H name).at V)

/-- The tests that a proof for the checker can leave. -/
abbrev TestOf (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) :=
  Test (proofSort H name) (weakened (extends_withSort fresh) decl) (weakened (extends_withSort fresh) tests)
    (movedFrame (L.included fresh rest N) B)

/-- **What is left to check if `p` is to prove the sequent `q`**: a list of tests. There is none if `p` has no
statement, or another one than the conclusion of `q`. -/
def testsOf (q : Query (table decl tests) B) (p : L.ProofFor fresh rest N q) :
    Option (List (L.TestOf fresh rest N B)) :=
  (L.statementOf fresh rest N every (assumed (proofSort H name) (q.hypotheses.map (L.restated fresh rest N))) p).bind
    fun a => if declared? ((L.restated fresh rest N q.conclusion).weaken (proofVariables H name V _)) = some a.1 then
      some a.2 else none

section Tests
variable {q : Query (table decl tests) B} {p : L.ProofFor fresh rest N q} {ts : List (L.TestOf fresh rest N B)}
  (left : L.testsOf fresh rest N every q p = some ts)
include left

theorem statement_of_testsOf : ∃ j, L.statementOf fresh rest N every
    (assumed (proofSort H name) (q.hypotheses.map (L.restated fresh rest N))) p = some (j, ts) := by
  obtain ⟨⟨j, ts'⟩, found, same⟩ := Option.bind_eq_some_iff.mp left
  split at same
  · obtain rfl := Option.some.inj same
    exact ⟨j, found⟩
  · cases same

/-- A page whose inferences test nothing leaves no test. -/
theorem testsOf_untested (untested : ∀ s, L.checks s = []) : ts = [] := by
  obtain ⟨_, found⟩ := L.statement_of_testsOf fresh rest N every left
  exact Operations.statement_untested (L := L.enlarged fresh rest N) every (L.readable fresh rest N V)
    (fun s => congrArg (List.map _) (untested s)) found

/-- If neither the inferences of the page nor the sequent assumes a claim that is tested, then every test is left under
judgments with proofs only. -/
theorem testsOf_hypotheses (own : ∀ s, (∀ a ∈ L.asks s, ∀ h ∈ a.hypotheses, Proved h) ∧
      ∀ c ∈ L.checks s, ∀ h ∈ c.hypotheses, Proved h) (given : ∀ h ∈ q.hypotheses, Proved h) :
    ∀ test ∈ ts, ∀ h ∈ test.hypotheses, Proved h := by
  obtain ⟨_, found⟩ := L.statement_of_testsOf fresh rest N every left
  refine Operations.statement_hypotheses (L := L.enlarged fresh rest N) every (L.readable fresh rest N V)
    (fun s => ⟨fun a mem h inside => ?_, fun c mem h inside => ?_⟩) (proved_assumed fun h mem => ?_) found
  · obtain ⟨a, present, rfl⟩ := List.mem_map.mp mem
    obtain ⟨h, assumed, rfl⟩ := List.mem_map.mp inside
    exact (own s).1 a present h assumed
  · obtain ⟨c, present, rfl⟩ := List.mem_map.mp mem
    obtain ⟨h, assumed, rfl⟩ := List.mem_map.mp inside
    exact (own s).2 c present h assumed
  · obtain ⟨h, assumed, rfl⟩ := List.mem_map.mp mem
    exact given h assumed
end Tests

variable (C' : GuardedPremises.Interpretation (movedFrame (L.included fresh rest N) B))
  {E' : Laws (weakened (extends_withSort fresh) tests) (movedFrame (L.included fresh rest N) B)}

/-- **A term `p` proves a declared judgment `j`** exactly when the program leaves a list of tests for the two, and all
of these tests are derivable. -/
theorem proves_iff_tests {Γ : List (Ty H V)} (hs : Facts (table decl tests) B Γ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ) (p : L.ProofFor fresh rest N ⟨Γ, hs, plain j⟩) :
    DerivesWith (L.computed fresh rest N) _ C' (E'.instances _)
        ⟨_, assumed (proofSort H name) (hs.map (L.restated fresh rest N)),
          asked p ((L.declaredThere fresh rest N j).weaken (proofVariables H name V _))⟩ ↔
      ∃ ts, L.testsOf fresh rest N every ⟨Γ, hs, plain j⟩ p = some ts ∧
        ∀ test ∈ ts, DerivesWith (L.computed fresh rest N) _ C' (E'.instances _) test.query := by
  refine (L.computed_iff fresh rest N every (assumed_named _ _)).trans
    (exists_congr fun ts => and_congr_left fun _ => ?_)
  have goal : (L.restated fresh rest N (plain j)).weaken
      (proofVariables H name V (hs.map (L.restated fresh rest N)).length) =
        plain ((L.declaredThere fresh rest N j).weaken (proofVariables H name V _)) := rfl
  unfold testsOf
  rw [Option.bind_eq_some_iff]
  constructor
  · intro found
    refine ⟨_, found, ite_eq_left ?_⟩
    exact declared?_iff.mpr goal
  · rintro ⟨⟨j, ts'⟩, found, same⟩
    split at same
    · rename_i equal
      obtain rfl := Option.some.inj same
      obtain rfl := plain_injective (goal.symm.trans (declared?_iff.mp equal))
      exact found
    · cases same

/-- **The computed checker accepts a sequent** with a declared judgment as its conclusion exactly when some term is a
proof of it up to a list of tests, and all of these tests are derivable. -/
theorem accepted_iff_tests (q : Query (table decl tests) B) (declared : Proved q.conclusion) :
    L.Accepted fresh rest N C' E' q ↔ ∃ p ts, L.testsOf fresh rest N every q p = some ts ∧
      ∀ test ∈ ts, DerivesWith (L.computed fresh rest N) _ C' (E'.instances _) test.query := by
  obtain ⟨Γ, hs, ⟨⟨i | e, τ⟩, xs⟩⟩ := q
  case inr => cases declared
  exact (L.accepted_plain_iff fresh rest N C' hs ⟨⟨i, τ⟩, xs⟩).trans
    (exists_congr (L.proves_iff_tests fresh rest N every C' hs ⟨⟨i, τ⟩, xs⟩))

/-! ### With a decision for the tests -/

/-- **Whether `p` proves the sequent `q`**, where `holds` says which tests hold. Without it no test may be left. -/
def isProof (q : Query (table decl tests) B) (p : L.ProofFor fresh rest N q)
    (holds : L.TestOf fresh rest N B → Bool := fun _ => false) : Bool :=
  match L.testsOf fresh rest N every q p with
  | some ts => ts.all holds
  | none => false

theorem isProof_iff {q : Query (table decl tests) B} {p : L.ProofFor fresh rest N q}
    {holds : L.TestOf fresh rest N B → Bool} : L.isProof fresh rest N every q p holds = true ↔
      ∃ ts, L.testsOf fresh rest N every q p = some ts ∧ ∀ test ∈ ts, holds test = true := by
  unfold isProof
  split
  · rename_i ts found
    simp only [found, List.all_eq_true, Option.some.injEq, exists_eq_left']
  · rename_i found
    simp only [found, Bool.false_eq_true, reduceCtorEq, false_and, exists_const]

/-- **What the program approves is accepted**, if `holds` says yes only to tests that are derivable. -/
theorem accepted_of_isProof {q : Query (table decl tests) B} (declared : Proved q.conclusion) {p}
    {holds : L.TestOf fresh rest N B → Bool} (sound : ∀ test, holds test = true →
      DerivesWith (L.computed fresh rest N) _ C' (E'.instances _) test.query)
    (approved : L.isProof fresh rest N every q p holds = true) : L.Accepted fresh rest N C' E' q := by
  obtain ⟨ts, left, all⟩ := (L.isProof_iff fresh rest N every).mp approved
  exact (L.accepted_iff_tests fresh rest N every C' q declared).mpr
    ⟨p, ts, left, fun test mem => sound test (all test mem)⟩

/-- **If `holds` is right about the tests that are left, the program is the checker**: a sequent is accepted exactly
when the program approves some proof of it. -/
theorem accepted_iff_isProof (q : Query (table decl tests) B) (declared : Proved q.conclusion)
    {holds : L.TestOf fresh rest N B → Bool}
    (right : ∀ p ts, L.testsOf fresh rest N every q p = some ts → ∀ test ∈ ts, (holds test = true ↔
      DerivesWith (L.computed fresh rest N) _ C' (E'.instances _) test.query)) :
    L.Accepted fresh rest N C' E' q ↔ ∃ p, L.isProof fresh rest N every q p holds = true := by
  refine (L.accepted_iff_tests fresh rest N every C' q declared).trans (exists_congr fun p => ?_)
  refine Iff.trans ?_ (L.isProof_iff fresh rest N every).symm
  exact exists_congr fun ts => and_congr_right fun left => forall₂_congr fun test mem => (right p ts left test mem).symm

/-- **On a page whose inferences test nothing, the program is the checker.** -/
theorem accepted_iff_isProof_untested (untested : ∀ s, L.checks s = []) (q : Query (table decl tests) B)
    (declared : Proved q.conclusion) :
    L.Accepted fresh rest N C' E' q ↔ ∃ p, L.isProof fresh rest N every q p = true :=
  L.accepted_iff_isProof fresh rest N every C' q declared fun p ts left test mem => by
    obtain rfl := L.testsOf_untested fresh rest N every left untested
    cases mem
end Sequents

end Program

/-! ## Writing a proof -/

section Writing
variable {V : Type} {B' : Frame (Constructor.signature (CollectionSplices.extend (L.vocabulary fresh rest N)) V)}
  {Γ : List (Ty (withSort H name) V)}

/-- **The proof that ends with the inference `s`** at the sorts `σ`. The list `shown` says what stands in it: the
unknowns that it records, and a proof of every premise. It is computed from the inference, so `contents` holds by
evaluation. -/
def proofBy (s : L.Site) (proved : Proved (L.conclusion s)) (σ : L.Parameters s → Ty (withSort H name) V)
    {shown : List (List (Ty (withSort H name) V) × Ty (withSort H name) V)}
    (contents : ((L.useAt fresh rest N s proved).subst σ).arity Constructor.fields = shown)
    (xs : Args (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) B') shown Γ) :
    Term (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) B') Γ ((proofSort H name).at V) :=
  .op (S := ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) B')
    (.inl ⟨.declared ((L.useAt fresh rest N s proved).subst σ), rfl⟩)
    (castArgsArity (T := ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N)) B') contents.symm xs)

end Writing

end Page

/-! ## The program of a definition -/

section Definition

/-- Sites are compared by the place of the inference and by its sort arguments. -/
theorem siteKey_injective (d : Declarations H) :
    Function.Injective fun s : Site d => (⟨s.position, s.arguments⟩ : Σ i, Arguments d i) := by
  rintro ⟨i, ts, body, checked⟩ ⟨i', ts', body', checked'⟩ same
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp same
  obtain rfl := eq_of_heq same
  obtain rfl := Except.ok.inj (checked.symm.trans checked')
  rfl

instance (d : Declarations H) : DecidableEq (Site d) := (siteKey_injective d).decidableEq

instance (d : Declarations H) : DecidableEq (pageOf d).Site := inferInstanceAs (DecidableEq (Site d))

instance (cs : List (Scheme H Constructor)) : DecidableEq (Schemes.ofList cs).Site :=
  inferInstanceAs (DecidableEq (Fin cs.length))

/-- The inference at a position of the definition, as the reader finds it. -/
def siteAt (d : Declarations H) (i : Position d) : Except String (Site d) := do
  let ts ← ParametricSource.choices (← SortInference.constraints d (d.rules.get i).body)
  match checked : validate d i ts with
  | .ok body => return ⟨i, ts, body, checked⟩
  | .error message => throw message

variable {d : Declarations H} (fresh : H name = none)

theorem mem_shownOf (s : (pageOf d).Site) (n : ((pageOf d).frame s).Names) : n ∈ (shownOf d s).terms :=
  List.mem_finRange n

/-! ### What is computed from the readings -/

/-- Whether every inference is read and passes a test. -/
def everyReading (d : Declarations H) (test : Reading d → Bool) : Bool :=
  match readings d with
  | .ok rs => rs.all test
  | .error _ => false

theorem of_everyReading {test : Reading d → Bool} (all : everyReading d test = true) (s : Site d) :
    test s.reading = true := by
  unfold everyReading at all
  split at all
  · rename_i rs found
    exact List.all_eq_true.mp all _ ((reading_mem found _).mpr ⟨s, rfl⟩)
  · cases all

/-- **Whether a definition tests nothing**: no inference asks for an equation `l == r`. -/
def untested (d : Declarations H) : Bool :=
  everyReading d fun r => r.body.1.all fun
    | .claim q => q.judgment.head.index.isLeft
    | _ => true

/-- **Whether a definition assumes no equation**: no premise of an inference has a hypothesis `l == r`. -/
def assumesNoEquation (d : Declarations H) : Bool :=
  everyReading d fun r => r.body.1.all fun
    | .claim q => q.hypotheses.all fun h => h.head.index.isLeft
    | _ => true

set_option smartUnfolding false in
theorem checks_of_untested (none : untested d = true) (s : (pageOf d).Site) : (pageOf d).checks s = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun p mem => ?_
  have asks := List.all_eq_true.mp (of_everyReading none s) p mem
  cases p with
  | claim q =>
      obtain ⟨bs, hs, ⟨⟨i, τ⟩, xs⟩⟩ := q
      cases i with
      | inl i => rfl
      | inr e => cases asks
  | _ => rfl

set_option smartUnfolding false in
theorem proved_of_assumesNoEquation (none : assumesNoEquation d = true) (s : (pageOf d).Site) :
    (∀ a ∈ (pageOf d).asks s, ∀ h ∈ a.hypotheses, Proved h) ∧
      ∀ c ∈ (pageOf d).checks s, ∀ h ∈ c.hypotheses, Proved h := by
  have here := List.all_eq_true.mp (of_everyReading none s)
  constructor
  · intro a mem h inside
    obtain ⟨p, present, found⟩ := List.mem_filterMap.mp mem
    have assumes := here p present
    unfold askOf at found
    split at found
    · obtain rfl := Option.some.inj found
      exact List.all_eq_true.mp assumes h inside
    · cases found
  · intro c mem h inside
    obtain ⟨p, present, found⟩ := List.mem_filterMap.mp mem
    have assumes := here p present
    unfold checkOf at found
    split at found
    · obtain rfl := Option.some.inj found
      exact List.all_eq_true.mp assumes h inside
    · cases found

/-! ### Equations are left -/

section Checker
set_option smartUnfolding false

variable {V : Type} [DecidableEq V] {B : Frame (objects d V)} [DecidableEq B.Names]

/-- The terms that can prove a sequent of the definition. They may use the variables for the proofs of its
hypotheses. -/
abbrev ProofIn (q : Query (ParametricSource.relations d) B) := (pageOf d).ProofFor fresh (shownOf d) (spelling d) q

/-- An equation that a proof leaves, with its context and its hypotheses. -/
abbrev Equation (B : Frame (objects d V)) := (pageOf d).TestOf fresh (shownOf d) (spelling d) B

/-- **What is left to check if `p` is to prove the sequent `q`**: a list of equations, each with its context and its
hypotheses. -/
abbrev equationsOf (q : Query (ParametricSource.relations d) B) (p : ProofIn fresh q) :
    Option (List (Equation fresh B)) :=
  (pageOf d).testsOf fresh (shownOf d) (spelling d) mem_shownOf q p

/-- **Whether `p` proves the sequent `q`**, where `holds` says which equations hold. Without it no equation may be
left. -/
abbrev approves (q : Query (ParametricSource.relations d) B) (p : ProofIn fresh q)
    (holds : Equation fresh B → Bool := fun _ => false) : Bool :=
  (pageOf d).isProof fresh (shownOf d) (spelling d) mem_shownOf q p holds

/-- **The checker accepts the term `p` as a proof of `j`** exactly when the program leaves a list of equations for the
two, and all of them are derivable. -/
theorem accepts_iff_equations (C : GuardedPremises.Interpretation (checkerFrame d fresh B)) {Γ : List (Ty H V)}
    (hs : Facts (ParametricSource.relations d) B Γ) (j : DeclaredAt d B Γ) (p : ProofIn fresh ⟨Γ, hs, stated j⟩) :
    Accepts d fresh C (proves d fresh hs p j) ↔
      ∃ ts, equationsOf fresh ⟨Γ, hs, stated j⟩ p = some ts ∧ ∀ test ∈ ts, Accepts d fresh C test.query :=
  (pageOf d).proves_iff_tests fresh (shownOf d) (spelling d) mem_shownOf C hs j p

/-- **For the checker that finds equalities itself**: it accepts a sequent exactly when the program finds this sequent
for some proof, and all equations that it leaves are derivable. -/
theorem checked_iff_equations (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
    (q : Query (ParametricSource.relations d) B) (declared : q.conclusion.head.index.isLeft = true) :
    Checked d fresh C q ↔
      ∃ p ts, equationsOf fresh q p = some ts ∧ ∀ test ∈ ts, Accepts d fresh C test.query :=
  (pageOf d).accepted_iff_tests fresh (shownOf d) (spelling d) mem_shownOf C q declared

/-- **If neither the definition nor the sequent assumes an equation**, then every equation is left under declared
judgments only. -/
theorem equationsOf_hypotheses (none : assumesNoEquation d = true) {q : Query (ParametricSource.relations d) B}
    (given : ∀ h ∈ q.hypotheses, h.head.index.isLeft = true) {p : ProofIn fresh q} {ts}
    (left : equationsOf fresh q p = some ts) : ∀ test ∈ ts, ∀ h ∈ test.hypotheses, Proved h :=
  (pageOf d).testsOf_hypotheses fresh (shownOf d) (spelling d) mem_shownOf left (proved_of_assumesNoEquation none) given

/-- **What the program approves is accepted**, if `holds` says yes only to equations that are derivable. -/
theorem checked_of_approves (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
    {q : Query (ParametricSource.relations d) B} (declared : q.conclusion.head.index.isLeft = true)
    {p : ProofIn fresh q} {holds : Equation fresh B → Bool}
    (sound : ∀ test, holds test = true → Accepts d fresh C test.query)
    (approved : approves fresh q p holds = true) : Checked d fresh C q :=
  (pageOf d).accepted_of_isProof fresh (shownOf d) (spelling d) mem_shownOf C declared sound approved

/-- **If the equations that are left can be decided, the program is the checker.** -/
theorem checked_iff_approves (C : GuardedPremises.Interpretation (checkerFrame d fresh B))
    (q : Query (ParametricSource.relations d) B) (declared : q.conclusion.head.index.isLeft = true)
    {holds : Equation fresh B → Bool} (right : ∀ p ts, equationsOf fresh q p = some ts → ∀ test ∈ ts,
      (holds test = true ↔ Accepts d fresh C test.query)) :
    Checked d fresh C q ↔ ∃ p, approves fresh q p holds = true :=
  (pageOf d).accepted_iff_isProof fresh (shownOf d) (spelling d) mem_shownOf C q declared right

/-- **For a definition that asks for no equation the program is the checker.** -/
theorem checkedByInferences_iff_approves (none : untested d = true)
    (C : GuardedPremises.Interpretation (checkerFrame d fresh B)) (q : Query (ParametricSource.relations d) B)
    (declared : q.conclusion.head.index.isLeft = true) :
    CheckedByInferences d fresh C q ↔ ∃ p, approves fresh q p = true :=
  (pageOf d).accepted_iff_isProof_untested fresh (shownOf d) (spelling d) mem_shownOf C (checks_of_untested none) q
    declared

/-! ### What the definition itself derives -/

section Derives
variable (fit : fits d = true) (none : untested d = true) (a : Ty H V) (C : GuardedPremises.Interpretation B)
include fit none a

/-- **A definition that asks for no equation derives a judgment exactly when the program approves some proof of it.** -/
theorem derivesOf_iff_approves (q : Query (ParametricSource.relations d) B)
    (declared : q.conclusion.head.index.isLeft = true) :
    DerivesOf (reconstructed d) B C q ↔ ∃ p, approves fresh q p = true := by
  obtain ⟨C'⟩ := exists_interpretation (checkerFrame d fresh B)
  exact (checkedByInferences_iff fit fresh a C C' q).symm.trans
    (checkedByInferences_iff_approves fresh none C' q declared)

/-- **The same over a library**: the closed judgments `A` are given, and a proof uses finitely many of them, as
hypotheses. -/
theorem derivesOf_library_iff_approves (A : ClosedJudgment (ParametricSource.relations d) B → Prop) {Γ : List (Ty H V)}
    {hs : Facts (ParametricSource.relations d) B Γ} {j} (declared : j.head.index.isLeft = true) :
    DerivesWith (reconstructed d) B C (Lines A) ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ k ∈ used, A k) ∧
        ∃ p, approves fresh ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ p = true :=
  (derivesOf_lines_iff fit C A).trans (exists_congr fun _ => and_congr_right fun _ =>
    derivesOf_iff_approves fresh fit none a C _ declared)
end Derives

end Checker
end Definition

/-! ## Proofs that show their equalities -/

section Steps
variable {cs : Schemes H Constructor}

/-- The shape of an operation as data that can be compared. -/
def shapeKey : Shape cs → cs.Site ⊕ (Option Mettapedia.OSLF.MeTTaIL.Syntax.CollType × Nat)
  | .declared i => .inl i
  | .lambda => .inr (none, 0)
  | .substitute => .inr (none, 1)
  | .multiLambda n => .inr (none, n + 2)
  | .collection k n => .inr (some k, n)

theorem shapeKey_injective : Function.Injective (shapeKey (cs := cs)) := by
  intro a b same
  cases a <;> cases b <;> simp_all [shapeKey]

instance [DecidableEq cs.Site] : DecidableEq (Shape cs) := shapeKey_injective.decidableEq

/-- An inference of equality as data that can be compared. -/
def formKey : EqualityForm cs → Shape (CollectionSplices.extend cs) ⊕ Fin 3
  | .congr x => .inl x
  | .refl => .inr 0
  | .symm => .inr 1
  | .trans => .inr 2

theorem formKey_injective : Function.Injective (formKey (cs := cs)) := by
  intro a b same
  cases a <;> cases b <;> simp_all [formKey]

instance [DecidableEq cs.Site] : DecidableEq (EqualityForm cs) := formKey_injective.decidableEq

theorem mem_shown : ∀ (e : EqualityForm cs) (n : e.frame.Names), n ∈ e.shown.terms
  | .refl, n => List.mem_finRange (n := 1) n
  | .symm, n => List.mem_finRange (n := 2) n
  | .trans, n => List.mem_finRange (n := 3) n
  | .congr _, .inl n => List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange n))
  | .congr _, .inr n => List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange n))

instance {decl : Schemes H Relation} (L : Page cs decl (claims H)) [DecidableEq L.Site] [DecidableEq cs.Site] :
    DecidableEq L.withEqualities.Site := inferInstanceAs (DecidableEq (L.Site ⊕ EqualityForm cs))

section Checker
set_option smartUnfolding false

variable {d : Declarations H} (fresh : H name = none) {V : Type} [DecidableEq V] {B : Frame (objects d V)}
  [DecidableEq B.Names]

theorem mem_shownInSteps : ∀ (s : (pageOf d).withEqualities.Site) (n : ((pageOf d).withEqualities.frame s).Names),
    n ∈ (shownInSteps d s).terms
  | .inl s, n => mem_shownOf s n
  | .inr e, n => mem_shown e n

/-- A sequent of the definition for this checker, in which every judgment is proved. -/
abbrev inSteps (q : Query (ParametricSource.relations d) B) : Query (table (table (declared d.judgments) (claims H))
    (nothing H)) B :=
  allProved (rs := table (declared d.judgments) (claims H)) q

/-- The terms that can prove a sequent and show their equalities. -/
abbrev ProofInSteps (q : Query (ParametricSource.relations d) B) :=
  (pageOf d).withEqualities.ProofFor fresh (shownInSteps d) (spellingInSteps d) (inSteps q)

/-- **Whether `p` proves the sequent `q`**, with a proof of every equation that it uses. -/
abbrev approvesInSteps (q : Query (ParametricSource.relations d) B) (p : ProofInSteps fresh q) : Bool :=
  (pageOf d).withEqualities.isProof fresh (shownInSteps d) (spellingInSteps d) mem_shownInSteps (inSteps q) p

/-- **For proofs that show their equalities the program is the checker**, for every definition and for every sequent. -/
theorem checkedInSteps_iff_approves (C : GuardedPremises.Interpretation (stepFrame d fresh B))
    (q : Query (ParametricSource.relations d) B) :
    CheckedInSteps d fresh C q ↔ ∃ p, approvesInSteps fresh q p = true :=
  (pageOf d).withEqualities.accepted_iff_isProof_untested fresh (shownInSteps d) (spellingInSteps d) mem_shownInSteps C
    (fun _ => rfl) (inSteps q) rfl

end Checker
end Steps

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
