module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence

/-!
# What holds of all answers, seen in numbers

What a text answers is the least set of sequents that has what the text is told and is closed under its inferences. So
something holds of all answers for some judgments, if every inference for one of these judgments keeps it. Here it is
said of the trees of the judgments, in which operations and judgments are numbers. So it can be tested on the
inferences in numbers.

There can be infinitely many names in the questions. They get any numbers.

* `numbered` and `numberedJudgment`: terms and judgments in numbers, where the names get the numbers that are given.
* `numbered_instance`: the trees of an instance of an inference are computed from the inference in numbers, all from the
  same sorts and values.
* `InferenceCode.KeepsClaimed p P`: the inference keeps `P`, which is said of the judgments with a number in `p`.
* `claimed_of_answer`: if every inference of a text keeps `P`, then `P` holds of its answers. The hypotheses of the
  question must have no number in `p`, and what the text is told has to keep `P`, too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (mapHeads mapFieldHeads)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.OSLF.Binding.CommonABT (lower lowerArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings Instances EqualityLaw closed_iff_readings equality_iff)
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise)
open SortInstantiation (arities)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open SuppliedJudgments

/-! ## Judgments in numbers -/

section Numbered
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} (N : Numbers H cs decl tests)
  {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (x : V → Nat) (m : B.Names → Nat)
  {Ω : List (Ty H V)}

/-- A term in numbers, where the names get the numbers `x` and `m`. -/
def numbered {Γ : List (Ty H V)} {s : Ty H V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) : Tree :=
  mapHeads (codeHead N x m) (lower t)

/-- **A judgment in numbers**, where the names get the numbers `x` and `m`. -/
def numberedJudgment {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ) : Tree :=
  .node (codeSite N x j.head) (mapFieldHeads (codeHead N x m) (lowerArgs j.arguments))

/-- **The trees of an instance are computed from the inference in numbers**, from the same sorts and values for all its
judgments. -/
theorem numbered_instance {W : Type} (Y : Listed W) {F : Frame (Constructor.signature (CollectionSplices.extend cs) W)}
    (L : Listed F.Names) (σ : W → Ty H V) (θ : RecordedProofs.Values (table decl tests) F B Ω σ) :
    ∃ sorts values,
      (∀ j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F [],
        numberedJudgment N x m (answer (rs := table decl tests) σ θ j) =
          instanceOf sorts values 0 (codeScheme N Y.number L.number j)) ∧
      ∀ (bs : List (Ty H W)) (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) W) F (bs ++ [])),
        numberedJudgment N x m (read (rs := table decl tests) σ θ bs j) =
          instanceOf sorts values bs.length (codeScheme N Y.number L.number j) := by
  have sortsAre : SortsAre N.formers Y.number x (Y.all.map fun w => codeTy N.formers x (σ w)) σ := fun w => by
    rw [List.getElem?_map, Y.found w]
    rfl
  have valuesAre (n : F.Names) : (L.all.map fun n => mapHeads (codeHead N x m) (lower (θ n)))[L.number n]? =
      some (mapHeads (codeHead N x m) (lower (θ n))) := by
    rw [List.getElem?_map, L.found n]
    rfl
  let numbers := fun t : RecordedProofs.Tree (table decl tests) B =>
    (.node (codeSite N x t.1) (mapFieldHeads (codeHead N x m) t.2) : Tree)
  refine ⟨Y.all.map fun w => codeTy N.formers x (σ w), L.all.map fun n => mapHeads (codeHead N x m) (lower (θ n)),
    fun j => ?_, fun bs j => ?_⟩
  · exact (congrArg numbers (RecordedProofs.tree_concluded ⟨σ, θ⟩ j)).trans (code_treeAt sortsAre valuesAre 0 j)
  · have asked := RecordedProofs.tree_asked (rs := table decl tests) ⟨σ, θ⟩ [] ⟨bs, [], j⟩
    have same := congrArg (fun q : Query (table decl tests) B => RecordedProofs.tree q.conclusion)
      (request_read (rs := table decl tests) σ θ [] ⟨bs, [], j⟩)
    exact (congrArg numbers (same.symm.trans asked)).trans (code_treeAt sortsAre valuesAre bs.length j)
end Numbered

/-! ## A claim that the inferences keep -/

/-- **The inference keeps `P`**, which is said of the judgments with a number in `p`. If it concludes such a judgment,
then none of them stands in the hypotheses of its premises, and with any sorts and values `P` holds of the conclusion
if it holds of those premises that are such judgments. -/
def InferenceCode.KeepsClaimed (p : Nat → Bool) (P : Tree → Prop) (c : InferenceCode) : Prop :=
  c.concludes p = true → (∀ a ∈ c.premises, ∀ h ∈ a.hypotheses, (judgmentOf h).any p = false) ∧
    ∀ sorts values, (∀ a ∈ c.premises, (judgmentOf a.judgment).any p = true →
      P (instanceOf sorts values a.binders.length a.judgment)) → P (instanceOf sorts values 0 c.conclusion)

section Answers
variable {K : Sorts} {k : Declarations K} {F : FormerPlaces K}

variable (F) in
set_option smartUnfolding false in
/-- A premise of an inference in numbers. -/
def premiseCode (r : Reading k) (q : HypotheticalPremise (arities (CollectionSplices.extend (.ofList k.constructors))
    (table (declared k.judgments) (claims K)) (Parameter r.names))
      (unknowns (d := k) (js := k.judgments) (is := k.rules) r) []) : PremiseCode where
  binders := q.binders.map (codeTy F (Listed.parameters r.names).number)
  hypotheses := (q.hypotheses.map plain).map (codeScheme (provedNumbers F k.constructors k.judgments)
    (Listed.parameters r.names).number (Places.fin r.scope.context.length).number)
  judgment := codeScheme (provedNumbers F k.constructors k.judgments) (Listed.parameters r.names).number
    (Places.fin r.scope.context.length).number (plain q.judgment)

set_option smartUnfolding false in
/-- **The premises in numbers are those of the inference.** -/
theorem premise_of_code {r : Reading k} {a : PremiseCode} (mem : a ∈ (clauseOf F r).premises) :
    ∃ q, .claim q ∈ premisesOf (d := k) (js := k.judgments) (is := k.rules) r ∧ a = premiseCode F r q := by
  obtain ⟨_, both, rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp both with first | second
  · obtain ⟨_, asked, rfl⟩ := List.mem_map.mp first
    obtain ⟨condition, there, same⟩ := List.mem_filterMap.mp asked
    unfold askOf at same
    split at same
    · cases same
      exact ⟨_, there, rfl⟩
    · cases same
  · obtain ⟨_, asked, rfl⟩ := List.mem_map.mp second
    obtain ⟨condition, there, same⟩ := List.mem_filterMap.mp asked
    unfold checkOf at same
    split at same
    · cases same
      exact ⟨_, there, rfl⟩
    · cases same

variable {p : Nat → Bool} {P : Tree → Prop} {V : Type} {B : Frame (objects k V)} {x : V → Nat} {m : B.Names → Nat}

variable (F p P x m) in
set_option smartUnfolding false in
/-- **The sequents for which `P` is right**: if no hypothesis has a number in `p`, and the conclusion has one, then `P`
holds of the conclusion. -/
def ClaimHolds (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  (∀ h ∈ q.hypotheses, p (numberOf F h) = false) → Concerns F p q →
    P (numberedJudgment (provedNumbers F k.constructors k.judgments) x m (plain q.conclusion))

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}

set_option smartUnfolding false in
/-- An inference that keeps `P` holds in this set. -/
theorem holds_claimed {r : Reading k} (keeps : (clauseOf F r).KeepsClaimed p P) :
    r.Holds B C (ClaimHolds F p P x m) := by
  intro Ω σ θ hs premises none here
  have concluded : (clauseOf F r).concludes p = true := (concludes_code r).trans here
  obtain ⟨free, keep⟩ := keeps concluded
  obtain ⟨sorts, values, conclusion, reads⟩ := numbered_instance (provedNumbers F k.constructors k.judgments) x m
    (Listed.parameters r.names) (Places.fin r.scope.context.length).toListed σ θ
  refine cast (congrArg P (conclusion (plain (conclusionOf (d := k) (js := k.judgments) (is := k.rules) r))).symm)
    (keep sorts values fun a mem is => ?_)
  obtain ⟨q, there, rfl⟩ := premise_of_code mem
  have asked := (requires_claim C σ θ (ClaimHolds F p P x m) hs q).mp (premises _ there)
  have count : (premiseCode F r q).binders.length = q.binders.length := List.length_map _
  rw [count]
  refine cast (congrArg P (reads q.binders (plain q.judgment))) (asked (fun h inside => ?_) ?_)
  · rcases List.mem_append.mp inside with inside | inside
    · obtain ⟨h', own, rfl⟩ := List.mem_map.mp inside
      have apart := free _ mem _ (List.mem_map_of_mem (List.mem_map_of_mem own))
      rwa [judgmentOf_code, Option.any_some] at apart
    · obtain ⟨h', old, rfl⟩ := List.mem_map.mp inside
      exact none h' old
  · have is : ((judgmentOf (premiseCode F r q).judgment).any p) = true := is
    rwa [premiseCode, judgmentOf_code, Option.any_some] at is

variable {told : Instances (table (declared k.judgments) (claims K)) B}

set_option smartUnfolding false in
/-- **What all inferences keep holds of every answer.** The equations must not be among the judgments with a number in
`p`, for an answer can also use the laws of equality. -/
theorem claimed_of_answer (accepted : (readings k).isOk = true)
    (keeps : ∀ r ∈ found k, (clauseOf F r).KeepsClaimed p P)
    (apart : p k.judgments.length = false) (known : told.Holds (ClaimHolds F p P x m))
    {q : Query (table (declared k.judgments) (claims K)) B} (answered : AnswersWith k C told q) :
    ClaimHolds F p P x m q := by
  have silent {Γ : List (Ty K V)} {hs : Facts (table (declared k.judgments) (claims K)) B Γ}
      {j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors))
        (table (declared k.judgments) (claims K)) V) B Γ} (equation : numberOf F j = k.judgments.length) :
      ClaimHolds F p P x m ⟨Γ, hs, j⟩ := fun _ here =>
    absurd (apart.symm.trans ((congrArg p equation).symm.trans here)) Bool.false_ne_true
  refine answered _ ((closed_iff_readings (readings_found accepted) B C _).mpr ⟨fun mem none here => ?_,
    fun r mem => holds_claimed (keeps r mem)⟩) ((Instances.holds_sup _ _ _).mpr
      ⟨(equality_iff _).mpr ⟨fun _ _ _ => silent rfl, fun _ => silent rfl, fun _ _ => silent rfl,
        fun {_ _ _} _ {_ _} _ => silent rfl⟩, known⟩)
  exact absurd ((none _ mem).symm.trans here) Bool.false_ne_true
end Answers

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
