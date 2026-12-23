module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Definitions
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EquationsByUnfolding
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SortsForParameters
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.TermsTakenBack

/-!
# A checker that computes its tests

A proof for a computed checker leaves tests (`ComputedStatements`), and a checker with a conversion test does not derive
them: it computes whether they hold, for example from normal forms. Let `M` be a condition on the tests of a page. This
file says when a checker can compute `M` in place of derivations.

* The terms of the checker can contain proofs. They are taken back to the page, where every proof becomes `^x. x`. A
  test of the checker satisfies the condition when the test that it becomes satisfies `M` (`Page.computedTest`).
* `Page.derives_back`: whatever the checker derives, for all of its terms, goes back to something that the page derives.
* `Page.computedTest_iff`: let `M` hold of every test that the page derives from declared judgments when it grants all
  tests with `M`. Then the checker that grants the tests with `M` derives a test exactly when `M` holds of it. So the
  program that finds the statement of a proof, with a function that decides `M`, is this checker, for every proof
  (`Page.proves_iff_isProof_granting`).
* `Page.derivesWith_granted_iff`: then the page that grants the tests with `M` derives a sequent exactly when the
  program approves some proof of it.

**For a definition** the tests are equations, and the condition is a relation between their two sides, for example to
have the same normal form. The program takes both sides back to the page and compares them there
(`Page.comparedBack_iff`).

* `derivesWith_related_iff_approves`: the program approves some proof of a sequent exactly when the definition derives
  the sequent with all equations that are related.
* `checked_iff_approvesByComparison`: so it takes the place of the checker that derives its equations, if the related
  equations add nothing to the definition. This is about some proof, and it does not say that both accept the same
  proofs. For the program two terms are equal also when they differ in the proofs that they contain.
* `derivesWith_library_iff_approves`: known theorems are hypotheses for the program. The definitions of a library can be
  among the related equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef (SignatureIndexedABT.Fields)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.CommonABT (Trees)
open Mettapedia.OSLF.Binding.CommonABT.Translation (strict_uniform partial_uniform)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)
open RecordedProofs (Known tree tree_injective)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith derivesWith_closed reconstructed)

/-! ## Tests that are granted -/

section Laws
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- A condition on the tests, in every context. -/
abbrev TestCondition (tests : Schemes H Relation) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) :=
  ∀ ⦃Γ : List (Ty H V)⦄, JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ → Prop

/-- The condition is preserved by substitution. -/
def TestCondition.Stable (M : TestCondition tests B) : Prop :=
  ∀ ⦃Γ Δ : List (Ty H V)⦄ (δ : Local B Γ Δ) ⦃j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ⦄,
    M j → M (moved δ j)

/-- **Every test that satisfies `M` is granted.** These are inferences that ask for nothing. -/
inductive granted (M : TestCondition tests B) : Laws tests B
  | mk {Γ : List (Ty H V)} {j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ} (holds : M j) :
      granted M Γ [] j

theorem TestCondition.Stable.granted {M : TestCondition tests B} (stable : M.Stable) : (granted M).Stable := by
  intro Γ Δ δ ps j law
  cases law with
  | mk holds => exact .mk (stable δ holds)

theorem Laws.Stable.sup {E E' : Laws tests B} (one : E.Stable) (two : E'.Stable) : (E ⊔ E').Stable :=
  fun δ _ _ law => law.imp (one δ) (two δ)

theorem granted_holds {M : TestCondition tests B} {D : Query (table decl tests) B → Prop} :
    ((granted M).instances decl).Holds D ↔ ∀ {Γ : List (Ty H V)} (hs : Facts (table decl tests) B Γ) {j}, M j →
      D ⟨Γ, hs, tested j⟩ := by
  constructor
  · exact fun holds Γ hs j m => holds _ _ (.mk hs (.mk m)) nofun
  · rintro holds _ _ ⟨hs, law⟩ _
    cases law with
    | mk m => exact holds hs m
end Laws

/-! ## Conditions and translations -/

section Translated
variable {H K : Sorts} {V W : Type}

section Sequents
variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {rs : Schemes H Relation} {ts : Schemes K Relation}
  {B : Frame (Constructor.signature cs V)} {B' : Frame (Constructor.signature ds W)} {φ : Along rs ts B B'}

/-- Further variables can be added before or after a translation. -/
theorem Along.Image.weaken {q : Query rs B} {q' : Query ts B'} (image : φ.Image q q') {bs : List (Ty H V)}
    {bs' : List (Ty K W)} (same : bs' = bs.map φ.terms.sort) :
    φ.Image ⟨bs ++ q.context, q.hypotheses.map (·.weaken bs), q.conclusion.weaken bs⟩
      ⟨bs' ++ q'.context, q'.hypotheses.map (·.weaken bs'), q'.conclusion.weaken bs'⟩ := by
  obtain ⟨scope, hypotheses, conclusion⟩ := image
  have length : bs'.length = bs.length := (congrArg List.length same).trans (List.length_map _)
  refine ⟨(congrArg₂ (· ++ ·) same scope).trans List.map_append.symm, ?_, ?_⟩
  · have before (hs : Facts rs B q.context) : (hs.map fun k => k.weaken bs).map (fun j => φ.judgment (tree j)) =
        (hs.map fun j => φ.judgment (tree j)).map (shift bs.length) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun k _ => (congrArg φ.judgment (tree_weaken bs k)).trans (φ.judgment_shift _ _)
    have after (hs : Facts ts B' q'.context) : (hs.map fun k => k.weaken bs').map tree =
        (hs.map tree).map (shift bs.length) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun k _ => (tree_weaken bs' k).trans (congrArg (shift · _) length)
    exact (after _).trans ((congrArg _ hypotheses).trans (before _).symm)
  · dsimp only
    rw [tree_weaken, tree_weaken, φ.judgment_shift, conclusion, length]
end Sequents

variable {cs : Schemes H Constructor} {ds : Schemes K Constructor} {decl tests : Schemes H Relation}
  {decl' tests' : Schemes K Relation} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {B' : Frame (Constructor.signature (CollectionSplices.extend ds) W)}

/-- Judgments with the same tree satisfy the same conditions. -/
theorem TestCondition.of_tree {M : TestCondition tests B} {Γ Γ' : List (Ty H V)} (scope : Γ' = Γ)
    {j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ}
    {j' : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ'}
    (same : tree (tested (decl := decl) j') = tree (tested (decl := decl) j)) (holds : M j) : M j' := by
  subst scope
  obtain rfl := tested_injective (tree_injective same)
  exact holds

namespace Along
variable (φ : Along (table decl tests) (table decl' tests') B B')

/-- Tests become tests. -/
def KeepsTests : Prop := ∀ e τ, ∃ e' τ', φ.form ⟨.inr e, τ⟩ = ⟨.inr e', τ'⟩

/-- Declared judgments become declared judgments. -/
def KeepsDeclared : Prop := ∀ i τ, ∃ i' τ', φ.form ⟨.inl i, τ⟩ = ⟨.inl i', τ'⟩

/-- **A test satisfies the condition when its translation satisfies `M`.** -/
def pulledCondition (M : TestCondition tests' B') : TestCondition tests B := fun Γ j =>
  ∀ j' : JudgmentAt (arities (CollectionSplices.extend ds) tests' W) B' (Γ.map φ.terms.sort),
    tree (tested (decl := decl') j') = φ.judgment (tree (tested (decl := decl) j)) → M j'

variable {φ}

theorem CarriesLaws.sup {E₁ E₂ : Laws tests B} {E₁' E₂' : Laws tests' B'} (one : φ.CarriesLaws E₁ E₁')
    (two : φ.CarriesLaws E₂ E₂') : φ.CarriesLaws (E₁ ⊔ E₂) (E₁' ⊔ E₂') := by
  rintro Γ ps j (law | law)
  · obtain ⟨ps', j', law', rest⟩ := one law
    exact ⟨ps', j', .inl law', rest⟩
  · obtain ⟨ps', j', law', rest⟩ := two law
    exact ⟨ps', j', .inr law', rest⟩

theorem exists_tested (keeps : φ.KeepsTests) {Γ : List (Ty H V)}
    (j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ) :
    ∃ j' : JudgmentAt (arities (CollectionSplices.extend ds) tests' W) B' (Γ.map φ.terms.sort),
      tree (tested (decl := decl') j') = φ.judgment (tree (tested (decl := decl) j)) := by
  obtain ⟨⟨o, xs⟩, same⟩ := φ.exists_judgment rfl (tested (decl := decl) j)
  obtain ⟨e, τ, form⟩ := keeps j.head.index j.head.arguments
  obtain rfl : o = ⟨.inr e, τ⟩ := (congrArg Prod.fst same).trans form
  exact ⟨⟨⟨e, τ⟩, xs⟩, same⟩

/-- The translation of a declared judgment is a declared judgment. -/
theorem KeepsDeclared.proved (keeps : φ.KeepsDeclared) {Γ : List (Ty H V)} {Γ' : List (Ty K W)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ}
    {j' : JudgmentAt (arities (CollectionSplices.extend ds) (table decl' tests') W) B' Γ'}
    (same : tree j' = φ.judgment (tree j)) (proved : Proved j) : Proved j' := by
  obtain ⟨⟨i | e, τ⟩, xs⟩ := j
  · obtain ⟨i', τ', form⟩ := keeps i τ
    exact congrArg (fun o : Occurrence (table decl' tests') W => o.index.isLeft) ((congrArg Prod.fst same).trans form)
  · cases proved

/-- There is only one translation. -/
theorem pulledCondition_iff {M : TestCondition tests' B'} {Γ : List (Ty H V)}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ}
    {j' : JudgmentAt (arities (CollectionSplices.extend ds) tests' W) B' (Γ.map φ.terms.sort)}
    (same : tree (tested (decl := decl') j') = φ.judgment (tree (tested (decl := decl) j))) :
    φ.pulledCondition M j ↔ M j' :=
  ⟨fun holds => holds j' same, fun holds _ same' =>
    TestCondition.of_tree (M := M) rfl (same'.trans same.symm) holds⟩

theorem pulledCondition_stable (keeps : φ.KeepsTests) {M : TestCondition tests' B'} (stable : M.Stable) :
    (φ.pulledCondition M).Stable := by
  intro Γ Δ δ j holds k same
  obtain ⟨δ', moves⟩ := φ.exists_moved rfl δ
  obtain ⟨j', image⟩ := exists_tested keeps j
  have moved : tree (tested (decl := decl') (moved δ' j')) = φ.judgment (tree (tested (decl := decl) (moved δ j))) :=
    moves image
  exact TestCondition.of_tree (M := M) rfl (same.trans moved.symm) (stable δ' (holds j' image))

/-- What is granted before a translation is granted after it. -/
theorem granted_along (keeps : φ.KeepsTests) (M : TestCondition tests' B') :
    φ.CarriesLaws (granted (φ.pulledCondition M)) (granted M) := by
  intro Γ ps j law
  cases law with
  | mk holds =>
      obtain ⟨j', same⟩ := exists_tested keeps j
      exact ⟨[], j', .mk (holds j' same), same, nofun⟩
end Along
end Translated

/-! ## What the checker derives goes back -/

namespace Page
variable {H : Sorts} {name : String} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

theorem into_keepsTests {K : Sorts} {h : Extends H K} {V : Type} {ds : Schemes K Constructor}
    (f : Inclusion h (CollectionSplices.extend cs) (CollectionSplices.extend ds))
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : (into f B decl tests).KeepsTests :=
  fun _ _ => ⟨_, _, rfl⟩

variable (L : Page cs decl tests) (fresh : H name = none) [∀ s, DecidableEq (L.Parameters s)]
  [∀ s, DecidableEq (L.frame s).Names] (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)
  {V : Type} (a : Ty H V) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))

/-- **The way back from the checker to the page.** The sort of proofs becomes `a -> a`, and every proof becomes
`^x. x`. -/
noncomputable abbrev wayBack :
    Along (table (weakened (extends_withSort fresh) decl) (weakened (extends_withSort fresh) tests)) (table decl tests)
      (movedFrame (L.included fresh rest N) B) B :=
  backward (L.included fresh rest N) _ (L.standing fresh rest N a B) decl tests

theorem wayBack_keepsTests : (L.wayBack fresh rest N a B).KeepsTests := fun _ _ => ⟨_, _, rfl⟩

theorem wayBack_keepsDeclared : (L.wayBack fresh rest N a B).KeepsDeclared := fun _ _ => ⟨_, _, rfl⟩

variable {B}

/-- **A test of the checker satisfies `M` when it does after it is taken back to the page.** -/
abbrev computedTest (M : TestCondition tests B) :
    TestCondition (weakened (extends_withSort fresh) tests) (movedFrame (L.included fresh rest N) B) :=
  (L.wayBack fresh rest N a B).pulledCondition M

/-- What is granted on the page is granted by the checker. -/
theorem granted_forth (M : TestCondition tests B) : (into (L.included fresh rest N) B decl tests).CarriesLaws
    (granted M) (granted (L.computedTest fresh rest N a M)) := by
  intro Γ ps j law
  cases law with
  | mk holds =>
      obtain ⟨j', same⟩ := Along.exists_tested (into_keepsTests (decl := decl) (tests := tests)
        (L.included fresh rest N) B) j
      refine ⟨[], j', .mk fun k back => ?_, same, nofun⟩
      refine TestCondition.of_tree (M := M) ?_ (back.trans ((congrArg (L.wayBack fresh rest N a B).judgment same).trans
        (judgment_restored (L.included fresh rest N) _ (L.standing fresh rest N a B) _))) holds
      exact List.map_map.trans ((List.map_congr_left fun s _ =>
        (Retraction.replacing fresh (a.arrow a)).restored s).trans (List.map_id _))

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}
  (C' : GuardedPremises.Interpretation (movedFrame (L.included fresh rest N) B)) {E : Laws tests B}
  {E' : Laws (weakened (extends_withSort fresh) tests) (movedFrame (L.included fresh rest N) B)}
  (back : (L.wayBack fresh rest N a B).CarriesLaws E' E) (stable : E.Stable) (stable' : E'.Stable)

include back stable stable' in
/-- **Everything that the checker derives, for all of its terms, goes back to something that the page derives.** The
proofs are forgotten, those in front of judgments and those inside of terms. -/
theorem derives_back {q' : Query (table (withProofs (proofSort H name) (weakened (extends_withSort fresh) decl))
      (weakened (extends_withSort fresh) tests)) (movedFrame (L.included fresh rest N) B)}
    {q : Query (table decl tests) B}
    (image : (L.wayBack fresh rest N a B).Image ⟨q'.context, q'.hypotheses.map forget, forget q'.conclusion⟩ q)
    (derived : DerivesWith (L.computed fresh rest N) (movedFrame (L.included fresh rest N) B) C' (E'.instances _) q') :
    DerivesWith L.logic B C (E.instances decl) q := by
  let P := proofSort H name
  let r : Retraction (extends_withSort fresh) V := .replacing fresh (a.arrow a)
  obtain ⟨rules, further⟩ := derivesWith_closed L.logic B C (E.instances decl)
  -- below one more variable for a proof
  have lowered := (L.enlarged fresh rest N).lower (L.writing fresh rest N).proofs C' E' stable'
    (Along.closed_pulled (carries_back (L.included fresh rest N) r (L.standing fresh rest N a B) L)
      ((L.closed_logic B C _).mp rules)) (Along.holds_pulled back _ further) derived
    (List.replicate 1 (P.at V) ++ q'.context) (fun _ v => .var (.succ v))
    ((q'.hypotheses.map forget).map (·.weaken (List.replicate 1 (P.at V)))) ⟨.var .zero⟩
    fun k mem => List.mem_map.mpr
      ⟨forget k, List.mem_map_of_mem mem, (weaken_eq _ _).trans (renamed_eq_moved _ _)⟩
  have weaker : (forget q'.conclusion).weaken (List.replicate 1 (P.at V)) =
      moved (fun _ v => .var (.succ v)) (forget q'.conclusion) := (weaken_eq _ _).trans (renamed_eq_moved _ _)
  rw [← weaker] at lowered
  have smaller := lowered _ (image.weaken (bs := List.replicate 1 (P.at V)) (bs' := List.replicate 1 (r.back (P.at V)))
    List.map_replicate.symm)
  -- which becomes `^x. x`
  let value : Term (ParameterTerms (CollectionSplices.extend cs) B) q.context (r.back (P.at V)) :=
    rename (S := ParameterTerms (CollectionSplices.extend cs) B) (fun _ (v : Var [] _) => nomatch v)
      (Eq.mpr (congrArg (Term (ParameterTerms (CollectionSplices.extend cs) B) []) (Retraction.back_new fresh _))
        (identity B a))
  have settled := L.derivesWith_moved C E stable smaller q.context (settled value 1) q.hypotheses fun k mem => by
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
    exact (moved_settled value 1 k).symm ▸ inside
  exact cast (congrArg (fun j => DerivesWith L.logic B C (E.instances decl) ⟨q.context, q.hypotheses, j⟩)
    (moved_settled value 1 q.conclusion)) settled

/-! ## The program with a decision for the tests -/

omit [DecidableEq V] in
/-- A judgment without its proof is still a declared judgment. -/
theorem proved_forget {ds : Schemes H Constructor} {P : ProofSort H} {A : Frame (Constructor.signature ds V)}
    {Γ : List (Ty H V)} : ∀ {j : JudgmentAt (arities ds (table (withProofs P decl) tests) V) A Γ},
      Proved j → Proved (forget j)
  | ⟨⟨.inl _, _⟩, _⟩, _ => rfl

section Computed
variable {M : TestCondition tests B} (kept : M.Stable)
  (closed : ∀ {Γ : List (Ty H V)} (hs : Facts (table decl tests) B Γ) {j}, (∀ h ∈ hs, Proved h) →
    DerivesWith L.logic B C ((E ⊔ granted M).instances decl) ⟨Γ, hs, tested j⟩ → M j)

omit [DecidableEq V] in
theorem computedTest_stable (kept : M.Stable) : (L.computedTest fresh rest N a M).Stable :=
  Along.pulledCondition_stable (L.wayBack_keepsTests fresh rest N a B) kept

include back stable stable' kept closed in
/-- **The checker that grants the tests with `M` derives a test exactly when `M` holds of it**, after its terms are
taken back to the page. The test stands under judgments with proofs, as every test does that a proof leaves. -/
theorem computedTest_iff {test : L.TestOf fresh rest N B} (given : ∀ h ∈ test.hypotheses, Proved h) :
    DerivesWith (L.computed fresh rest N) (movedFrame (L.included fresh rest N) B) C'
      ((E' ⊔ granted (L.computedTest fresh rest N a M)).instances _) test.query ↔
        L.computedTest fresh rest N a M test.claim := by
  have keeps := L.wayBack_keepsTests (decl := decl) (tests := tests) fresh rest N a B
  constructor
  · intro derived
    obtain ⟨j, same⟩ := Along.exists_tested keeps test.claim
    obtain ⟨hs, hypotheses⟩ := (L.wayBack fresh rest N a B).exists_hypotheses (test.hypotheses.map forget)
    have image : (L.wayBack fresh rest N a B).Image
        ⟨test.query.context, test.query.hypotheses.map forget, forget test.query.conclusion⟩ ⟨_, hs, tested j⟩ :=
      ⟨rfl, hypotheses, same⟩
    have derived := L.derives_back fresh rest N a C' (C := C) (back.sup (Along.granted_along keeps M))
      (stable.sup kept.granted) (stable'.sup (L.computedTest_stable fresh rest N a kept).granted) image derived
    refine (Along.pulledCondition_iff same).mpr (closed hs (fun h mem => ?_) derived)
    have there : tree h ∈ (test.hypotheses.map forget).map
        fun j => (L.wayBack fresh rest N a B).judgment (tree j) := hypotheses ▸ List.mem_map_of_mem mem
    obtain ⟨_, forgotten, same⟩ := List.mem_map.mp there
    obtain ⟨k, inside, rfl⟩ := List.mem_map.mp forgotten
    exact (L.wayBack_keepsDeclared fresh rest N a B).proved same.symm (proved_forget (given k inside))
  · intro holds
    have further := (derivesWith_closed (L.computed fresh rest N) (movedFrame (L.included fresh rest N) B) C'
      ((E' ⊔ granted (L.computedTest fresh rest N a M)).instances _)).2
    rw [Laws.instances_sup] at further
    have asked := granted_holds.mp ((Instances.holds_sup _ _ _).mp further).2 test.hypotheses holds
    rwa [← Laws.instances_sup] at asked

variable [DecidableEq cs.Site] [DecidableEq decl.Site] [DecidableEq L.Site] [DecidableEq B.Names]
  (every : ∀ s n, n ∈ (rest s).terms)
  (own : ∀ s, (∀ p ∈ L.asks s, ∀ h ∈ p.hypotheses, Proved h) ∧ ∀ c ∈ L.checks s, ∀ h ∈ c.hypotheses, Proved h)
  {holds : L.TestOf fresh rest N B → Bool}
  (right : ∀ test : L.TestOf fresh rest N B, (∀ h ∈ test.hypotheses, Proved h) →
    (holds test = true ↔ L.computedTest fresh rest N a M test.claim))

include back stable stable' kept closed own right in
/-- **The program that computes `M` is the checker that grants the tests with `M`**, for every proof `p`. -/
theorem proves_iff_isProof_granting {Γ : List (Ty H V)} (hs : Facts (table decl tests) B Γ)
    (given : ∀ h ∈ hs, Proved h) (j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ)
    (p : L.ProofFor fresh rest N ⟨Γ, hs, plain j⟩) :
    DerivesWith (L.computed fresh rest N) _ C' ((E' ⊔ granted (L.computedTest fresh rest N a M)).instances _)
        ⟨_, assumed (proofSort H name) (hs.map (L.restated fresh rest N)),
          asked p ((L.declaredThere fresh rest N j).weaken (proofVariables H name V _))⟩ ↔
      L.isProof fresh rest N every ⟨Γ, hs, plain j⟩ p holds = true := by
  refine (L.proves_iff_tests fresh rest N every C' hs j p).trans
    (Iff.trans (exists_congr fun ts => and_congr_right fun left => forall₂_congr fun test mem => ?_)
      (L.isProof_iff fresh rest N every).symm)
  have under := L.testsOf_hypotheses fresh rest N every left own given test mem
  exact (L.computedTest_iff fresh rest N a C' back stable stable' kept closed under).trans (right test under).symm

include back stable stable' kept closed own right in
/-- **What the page derives when it grants the tests with `M` is what the program approves**: it derives a sequent
exactly when the program approves some proof of it. -/
theorem derivesWith_granted_iff (forth : (into (L.included fresh rest N) B decl tests).CarriesLaws E E')
    (q : Query (table decl tests) B) (declared : Proved q.conclusion) (given : ∀ h ∈ q.hypotheses, Proved h) :
    DerivesWith L.logic B C ((E ⊔ granted M).instances decl) q ↔
      ∃ p, L.isProof fresh rest N every q p holds = true := by
  obtain ⟨C'⟩ := exists_interpretation (movedFrame (L.included fresh rest N) B)
  refine (L.accepted_iff_of_laws fresh rest N C' a (forth.sup (L.granted_forth fresh rest N a M))
    (back.sup (Along.granted_along (L.wayBack_keepsTests fresh rest N a B) M)) (stable.sup kept.granted)
    (stable'.sup (L.computedTest_stable fresh rest N a kept).granted) q).symm.trans ?_
  refine L.accepted_iff_isProof fresh rest N every C' q declared fun p ts left test mem => ?_
  have under := L.testsOf_hypotheses fresh rest N every left own given test mem
  exact (right test under).trans (L.computedTest_iff fresh rest N a C' back stable stable' kept closed under).symm
end Computed
end Page

/-! ## Equations that are compared -/

section Equations
variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {Γ : List (Ty H V)}
  {R : Trees (ParameterTerms (CollectionSplices.extend cs) B) →
    Trees (ParameterTerms (CollectionSplices.extend cs) B) → Prop}

/-- The two sorts of an equation. -/
abbrev leftSort (τ : Parameter ["A", "B"] → Ty H V) : Ty H V := τ ⟨"A", List.mem_cons_self⟩
abbrev rightSort (τ : Parameter ["A", "B"] → Ty H V) : Ty H V := τ ⟨"B", List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- **The equations between terms of one sort that are related by `R`.** The relation is one between the trees of terms:
it does not ask for their sorts. -/
def related (R : Trees (ParameterTerms (CollectionSplices.extend cs) B) →
    Trees (ParameterTerms (CollectionSplices.extend cs) B) → Prop) : TestCondition (claims H) B := fun Γ j =>
  ∃ (s : Ty H V) (l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s),
    j = equal l r ∧ R (CommonABT.lower l) (CommonABT.lower r)

theorem related_iff {τ : Parameter ["A", "B"] → Ty H V}
    {l : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ (leftSort τ)}
    {r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ (rightSort τ)} :
    related R ⟨⟨.holds .equation, τ⟩, .cons (bs := []) l (.cons (bs := []) r .nil)⟩ ↔
      leftSort τ = rightSort τ ∧ R (CommonABT.lower l) (CommonABT.lower r) := by
  constructor
  · rintro ⟨s, l', r', same, holds⟩
    cases same
    exact ⟨rfl, holds⟩
  · rintro ⟨sorts, holds⟩
    obtain ⟨s, rfl⟩ : ∃ s, τ = fun _ => s := by
      refine ⟨leftSort τ, funext fun ⟨x, mem⟩ => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · obtain rfl := List.mem_singleton.mp mem
        exact sorts.symm
    exact ⟨s, l, r, rfl, holds⟩

theorem related_stable (substitutes : ∀ {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ) {s : Ty H V}
      (l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s), R (CommonABT.lower l) (CommonABT.lower r) →
        R (CommonABT.lower (bind δ l)) (CommonABT.lower (bind δ r))) : (related R).Stable := by
  rintro Γ Δ δ _ ⟨s, l, r, rfl, holds⟩
  exact ⟨s, bind δ l, bind δ r, rfl, substitutes δ l r holds⟩

/-- The tree is that of a term. -/
def IsTerm {S : Signature} (t : Trees S) : Prop := ∃ (Γ : Ctx S) (s : S.Srt) (t' : Term S Γ s), CommonABT.lower t' = t
end Equations

namespace Page
variable {H : Sorts} {name : String} {cs : Schemes H Constructor} {decl : Schemes H Relation}
  (L : Page cs decl (JudgmentsWithProofs.claims H)) (fresh : H name = none) [∀ s, DecidableEq (L.Parameters s)]
  [∀ s, DecidableEq (L.frame s).Names] (rest : ∀ s, Known (L.Parameters s) (L.frame s).Names) (N : L.Spelling)
  {V : Type} (a : Ty H V) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {Γ : List (Ty (withSort H name) V)}

/-- A term that is taken back is a term. -/
theorem isTerm_takenBack {s : Ty (withSort H name) V}
    (t : Term (ParameterTerms (CollectionSplices.extend (L.vocabulary fresh rest N))
      (movedFrame (L.included fresh rest N) B)) Γ s) : IsTerm (L.takenBack fresh rest N a (CommonABT.lower t)) := by
  obtain ⟨t', same⟩ := (termsBack (L.included fresh rest N) _ (L.standing fresh rest N a B)).typed t
  exact ⟨_, _, t', same.trans (L.tree_standing fresh rest N a _)⟩

/-- **Whether a claim of the checker is an equation that holds on the page.** Its sorts and its terms are taken back to
the page. There the sorts must be the same, and `same` compares the terms. -/
def comparedBack (same : ∀ t u : Trees (ParameterTerms (CollectionSplices.extend cs) B), IsTerm t → IsTerm u → Bool)
    [DecidableEq V] : JudgmentAt (arities (CollectionSplices.extend (L.vocabulary fresh rest N))
      (weakened (extends_withSort fresh) (JudgmentsWithProofs.claims H)) V) (movedFrame (L.included fresh rest N) B) Γ →
        Bool
  | ⟨⟨.holds .equation, τ⟩, .cons (bs := []) l (.cons (bs := []) r .nil)⟩ =>
      decide ((Retraction.replacing fresh (a.arrow a)).back (leftSort τ) =
        (Retraction.replacing fresh (a.arrow a)).back (rightSort τ)) &&
          same (L.takenBack fresh rest N a (CommonABT.lower l)) (L.takenBack fresh rest N a (CommonABT.lower r))
            (L.isTerm_takenBack fresh rest N a l) (L.isTerm_takenBack fresh rest N a r)
  | _ => false

/-- **It says whether the equation satisfies the condition**, if `same` decides the relation. -/
theorem comparedBack_iff [DecidableEq V] {R : Trees (ParameterTerms (CollectionSplices.extend cs) B) →
      Trees (ParameterTerms (CollectionSplices.extend cs) B) → Prop}
    {same : ∀ t u : Trees (ParameterTerms (CollectionSplices.extend cs) B), IsTerm t → IsTerm u → Bool}
    (decides : ∀ t u one two, same t u one two = true ↔ R t u)
    (j : JudgmentAt (arities (CollectionSplices.extend (L.vocabulary fresh rest N))
      (weakened (extends_withSort fresh) (JudgmentsWithProofs.claims H)) V)
      (movedFrame (L.included fresh rest N) B) Γ) :
    L.comparedBack fresh rest N a same j = true ↔ L.computedTest fresh rest N a (related R) j := by
  obtain ⟨j', image⟩ := Along.exists_tested (L.wayBack_keepsTests fresh rest N a B) j
  refine Iff.trans ?_ (Along.pulledCondition_iff image).symm
  obtain ⟨⟨c, τ⟩, xs⟩ := j
  obtain ⟨⟨c', τ'⟩, xs'⟩ := j'
  have forms := congrArg Prod.fst image
  have fields := congrArg Prod.snd image
  cases forms
  match c, xs, xs', fields with
  | .holds .equation, .cons (bs := []) l (.cons (bs := []) r .nil), .cons (bs := []) l' (.cons (bs := []) r' .nil),
      fields =>
    have first := (SignatureIndexedABT.Fields.cons.inj fields).2
    have second := (SignatureIndexedABT.Fields.cons.inj first.2).2
    refine Iff.trans ?_ related_iff.symm
    refine Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff ((decides _ _ _ _).trans (Iff.of_eq ?_)))
    exact congrArg₂ R ((L.tree_standing fresh rest N a _).symm.trans first.1.symm)
      ((L.tree_standing fresh rest N a _).symm.trans second.1.symm)
  | .holds .step, _, _, _ => exact ⟨fun none => Bool.noConfusion none, fun ⟨_, _, _, same, _⟩ => by cases same⟩
  | .path, _, _, _ => exact ⟨fun none => Bool.noConfusion none, fun ⟨_, _, _, same, _⟩ => by cases same⟩
  | .apart, _, _, _ => exact ⟨fun none => Bool.noConfusion none, fun ⟨_, _, _, same, _⟩ => by cases same⟩
end Page

/-! ## For a definition -/

section Definition
set_option smartUnfolding false

variable {H : Sorts} {name : String} {d : Declarations H} (fresh : H name = none) {V : Type} [DecidableEq V]
  (a : Ty H V) {B : Frame (objects d V)} [DecidableEq B.Names]
  {R : Trees (ParameterTerms (ParametricSource.constructors d) B) →
    Trees (ParameterTerms (ParametricSource.constructors d) B) → Prop}
  (same : ∀ t u : Trees (ParameterTerms (ParametricSource.constructors d) B), IsTerm t → IsTerm u → Bool)

/-- **Whether `p` proves the sequent `q`, when the equations that it leaves are compared on the page.** Every such
equation is taken back to the page, and `same` compares its two sides. -/
abbrev approvesByComparison (q : Query (ParametricSource.relations d) B) (p : ProofIn fresh q) : Bool :=
  approves fresh q p fun test => (pageOf d).comparedBack fresh (shownOf d) (spelling d) a same test.claim

/-- The program finds the equations that the proof leaves, and then it compares the two sides of each. -/
theorem approvesByComparison_iff {q : Query (ParametricSource.relations d) B} {p : ProofIn fresh q} :
    approvesByComparison fresh a same q p = true ↔ ∃ ts, equationsOf fresh q p = some ts ∧
      ∀ test ∈ ts, (pageOf d).comparedBack fresh (shownOf d) (spelling d) a same test.claim = true :=
  (pageOf d).isProof_iff fresh (shownOf d) (spelling d) mem_shownOf

/-- The inferences of equality, and all equations that are related by `R`. -/
abbrev withRelated (R : Trees (ParameterTerms (ParametricSource.constructors d) B) →
    Trees (ParameterTerms (ParametricSource.constructors d) B) → Prop) : Instances (ParametricSource.relations d) B :=
  (equality ⊔ granted (related R)).instances (declared d.judgments)

variable {same} (decides : ∀ t u one two, same t u one two = true ↔ R t u) (kept : (related R).Stable)
  (fit : fits d = true) (none : assumesNoEquation d = true) (C : GuardedPremises.Interpretation B)
  (closed : ∀ {Γ : List (Ty H V)} (hs : Facts (ParametricSource.relations d) B Γ) {j},
    (∀ h ∈ hs, h.head.index.isLeft = true) →
      DerivesWith (reconstructed d) B C (withRelated R) ⟨Γ, hs, tested (decl := declared d.judgments) j⟩ → related R j)
include decides kept fit none closed

/-- **What a definition derives when it is given all equations that are related by `R` is what the program approves**
that compares the two sides of each equation, for example their normal forms. The condition is that with these equations
the definition derives no others from declared judgments. -/
theorem derivesWith_related_iff_approves (q : Query (ParametricSource.relations d) B)
    (declared : q.conclusion.head.index.isLeft = true) (given : ∀ h ∈ q.hypotheses, h.head.index.isLeft = true) :
    DerivesWith (reconstructed d) B C (withRelated R) q ↔ ∃ p, approvesByComparison fresh a same q p = true := by
  have split (I) (q) := derivesWith_split (B := B) (I := I) (inferences d) C (ofClaims_of_fits fit) q
  exact (split _ _).symm.trans ((pageOf d).derivesWith_granted_iff fresh (shownOf d) (spelling d) a (C := C)
    (Along.equality_along (fun _ _ => rfl) (partial_uniform _ _)) equality_stable equality_stable kept
    (fun hs _ given derived => closed hs given ((split _ _).mp derived)) mem_shownOf (proved_of_assumesNoEquation none)
    (fun test _ => (pageOf d).comparedBack_iff fresh (shownOf d) (spelling d) a decides test.claim)
    (Along.equality_along (fun _ _ => rfl) (strict_uniform _)) q declared given)

/-- **The checker of a definition can compare the two sides of an equation**: if the equations that are related by `R`
add nothing to the sequent `q`, the checker accepts `q` exactly when the program approves some proof of it. -/
theorem checked_iff_approvesByComparison (C' : GuardedPremises.Interpretation (checkerFrame d fresh B))
    (q : Query (ParametricSource.relations d) B) (declared : q.conclusion.head.index.isLeft = true)
    (given : ∀ h ∈ q.hypotheses, h.head.index.isLeft = true)
    (nothing : DerivesWith (reconstructed d) B C (withRelated R) q →
      DerivesWith (reconstructed d) B C FamilyFormation.EqualityLaw q) :
    Checked d fresh C' q ↔ ∃ p, approvesByComparison fresh a same q p = true := by
  have more : (FamilyFormation.EqualityLaw : Instances (ParametricSource.relations d) B) ≤ withRelated R :=
    equality_instances.le.trans (le_sup_left.trans (Laws.instances_sup _ _).ge)
  exact (checked_iff fit fresh a C C' q).trans (Iff.trans ⟨DerivesWith.mono _ _ _ more, nothing⟩
    (derivesWith_related_iff_approves fresh a decides kept fit none C closed q declared given))

/-- **With a library**: the lines `A` are closed judgments that the definition declares, such as known theorems. What is
derived from them and from the equations that are related by `R` is what the program approves with finitely many of the
lines as hypotheses. -/
theorem derivesWith_library_iff_approves (A : ClosedJudgment (ParametricSource.relations d) B → Prop)
    (lines : ∀ j, A j → j.head.index.isLeft = true) {Γ : List (Ty H V)}
    {hs : Facts (ParametricSource.relations d) B Γ} {j} (declared : j.head.index.isLeft = true)
    (given : ∀ h ∈ hs, h.head.index.isLeft = true) :
    DerivesWith (reconstructed d) B C (withRelated R ⊔ Lines A) ⟨Γ, hs, j⟩ ↔
      ∃ used : List (ClosedJudgment (ParametricSource.relations d) B), (∀ k ∈ used, A k) ∧
        ∃ p, approvesByComparison fresh a same ⟨Γ, hs ++ used.map (everywhere Γ), j⟩ p = true := by
  have split (I) (q) := derivesWith_split (B := B) (I := I) (inferences d) C (ofClaims_of_fits fit) q
  refine (split _ _).symm.trans (((pageOf d).derivesWith_lines_iff C _ A).trans
    (exists_congr fun used => and_congr_right fun allowed => (split _ _).trans ?_))
  refine derivesWith_related_iff_approves fresh a decides kept fit none C closed _ declared fun h mem => ?_
  rcases List.mem_append.mp mem with there | line
  · exact given h there
  · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp line
    exact lines k (allowed k inside)
end Definition

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
