module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Semantics

/-!
# The inferences on which an answer rests

An inference asks for its premises. So what a text answers for some judgments rests on the inferences that conclude
them, on the inferences that conclude their premises, and so on. Whether a set of judgments is closed in this sense is
tested for one inference after the other. Then the text answers for the judgments of the set what it answers without
all other inferences.

* `InferenceCode.staysIn p`: the inference concludes no judgment with a number in `p`, or all its premises are such
  judgments.
* `ClosedPart`: the judgments with a number in `p` need only the inferences at some places. `ClosedPart.of_tests` lists
  the tests of written values that prove it.
* `AnswersWith`: what a text answers if it is told inferences. `Answers` is the case of sequents.
* `ClosedPart.answers_iff`: the other inferences play no part in the answers for these judgments.
* `Kernel.member_told`, `ClosedPart.member`: what a kernel answers, and what a text answers of which a part is a kernel,
  belongs to every set in which the definitions hold, if everything that is told holds there. `Kernel.of_tests_part`
  lists the tests for such a part.

So a text can have judgments for which its logic has no word. They get no definition, and nothing is claimed of their
inferences. The test shows that no answer for the other judgments uses them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings ClosedOf DerivesWith Equality EqualityLaw Instances closed_iff_readings
  derivesWith_closed equality_iff equation equations reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects ParameterTerms)

/-! ## The test -/

/-- Whether an inference concludes a judgment with a number in `p`. -/
def InferenceCode.concludes (p : Nat → Bool) (c : InferenceCode) : Bool := (judgmentOf c.conclusion).any p

/-- **Whether an inference that concludes a judgment with a number in `p` asks only for such judgments.** -/
def InferenceCode.staysIn (p : Nat → Bool) (c : InferenceCode) : Bool :=
  !c.concludes p || c.premises.all fun a => (judgmentOf a.judgment).any p

/-- Whether every inference of a list that concludes a judgment with a number in `p` stands at one of the places. -/
def concludedAt (p : Nat → Bool) (codes : List InferenceCode) (places : List Nat) : Bool :=
  codes.zipIdx.all fun c => !c.1.concludes p || places.contains c.2

theorem place_of_concludedAt {p : Nat → Bool} {codes : List InferenceCode} {places : List Nat}
    (all : concludedAt p codes places = true) {i : Nat} {c : InferenceCode} (there : codes[i]? = some c)
    (concluded : c.concludes p = true) : i ∈ places := by
  have here := List.all_eq_true.mp all (c, i) (List.mem_zipIdx_iff_getElem?.mpr there)
  rw [concluded, Bool.not_true, Bool.false_or] at here
  exact List.contains_iff_mem.mp here

/-! ## What is told as an inference -/

section Told
variable {K : Sorts}

set_option smartUnfolding false in
/-- **What the text `k` answers if it is told the inferences `told`**: the sequents that it derives with them and with
the laws of equality. -/
abbrev AnswersWith (k : Declarations K) {V : Type} [DecidableEq V] {B : Frame (objects k V)}
    (C : GuardedPremises.Interpretation B) (told : Instances (table (declared k.judgments) (claims K)) B)
    (q : Query (table (declared k.judgments) (claims K)) B) : Prop :=
  DerivesWith (reconstructed k) B C (EqualityLaw ⊔ told) q

variable {k : Declarations K} {V : Type} [DecidableEq V] {B : Frame (objects k V)}
  {C : GuardedPremises.Interpretation B} {told : Instances (table (declared k.judgments) (claims K)) B}

set_option smartUnfolding false in
/-- The laws of equality in the form in which a page has them. -/
theorem answersWith_iff (q : Query (table (declared k.judgments) (claims K)) B) : AnswersWith k C told q ↔
    DerivesWith (inferences k) B C (equality.instances (declared k.judgments) ⊔ told) q :=
  iff_of_eq (congrArg (fun I => DerivesWith (inferences k) B C (I ⊔ told) q) equality_instances)

variable {H : Sorts} {h : Extends H K} {d : Declarations H} {F : FormerPlaces K} {E : Embedding h d k}
  {levels : List Nat} {defs extra rules : List (Scheme K ParametricDecode.Rule)} {T : DefinitionCode}
  {forms : List (EqualityForm (.ofList k.constructors))}
  {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop}

set_option smartUnfolding false in
/-- **What a kernel answers belongs to every set in which the definitions hold**, if the set is closed under everything
that the kernel is told. -/
theorem Kernel.member_told (kernel : Kernel F E levels defs T extra rules forms) (hold : E.DefinitionsHold defs A D)
    (also : (pageOf (withRules k extra)).Closed B D) (known : told.Holds D)
    {q : Query (table (declared k.judgments) (claims K)) B} (answered : AnswersWith (withRules k rules) C told q) :
    D q :=
  derivesWith_split_of (inferences (withRules k rules)) C ((answersWith_iff (k := withRules k rules) q).mp answered) D
    (((pageOf (withRules k rules)).closed_logic B C D).mpr (kernel.closed_with hold also))
    ((Instances.holds_sup _ _ _).mpr ⟨((Instances.holds_sup _ _ _).mp hold.further).1, known⟩)
end Told

/-! ## The judgments of a set -/

section Concerning
variable {K : Sorts} {k : Declarations K} {F : FormerPlaces K} {p : Nat → Bool}

set_option smartUnfolding false in
theorem concludes_code (r : Reading k) :
    (clauseOf F r).concludes p = p (numberOf F (conclusionOf (d := k) (js := k.judgments) (is := k.rules) r)) :=
  congrArg (Option.any p) (judgmentOf_code (N := provedNumbers F k.constructors k.judgments) _ _
    ((single (d := k) (js := k.judgments) (is := k.rules) r).proving.conclusion ()))

set_option smartUnfolding false in
/-- The judgment in a premise of an inference that passes the test. -/
theorem premise_stays {r : Reading k}
    (asks : ((clauseOf F r).premises.all fun a => (judgmentOf a.judgment).any p) = true) {q}
    (mem : .claim q ∈ premisesOf (d := k) (js := k.judgments) (is := k.rules) r) :
    p (numberOf F q.judgment) = true := by
  have each {a} (there : a ∈ (single (d := k) (js := k.judgments) (is := k.rules) r).proving.asks ()) :
      p ((provedNumbers F k.constructors k.judgments).place (plain a.judgment).head.index) = true := by
    have passes := List.all_eq_true.mp asks _ (List.mem_map_of_mem there)
    exact (congrArg (Option.any p) (judgmentOf_code (N := provedNumbers F k.constructors k.judgments) _ _
      (plain a.judgment))).symm.trans passes
  obtain ⟨bs, hs, ⟨⟨i, τ⟩, xs⟩⟩ := q
  cases i with
  | inl i =>
      exact each (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)))
  | inr c =>
      exact each (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)))

variable {V : Type} {B : Frame (objects k V)} {D : Query (table (declared k.judgments) (claims K)) B → Prop}

variable (F p) in
/-- **The sequents whose judgment has a number in `p`.** -/
def Concerns (q : Query (table (declared k.judgments) (claims K)) B) : Prop := p (numberOf F q.conclusion) = true

set_option smartUnfolding false in
/-- The equations between arguments are equations. -/
theorem number_equations {Γ : List (Ty K V)} (hs : Facts (table (declared k.judgments) (claims K)) B Γ) :
    ∀ {places : List (List (Ty K V) × Ty K V)}
      (xs ys : Mettapedia.OSLF.Binding.Args (ParameterTerms (CollectionSplices.extend (.ofList k.constructors)) B)
        places Γ), ∀ q ∈ equations (js := k.judgments) hs xs ys, numberOf F q.conclusion = k.judgments.length
  | _, .nil, .nil, _, mem => (List.not_mem_nil mem).elim
  | _, .cons _ xs, .cons _ ys, q, mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact number_equations hs xs ys q mem

set_option smartUnfolding false in
/-- The laws of equality ask only for equations. -/
theorem equality_concerning (laws : Equality (js := k.judgments) D) :
    Equality (js := k.judgments) fun q => Concerns F p q → D q where
  refl hs _ t _ := laws.refl hs t
  symm e here := laws.symm (e here)
  trans e₁ e₂ here := laws.trans (e₁ here) (e₂ here)
  congr {_ hs _} o {xs ys} all here := laws.congr o fun q mem =>
    all q mem ((congrArg p (number_equations hs xs ys q mem)).trans here)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}

set_option smartUnfolding false in
/-- An inference that passes the test holds in the set of all sequents that belong to `D` as far as they concern
`p`. -/
theorem holds_concerning {r : Reading k} (fits : fitting r = true) (stays : (clauseOf F r).staysIn p = true)
    (holds : (clauseOf F r).concludes p = true → r.Holds B C D) : r.Holds B C fun q => Concerns F p q → D q := by
  intro Ω σ θ hs premises here
  have concluded : (clauseOf F r).concludes p = true := (concludes_code r).trans here
  rw [InferenceCode.staysIn, concluded, Bool.not_true, Bool.false_or] at stays
  refine holds concluded Ω σ θ hs fun a mem => ?_
  obtain ⟨q, rfl⟩ := claims_of_fitting fits a mem
  exact (requires_claim C σ θ D hs q).mpr
    ((requires_claim C σ θ (fun q => Concerns F p q → D q) hs q).mp (premises _ mem) (premise_stays stays mem))
end Concerning

/-! ## Without the other inferences -/

/-- **The judgments with a number in `p` need only the inferences at the given places.** All inferences of the text are
read, and their premises are judgments. Every inference that concludes a judgment in `p` stands at one of the places,
and it asks only for such judgments. -/
structure ClosedPart {K : Sorts} (F : FormerPlaces K) (k : Declarations K) (p : Nat → Bool) (places : List Nat) :
    Prop where
  accepted : (readings k).isOk = true
  fits : ∀ r ∈ found k, fitting r = true
  inside : ∀ i ∈ places, i < k.rules.length
  concluded : concludedAt p ((found k).map (clauseOf F)) places = true
  stays : ∀ r ∈ found k, (clauseOf F r).staysIn p = true

section Parts
variable {K : Sorts} {k : Declarations K} {F : FormerPlaces K} {p : Nat → Bool} {places : List Nat}
  {V : Type} [DecidableEq V] {B : Frame (objects k V)} {C : GuardedPremises.Interpretation B}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop}
  {told : Instances (table (declared k.judgments) (claims K)) B}

variable (own : ClosedPart F k p places)
include own

/-- The inferences at these places ask only for judgments and equations. -/
theorem ClosedPart.part_fits : JudgmentsWithProofs.fits (withRules k (part k.rules places)) = true := by
  refine fits_of_found (accepted_part own.accepted own.inside) fun r mem => ?_
  rw [found_part own.accepted own.inside] at mem
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  exact kernel! own.fits r (mem_of_part there)

set_option smartUnfolding false in
/-- A set that is closed under the inferences at these places is closed under all inferences, as far as `p` is
concerned. -/
theorem ClosedPart.closed
    (closed : ClosedOf (reconstructed (withRules k (part k.rules places))) B C (fun _ _ => True) D) :
    ClosedOf (reconstructed k) B C (fun _ _ => True) fun q => Concerns F p q → D q := by
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_part own.accepted own.inside) B C D).mp closed
  refine (closed_iff_readings (readings_found own.accepted) B C _).mpr ⟨fun mem _ => assumed mem, fun r mem => ?_⟩
  refine holds_concerning (own.fits r mem) (own.stays r mem) fun concluded => ?_
  obtain ⟨i, there⟩ := List.getElem?_of_mem mem
  have place : i ∈ places := place_of_concludedAt own.concluded
    ((List.getElem?_map ..).trans (congrArg (Option.map (clauseOf F)) there)) concluded
  exact holds _ (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨i, place, there⟩))

set_option smartUnfolding false in
/-- What is answered by the inferences at these places is answered. -/
theorem ClosedPart.answers_of_part {q : Query (table (declared k.judgments) (claims K)) B}
    (answered : AnswersWith (withRules k (part k.rules places)) C (fun ps q => told ps q ∧ Concerns F p q) q) :
    AnswersWith k C told q := by
  intro D closed further
  obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp further
  obtain ⟨assumed, holds⟩ := (closed_iff_readings (readings_found own.accepted) B C D).mp closed
  refine answered D ((closed_iff_readings (readings_part own.accepted own.inside) B C D).mpr
    ⟨assumed, fun r mem => ?_⟩) ((Instances.holds_sup _ _ _).mpr ⟨laws, fun ps q it => lines ps q it.1⟩)
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
  exact holds r (mem_of_part inside)

set_option smartUnfolding false in
/-- **What a text answers for the judgments in `p` it answers without the inferences at the other places**, and without
what it is told about other judgments. What it is told about the judgments in `p` must ask only for such judgments. -/
theorem ClosedPart.answers_iff (asked : ∀ ps q, told ps q → Concerns F p q → ∀ a ∈ ps, Concerns F p a)
    {q : Query (table (declared k.judgments) (claims K)) B} (here : Concerns F p q) :
    AnswersWith k C told q ↔
      AnswersWith (withRules k (part k.rules places)) C (fun ps q => told ps q ∧ Concerns F p q) q := by
  refine ⟨fun answered D closed further => ?_, own.answers_of_part⟩
  obtain ⟨laws, lines⟩ := (Instances.holds_sup _ _ _).mp further
  refine answered _ (own.closed closed) ((Instances.holds_sup _ _ _).mpr
    ⟨(equality_iff _).mpr (equality_concerning ((equality_iff _).mp laws)), fun ps q it given concerned => ?_⟩) here
  exact lines ps q ⟨it, concerned⟩ fun a mem => given a mem (asked ps q it concerned a mem)

variable {H : Sorts} {h : Extends H K} {d : Declarations H} {E : Embedding h d k} {levels : List Nat}
  {defs : List (Scheme K ParametricDecode.Rule)} {T : DefinitionCode}
  {forms : List (EqualityForm (.ofList k.constructors))}
  {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}

/-- **A text of which a part is a kernel.** What it answers for the judgments that need only this part belongs to every
set in which the definitions hold, if the set is closed under everything that the text is told about them. -/
theorem ClosedPart.member (kernel : Kernel F E levels defs T [] (part k.rules places) forms)
    (hold : E.DefinitionsHold defs A D) (asked : ∀ ps q, told ps q → Concerns F p q → ∀ a ∈ ps, Concerns F p a)
    (known : ∀ ps q, told ps q → Concerns F p q → (∀ a ∈ ps, D a) → D q)
    {q : Query (table (declared k.judgments) (claims K)) B} (here : Concerns F p q)
    (answered : AnswersWith k C told q) : D q :=
  kernel.member_told hold (closed_without hold.defined.hypothesis) (fun ps q it => known ps q it.1 it.2)
    ((own.answers_iff asked here).mp answered)
end Parts

/-! ## The conditions as tests of written values -/

section Tests
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {F : FormerPlaces K}
  {E : Embedding h d k} {codes : List InferenceCode} {places : List Nat}

/-- Every inference of a text that fits asks only for judgments and equations. -/
theorem fitting_found (fit : fits k = true) : ∀ r ∈ found k, fitting r = true := by
  obtain ⟨rs, read⟩ := read_of_fits fit
  unfold fits at fit
  unfold found
  rw [read] at fit ⊢
  exact List.all_eq_true.mp fit

/-- **A part of a text is closed if written values pass these tests.** `codes` are the inferences of the text in
numbers. -/
theorem ClosedPart.of_tests {p : Nat → Bool} (fit : JudgmentsWithProofs.fits k = true)
    (codes_eq : (found k).map (clauseOf F) = codes) (inside : places.all (Nat.blt · codes.length) = true)
    (concluded : concludedAt p codes places = true) (stays : codes.all (·.staysIn p) = true) :
    ClosedPart F k p places := by
  have accepted : (readings k).isOk = true := by
    obtain ⟨rs, read⟩ := read_of_fits fit
    rw [read]
    rfl
  have count : codes.length = k.rules.length := by rw [← codes_eq, List.length_map, found_length accepted]
  exact ⟨accepted, fitting_found fit, fun i mem => count ▸ Nat.blt_eq.mp (List.all_eq_true.mp inside i mem),
    codes_eq ▸ concluded, fun r mem => List.all_eq_true.mp stays _ (codes_eq ▸ List.mem_map_of_mem mem)⟩

variable {levels : List Nat} {defs : List (Scheme K ParametricDecode.Rule)}

/-- **The definitions `defs` are right if written values pass these tests.** `new` are the definitions in numbers. -/
theorem Introducing.of_tests {new : List InferenceCode} (accepted : (readings (withRules k defs)).isOk = true)
    (new_eq : (found (withRules k defs)).map (codeProved F) = new)
    (old_levels : ∀ i, levels[(E.heads.map i).val]?.getD 0 = 0) (no_more : levels.length ≤ k.judgments.length)
    (all_settled : (found (withRules k defs)).all settled = true)
    (all_stratified : new.all (·.stratified levels) = true) (all_apart : allApart (new.map (·.conclusion)) = true) :
    Introducing F E levels (found (withRules k defs)) := by
  refine ⟨readings_found accepted, old_levels, no_more, List.all_eq_true.mp all_settled,
    fun r mem => List.all_eq_true.mp all_stratified _ (new_eq ▸ List.mem_map_of_mem mem), ?_⟩
  rw [← new_eq, List.map_map] at all_apart
  exact all_apart

/-- **The inferences of a text at some places are a kernel if each of them has a derivation** from the table. `codes`
are all inferences of the text in numbers. -/
theorem Kernel.of_tests_part {T : DefinitionCode} {derivations : List Derivation}
    (logic_accepted : (readings d).isOk = true) (defines : Introducing F E levels (found (withRules k defs)))
    (table_eq : kernelTable F E defs = T) (accepted : (readings k).isOk = true)
    (codes_eq : (found k).map (clauseOf F) = codes) (inside : ∀ i ∈ places, i < k.rules.length)
    (all_derived : allDerived T (part codes places) derivations = true) :
    Kernel F E levels defs T [] (part k.rules places) where
  logic_accepted := logic_accepted
  defines := defines
  extra_accepted := rfl
  table_eq := table_eq
  accepted := accepted_part accepted inside
  derived _ mem := derived_of_allDerived all_derived _ (codes_part accepted inside F codes_eq ▸ List.mem_map_of_mem mem)
end Tests

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
