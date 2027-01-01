module

public import Mettapedia.GSLT.Compilation.Correctness.CodedWalks
public import Mettapedia.GSLT.Compilation.Correctness.SchematicConversion

/-!
# Families of languages beyond a finite catalogue

`CodedWalks.catalogue` computes the offers of a family of stages whose languages are drawn from a finite catalogue
by a computable selection. The public checker is computable on codes uniformly in the language
(`EngineCoded.Schematic.Uniform.checkStep_uniform`), so no finite catalogue is needed: the offers are computable on
codes whenever the stage's rules are computable on codes in the index (`offers_uniform`). A finite catalogue with a
computable selection has rules computable in the index (`catalogue_rewrites`), so `CodedWalks.catalogue` and
`CodedWalks.catalogue_iff` are special cases (`catalogue_of_uniform`, `family_iff`, `catalogue_iff_of_family`).

The generalization is strict: the family whose stage `k` has the one rule stepping the numeral `k` to `Done` has
rules computable in the index, its steps are enumerable on codes (`numbered_enumerable`), and it is drawn from no
finite catalogue (`numbered_not_catalogue`).

## Walks with conversion evidence

A compiled walk alternates contractions, whose witnesses may convert internally, with changes of representative
modulo the equations of its stage. Walks are enumerable exactly when contractions and conversions are
(`CodedWalks.histories_iff`). Conversion evidence supplies both from enumerable providers and stage data computable
in the stage, whatever equations the stages declare (`conversion_of_provider`, `contraction_of_provider`), so walks,
traces and reductions of a diagram are enumerable (`walks_of_provider`), and `family_iff` holds with enumerable
providers in place of computable tuples (`family_iff_of_provider`). Equation-free stages need only their rules
(`conversion_of_free`, `contraction_of_free`, `family_iff_of_free`); `family_iff` is the case of computable tuples
with its scheduler `CodedWalks.plain`. The diagram `growing` has an equation only from stage one on; its walks are
enumerable (`growing_walks`), and the equation changes conversion there (`growing_conversion`).

The provider hypothesis is exact: along the diagram `asking test`, whose rule asks its provider about its subject,
compiled walks are enumerable exactly when the provider is (`asking_walks_iff`), so they are for a computable test
(`asking_computable`) and are not for the halting oracle (`asking_oracle`). Enumerable is the most that holds with
equations: along the history machine, compiled walks are enumerable while their conversions are not decidable
(`historical_walks`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchematicFamilies

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep PatternCode
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (tableOr_computable)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic (TuplesComputable)

/-! ## Offers of a computably coded family -/

section Offers

variable {I : Type} [Coded I] (env : I → RelationEnv) (lang : I → LanguageDef.Source)

/-- **The offers of a computably coded family of languages are computable on codes**: for a family of environments
whose tuples are computable on codes and a family of languages whose rules are, in the bound, the stage and the
source. -/
theorem offers_uniform (relations : TuplesComputable env) (rewrites : CodeComputable fun i => (lang i).rewrites) :
    CodeComputable₂ (CodedWalks.offers env lang) :=
  ((SchematicEnumeration.listing_uniform env lang relations rewrites).comp
    (pair (fst.comp snd) (pair fst (snd.comp snd)))).of_eq fun _ => rfl

/-- **A finite catalogue with a computable selection has rules computable in the index.** -/
theorem catalogue_rewrites (base : LanguageDef.Source) (languages : List LanguageDef.Source) {select : I → ℕ}
    (choice : CodeComputable select) (atStage : ∀ i, lang i = languages.getD (select i) base) :
    CodeComputable fun i => (lang i).rewrites := by
  have table := tableOr_computable (α := I) (β := List RewriteRule) (fallback := fun _ => base.rewrites) (const _)
    (languages.map fun L => fun _ : I => L.rewrites) (by
      intro f member
      obtain ⟨L, _, rfl⟩ := List.mem_map.mp member
      exact const _)
  refine (table.comp (pair choice CodeComputable.id)).of_eq fun i => ?_
  change (languages.map fun L => fun _ : I => L.rewrites).getD (select i) (fun _ => base.rewrites) i =
    (lang i).rewrites
  rw [atStage, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases languages[select i]? <;> rfl

/-- `CodedWalks.catalogue` is the special case of a finite catalogue. -/
theorem catalogue_of_uniform (relations : TuplesComputable env) (base : LanguageDef.Source) (languages : List LanguageDef.Source)
    {select : I → ℕ} (choice : CodeComputable select) (atStage : ∀ i, lang i = languages.getD (select i) base) :
    CodeComputable₂ (CodedWalks.offers env lang) :=
  offers_uniform env lang relations (catalogue_rewrites lang base languages choice atStage)

end Offers

/-! ## Diagrams -/

section Diagrams

open _root_.CategoryTheory
open IndexedOperational.OperationalColimits (Reduction)
open Control.FilteredEvaluationSearch (Probe Cofinal)
open IndExecution (programs runAt)

variable {J : Type} [SmallCategory J] (D : FilteredExecution.Diagram J) [Coded J]

theorem plain_uniform (relations : TuplesComputable (fun k => (D.stage k).provider))
    (rewrites : CodeComputable fun k => (D.stage k).language.rewrites) : CodeComputable₂ (CodedWalks.plain D) :=
  list_cons (pair option_none (snd.comp snd))
    (list_map (image := fun (_ : ℕ × J × Pattern) (p : Witness × Pattern) => (some p.1, p.2))
      (offers_uniform (fun k => (D.stage k).provider) (fun k => (D.stage k).language) relations rewrites)
      (pair (option_some (fst.comp snd)) (snd.comp snd)))

/-- **Traces and reductions from one supply of edges**: a supply computable on codes that lists every edge of every
stage gives enumerable traces and reductions, and a reduction holds exactly when some trace stays in the scheduler's
turns from some bound on. -/
theorem family_of_supply [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    {next : ℕ → J × Pattern → List (Option Witness × Pattern)} (computes : CodeComputable₂ next)
    (lists : ∀ k x w y, CodedWalks.Edge D k x w y ↔ ∃ n, (w, y) ∈ next n (k, x)) :
    EnumerableOnCodes (CodedWalks.Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
    ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
      ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes next b (x,y) := by
  refine ⟨CodedWalks.evidence D probes prepare computes lists,
    CodedWalks.reductions D probes focus covers prepare computes lists, ?_⟩
  intro x y
  rw [CodedWalks.realized D probes focus covers]
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨n, seen⟩ := (CodedWalks.turns D probes lists _).complete p h
    exact ⟨n, p, seen⟩
  · rintro ⟨n, p, hit⟩
    exact ⟨p, (CodedWalks.turns D probes lists _).sound n p (hit n le_rfl)⟩

/-- **`CodedWalks.catalogue_iff` for a computably coded family of languages**: the hypotheses that the stage
languages are drawn from a finite catalogue by a computable selection are replaced by the single hypothesis that the
stage's rules are computable on codes in the stage, which `catalogue_rewrites` derives from them. -/
theorem family_iff [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (rewrites : CodeComputable fun k => (D.stage k).language.rewrites)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (CodedWalks.Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
    ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
      ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes (CodedWalks.plain D) b (x,y) :=
  family_of_supply D probes focus covers prepare (plain_uniform D relations rewrites) (CodedWalks.plain_iff D free)

/-! ## Walks with conversion evidence -/

open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion (dataOf)
open SchematicEnumeration (ProviderEnumerable)

/-- Whether a reading lets the internal requests of a contraction convert. -/
def equational : ScopedContexts.Reading → Bool
  | .presentation => false
  | .equational => true

omit [Coded J] in
/-- **A contraction is a step at the written arguments, or one whose internal conversions are conversion**, as the
reading of its stage selects. -/
theorem contraction_iff (s : J × Pattern) (p : Witness × Pattern) :
    CodedWalks.Contraction D s p ↔
      if equational (D.stage s.1).reading = true then
        StepValid (D.stage s.1).provider (D.stage s.1).language s.2 p.1 p.2
          (declaredBoundaryPolicy (D.stage s.1).provider (D.stage s.1).language)
      else StepValid (D.stage s.1).provider (D.stage s.1).language s.2 p.1 p.2 := by
  change StepValid _ _ s.2 p.1 p.2 (ScopedContexts.policy (D.stage s.1).provider (D.stage s.1).language
    (D.stage s.1).reading) ↔ _
  unfold ScopedContexts.policy
  cases (D.stage s.1).reading <;> rfl

/-- **Conversions along a diagram are enumerable on codes** when its providers are enumerable and the rules,
equations and signatures of its languages are computable on codes in the stage. -/
theorem conversion_of_provider (provider : ProviderEnumerable fun k => (D.stage k).provider)
    (data : CodeComputable fun k => dataOf (D.stage k).language) :
    EnumerableOnCodes (CodedWalks.Conversion D) :=
  SchematicConversion.family_conversion (language := fun k => (D.stage k).language) provider data

/-- **Contractions along a diagram are enumerable on codes**, with their witnesses, under the same hypotheses and a
reading computable in the stage. -/
theorem contraction_of_provider (provider : ProviderEnumerable fun k => (D.stage k).provider)
    (data : CodeComputable fun k => dataOf (D.stage k).language)
    (readings : CodeComputable fun k => equational (D.stage k).reading) :
    EnumerableOnCodes (CodedWalks.Contraction D) :=
  (EnumerableOnCodes.select (test := fun s : J × Pattern => equational (D.stage s.1).reading) (readings.comp fst)
    (SchematicConversion.family_presentation (language := fun k => (D.stage k).language) provider
      ((fst.comp data).of_eq fun _ => rfl))
    (SchematicConversion.family_declared (language := fun k => (D.stage k).language) provider data)).of_iff
    fun s p => (contraction_iff D s p).symm

/-- On equation-free stages, conversion is equality. -/
theorem conversion_of_free (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (CodedWalks.Conversion D) :=
  enumerableOnCodes_of_bounded (listing := fun _ s => [s.2]) patternCode_injective'
    (list_cons (snd.comp snd) list_nil) fun s y => by
      change Equivalent _ _ s.2 y ↔ _
      rw [SchematicConversion.equivalent_iff_eq (free s.1)]
      simp only [List.mem_singleton, exists_const]
      exact eq_comm

/-- On equation-free stages, a contraction is a step at the written arguments in either reading. -/
theorem contraction_of_free (provider : ProviderEnumerable fun k => (D.stage k).provider)
    (rewrites : CodeComputable fun k => (D.stage k).language.rewrites)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (CodedWalks.Contraction D) :=
  (SchematicConversion.family_presentation (language := fun k => (D.stage k).language) provider rewrites).of_iff
    fun s p => by
      rw [contraction_iff D s p]
      split
      · exact (stepValid_declared_iff_of_isEquationFree (free s.1) p.1).symm
      · exact Iff.rfl

/-- **Compiled walks with conversion evidence are enumerable**, together with the traces of a cofinal listing of
probes and the reductions of the colimit, when the providers are enumerable and the data and readings of the stages
are computable on codes in the stage. Stages may declare any equations, conditional ones included. -/
theorem walks_of_provider [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (provider : ProviderEnumerable fun k => (D.stage k).provider)
    (data : CodeComputable fun k => dataOf (D.stage k).language)
    (readings : CodeComputable fun k => equational (D.stage k).reading) :
    EnumerableOnCodes (CodedWalks.History D) ∧ EnumerableOnCodes (CodedWalks.Valid D probes) ∧
    EnumerableOnCodes (fun x y => Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) := by
  have fire := contraction_of_provider D provider data readings
  have eqv := conversion_of_provider D provider data
  exact ⟨(CodedWalks.histories_iff D).mpr ⟨fire, eqv⟩, CodedWalks.uniform D probes focus covers prepare fire eqv⟩

/-- **`family_iff` with enumerable providers**, for stages with equations: one supply computable on codes lists every
edge, and the traces it schedules realize exactly the reductions. -/
theorem family_iff_of_provider [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (provider : ProviderEnumerable fun k => (D.stage k).provider)
    (data : CodeComputable fun k => dataOf (D.stage k).language)
    (readings : CodeComputable fun k => equational (D.stage k).reading) :
    ∃ next : ℕ → J × Pattern → List (Option Witness × Pattern), CodeComputable₂ next ∧
      (∀ k x w y, CodedWalks.Edge D k x w y ↔ ∃ n, (w, y) ∈ next n (k, x)) ∧
      EnumerableOnCodes (CodedWalks.Valid D probes) ∧
      EnumerableOnCodes (fun x y =>
        Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
      ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
        ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes next b (x,y) := by
  obtain ⟨next, computes, lists⟩ := CodedWalks.primitive_supply D
    (contraction_of_provider D provider data readings) (conversion_of_provider D provider data)
  exact ⟨next, computes, lists, family_of_supply D probes focus covers prepare computes lists⟩

/-- **The equation-free case with enumerable providers**: the rules of the stages suffice. -/
theorem family_iff_of_free [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (provider : ProviderEnumerable fun k => (D.stage k).provider)
    (rewrites : CodeComputable fun k => (D.stage k).language.rewrites)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    ∃ next : ℕ → J × Pattern → List (Option Witness × Pattern), CodeComputable₂ next ∧
      (∀ k x w y, CodedWalks.Edge D k x w y ↔ ∃ n, (w, y) ∈ next n (k, x)) ∧
      EnumerableOnCodes (CodedWalks.Valid D probes) ∧
      EnumerableOnCodes (fun x y =>
        Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
      ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
        ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes next b (x,y) := by
  obtain ⟨next, computes, lists⟩ := CodedWalks.primitive_supply D
    (contraction_of_free D provider rewrites free) (conversion_of_free D free)
  exact ⟨next, computes, lists, family_of_supply D probes focus covers prepare computes lists⟩

/-- **`CodedWalks.catalogue_iff` is the finite-catalogue case of `family_iff`**: a finite catalogue with a computable
selection has rules computable in the stage (`catalogue_rewrites`). -/
theorem catalogue_iff_of_family [IsFiltered J] {i j : J} (probes : ℕ → Option (Probe i j)) (focus : J → ℕ → Bool)
    (covers : Cofinal probes) (prepare : CodeComputable₂ (CodedWalks.request D probes))
    (relations : TuplesComputable (fun k => (D.stage k).provider))
    (base : LanguageDef.Source) (languages : List LanguageDef.Source) {select : J → ℕ} (choice : CodeComputable select)
    (atStage : ∀ k, (D.stage k).language = languages.getD (select k) base)
    (free : ∀ k, (D.stage k).language.isEquationFree = true) :
    EnumerableOnCodes (CodedWalks.Valid D probes) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y)) ∧
    ∀ x y, Reduction (programs D focus).F (runAt D focus i x) (runAt D focus j y) ↔
      ∃ bound p, ∀ b ≥ bound, p ∈ CodedWalks.turn D probes (CodedWalks.plain D) b (x,y) :=
  family_iff D probes focus covers prepare relations
    (catalogue_rewrites (fun k => (D.stage k).language) base languages choice atStage) free

end Diagrams

/-! ## A family drawn from no finite catalogue -/

/-- The rule of stage `k`: the numeral `k`, a closed term, steps to `Done`. -/
def numberRule (k : ℕ) : RewriteRule :=
  ⟨"Number", [], [], GSLT.LanguageDef.PartialRecursive.num k, .apply "Done" [], none⟩

/-- Stage `k` of the numbered family. -/
def numbered (k : ℕ) : LanguageDef.Source := LanguageDef.Source.ofRows "Numbered" [] [] [] [numberRule k]

theorem rule_mk : CodeComputable fun x : String × List (String × TypeExpr) × List Premise × Pattern × Pattern ×
    Option RuleBindingSpec => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩ : RewriteRule) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem numbered_rewrites : CodeComputable fun k => (numbered k).rewrites :=
  (list_cons (rule_mk.comp (pair (const "Number") (pair (const []) (pair (const []) (pair
    GSLT.LanguageDef.RewritingUniversality.num_codeComputable (pair (const (Pattern.apply "Done" [])) (const none)))))))
    (const [])).of_eq fun _ => rfl

/-- **The numbered family is listed by one program.** -/
theorem numbered_enumerable :
    EnumerableOnCodes (fun (x : ℕ × Pattern) (t : Pattern) => Step RelationEnv.empty (numbered x.1) x.2 t) :=
  (SchematicEnumeration.family_steps_enumerable (fun _ : ℕ => RelationEnv.empty) numbered
    ((const []).of_eq fun _ => rfl) numbered_rewrites).2

theorem numbered_injective : Function.Injective numbered := by
  intro a b same
  have rules := congrArg LanguageDef.Source.rewrites same
  simp only [numbered, LanguageDef.Source.ofRows, numberRule, List.cons.injEq, RewriteRule.mk.injEq] at rules
  exact GSLT.LanguageDef.RewritingUniversality.num_injective rules.1.2.2.2.1

theorem getD_mem_cons {α : Type} (items : List α) (index : ℕ) (fallback : α) :
    items.getD index fallback ∈ fallback :: items := by
  rw [List.getD_eq_getElem?_getD]
  cases found : items[index]? with
  | none => exact List.mem_cons_self
  | some item => exact List.mem_cons_of_mem _ (List.mem_of_getElem? found)

/-- **The numbered family is drawn from no finite catalogue**: its stages are pairwise distinct, while a catalogue
offers finitely many languages. -/
theorem numbered_not_catalogue :
    ¬ ∃ (base : LanguageDef.Source) (languages : List LanguageDef.Source) (select : ℕ → ℕ),
      ∀ k, numbered k = languages.getD (select k) base := by
  rintro ⟨base, languages, select, atStage⟩
  have finite : (Set.range numbered).Finite :=
    (List.finite_toSet (base :: languages)).subset (by
      rintro _ ⟨k, rfl⟩
      rw [atStage k]
      exact getD_mem_cons languages (select k) base)
  exact Set.infinite_range_of_injective numbered_injective finite

/-! ## A diagram whose equations arrive later -/

section Growing

open _root_.CategoryTheory
open IndexedOperational.OperationalColimits (Reduction)
open Control.ListedStageRoutes (sequenceProbes sequenceProbes_cofinal)
open IndExecution (programs runAt)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion (dataOf)
open SchematicEnumeration (ProviderEnumerable)

/-- The equation `B = A`. -/
def sameLaw : Equation := ⟨"Same", [], [], .apply "B" [], .apply "A" [], none⟩

/-- The rule `A → C`. -/
def goRule : RewriteRule := ⟨"Go", [], [], .apply "A" [], .apply "C" [], none⟩

/-- Stage `0` has the rule alone; every later stage adds the equation `B = A`. -/
def grown (n : ℕ) : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Grown" [] [] (if n = 0 then [] else [sameLaw]) [goRule]

theorem grown_zero_free : (grown 0).isEquationFree = true := rfl

theorem grown_one_not_free : (grown 1).isEquationFree = false := rfl

/-- Conversion only grows along the stages. -/
theorem grown_mono (E : RelationEnv) {i j : ℕ} (le : i ≤ j) {a b : Pattern} (same : Equivalent E (grown i) a b) :
    Equivalent E (grown j) a b := by
  rcases Nat.eq_zero_or_pos i with rfl | positive
  · obtain rfl := (SchematicConversion.equivalent_iff_eq grown_zero_free).mp same
    exact (equivalentSetoid E (grown j)).iseqv.refl a
  · have later : grown i = grown j := by
      simp [grown, Nat.pos_iff_ne_zero.mp positive, show j ≠ 0 by omega]
    rwa [← later]

/-- Stage `n` reads the presentation of `grown n` over the empty environment. -/
def growingStage (n : ℕ) : FilteredExecution.Stage := ⟨grown n, RelationEnv.empty, .presentation⟩

/-- The stages `grown n` along `ℕ`, each term carried unchanged. -/
def growing : FilteredExecution.Diagram ℕ where
  stage := growingStage
  arrow {i j} f := {
    mapTerm := fun x => x
    mapEquiv := fun same => grown_mono RelationEnv.empty (leOfHom f) same
    mapStep := by
      rintro a b ⟨redex, contractum, before, ⟨w, step⟩, after⟩
      have moved : StepValid RelationEnv.empty (grown j) redex w contractum :=
        (SchematicEnumeration.stepValid_language (L := grown i) (L' := grown j) rfl).mp step
      exact GSLT.closure_step_of_step (S := (growingStage j).source)
        ⟨redex, contractum, grown_mono _ (leOfHom f) before, ⟨w, moved⟩, grown_mono _ (leOfHom f) after⟩ }
  identity _ _ := rfl
  compose _ _ _ := rfl

theorem growing_hop : CodeComputable (CodedWalks.hop growing) :=
  pair (nat_add fst (const 1)) snd

theorem growing_data : CodeComputable fun k => dataOf (growing.stage k).language := by
  have zero : CodeComputable fun k : ℕ => decide (k = 0) :=
    (beq_of_injective (β := ℕ) fun _ _ same => by simpa only [code_nat] using same).comp
      (pair CodeComputable.id (const 0))
  refine (pair (const [goRule]) (pair (CodeComputable.ite zero (const []) (const [sameLaw])) (const []))).of_eq
    fun k => ?_
  by_cases atZero : k = 0
  · subst atZero
    rfl
  · simp [atZero, growing, growingStage, grown, dataOf, LanguageDef.Source.ofRows]

theorem growing_provider : ProviderEnumerable fun k => (growing.stage k).provider :=
  SchematicConversion.provider_of_tuples (SchematicConversion.tuples_of_computable ((const []).of_eq fun _ => rfl))

theorem growing_readings : CodeComputable fun k => equational (growing.stage k).reading :=
  (const false).of_eq fun _ => rfl

/-- **Walks along a diagram whose equations arrive later are enumerable**, with the traces between any two stages
and the reductions of the colimit. -/
theorem growing_walks (focus : ℕ → ℕ → Bool) (i j : ℕ) :
    EnumerableOnCodes (CodedWalks.History growing) ∧
    EnumerableOnCodes (CodedWalks.Valid growing (sequenceProbes i j)) ∧
    EnumerableOnCodes (fun x y =>
      Reduction (programs growing focus).F (runAt growing focus i x) (runAt growing focus j y)) :=
  walks_of_provider growing (sequenceProbes i j) focus (sequenceProbes_cofinal i j)
    (CodedWalks.prepare_sequence growing growing_hop i j) growing_provider growing_data growing_readings

/-- At stage one, `B` and `A` are convertible. -/
theorem grown_same : Equivalent RelationEnv.empty (grown 1) (.apply "B" []) (.apply "A" []) := by
  have unconditional : UnconditionalEquations (grown 1) := by
    intro equation member
    obtain rfl := List.mem_singleton.mp member
    rfl
  refine literal_inclusion RelationEnv.empty (grown 1) unconditional (Relation.EqvGen.rel _ _ ?_)
  have authored := AuthoredEquation.forward (relEnv := RelationEnv.empty) (language := grown 1)
    (equation := sameLaw) (source := .apply "B" []) (initial := []) (final := []) (witnesses := [])
    (List.mem_singleton.mpr rfl) rfl (MatchSpec.matchRel_complete (.apply .nil rfl)) (.nil [])
  exact EquationStep.inContext .hole (Or.inl authored)

/-- **The equation arrives at stage one**: `B` and `A` are not convertible at stage zero and are at stage one. -/
theorem growing_conversion :
    ¬ CodedWalks.Conversion growing (0, .apply "B" []) (.apply "A" []) ∧
      CodedWalks.Conversion growing (1, .apply "B" []) (.apply "A" []) := by
  refine ⟨fun same => ?_, grown_same⟩
  have equal := (SchematicConversion.equivalent_iff_eq (E := RelationEnv.empty) grown_zero_free).mp same
  simp at equal

/-- **The colimit uses the later equation**: `B`, given at stage zero, reduces to `C` through stage one, where
`B = A` and `A → C`. -/
theorem growing_reduces (focus : ℕ → ℕ → Bool) :
    Reduction (programs growing focus).F (runAt growing focus 0 (.apply "B" [])) (runAt growing focus 0 (.apply "C" []))
    := by
  rw [IndExecution.probes_iff]
  have checked : checkStep RelationEnv.empty (grown 1) (.apply "A" []) (.rule 0 [] []) = some (.apply "C" []) := by
    decide +kernel
  have step : Step RelationEnv.empty (grown 1) (.apply "A" []) (.apply "C" []) :=
    ⟨_, (checkStep_eq_some_iff _ _ _).mp checked⟩
  exact ⟨1, homOfLE (Nat.zero_le _), homOfLE (Nat.zero_le _), ((growing.stage 1).run_iff _ _ _).mpr
    (GSLT.closure_step_of_step (S := (growingStage 1).source)
      ⟨.apply "A" [], .apply "C" [], grown_same, step, (equivalentSetoid _ _).iseqv.refl _⟩)⟩

end Growing

/-! ## The boundary for compiled walks -/

section Boundary

open SchematicEnumeration (ProviderEnumerable)
open Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion (dataOf)
open ScopedSearch.Parameter (accept language proof controls)
open Mettapedia.Languages.PartrecMachine (historyMachine)

/-- The diagram that keeps, at every stage, the one-rule language whose rule asks its provider about its subject. -/
def asking (test : Pattern → Bool) : FilteredExecution.Diagram ℕ where
  stage _ := ⟨language, accept test, .presentation⟩
  arrow _ := IndexedOperational.PathTranslation.id _
  identity _ _ := rfl
  compose _ _ _ := rfl

/-- The witness of the one rule is computable on codes from the subject. -/
theorem proof_computable : CodeComputable proof :=
  (EngineCoded.rule_computable.comp (pair (const 0) (pair (list_cons (pair (const "x") CodeComputable.id) list_nil)
    (list_cons (EngineCoded.base_computable.comp (list_cons (pair (const "x") CodeComputable.id) list_nil))
      list_nil)))).of_eq fun _ => rfl

/-- **The provider boundary for compiled walks.** Along `asking test`, compiled walks are enumerable on codes exactly
when the provider is. -/
theorem asking_walks_iff (test : Pattern → Bool) :
    EnumerableOnCodes (CodedWalks.History (asking test)) ↔ SchematicConversion.TuplesEnumerable (accept test) := by
  constructor
  · intro walks
    have fire := ((CodedWalks.histories_iff (asking test)).mp walks).1
    apply (SchematicEnumeration.accept_step_iff_provider test).mp
    refine (fire.comap (f := fun x : Pattern => ((0 : ℕ), x)) (g := fun x y => (proof x, y))
      (pair (const 0) CodeComputable.id) (pair (proof_computable.comp fst) snd)).of_iff fun x y =>
        (contraction_iff (asking test) (0, x) (proof x, y)).trans ?_
    show StepValid (accept test) language x (proof x) y ↔ Step (accept test) language x y
    refine ⟨fun valid => ⟨_, valid⟩, fun ⟨w, valid⟩ => ?_⟩
    obtain ⟨-, -, rfl⟩ := (controls test x y w).mp valid
    exact valid
  · intro tuples
    have provider : ProviderEnumerable fun k => ((asking test).stage k).provider :=
      SchematicConversion.provider_of_tuples tuples
    have data : CodeComputable fun k => dataOf ((asking test).stage k).language :=
      (const (dataOf language)).of_eq fun _ => rfl
    have readings : CodeComputable fun k => equational ((asking test).stage k).reading :=
      (const false).of_eq fun _ => rfl
    exact (CodedWalks.histories_iff _).mpr
      ⟨contraction_of_provider _ provider data readings, conversion_of_provider _ provider data⟩

/-- With a computable test, the compiled walks of `asking test` are enumerable on codes. -/
theorem asking_computable (test : Pattern → Bool) (computes : CodeComputable test) :
    EnumerableOnCodes (CodedWalks.History (asking test)) :=
  (asking_walks_iff test).mpr
    (SchematicConversion.tuples_of_computable (SchematicEnumeration.accept_tuples_computable test computes))

/-- With the halting oracle as test, the compiled walks of `asking test` are not enumerable on codes. -/
theorem asking_oracle : ¬ EnumerableOnCodes (CodedWalks.History (asking ScopedSearch.Parameter.oracle)) :=
  fun walks => ScopedSearch.Parameter.no_effective_step
    ((SchematicEnumeration.accept_step_iff_provider _).mpr ((asking_walks_iff _).mp walks))

/-- The diagram that keeps, at every stage, the history machine with its equations. -/
def historical : FilteredExecution.Diagram ℕ where
  stage _ := ⟨historyMachine, RelationEnv.empty, .equational⟩
  arrow _ := IndexedOperational.PathTranslation.id _
  identity _ _ := rfl
  compose _ _ _ := rfl

/-- **Walks through an undecidable word problem.** Along `historical`, compiled walks are enumerable on codes, and
the conversions they take are not decidable on codes. -/
theorem historical_walks :
    EnumerableOnCodes (CodedWalks.History historical) ∧ ¬ DecidableOnCodes (CodedWalks.Conversion historical) := by
  have provider : ProviderEnumerable fun k => (historical.stage k).provider :=
    SchematicConversion.provider_of_tuples SchematicConversion.tuples_empty
  have data : CodeComputable fun k => dataOf (historical.stage k).language :=
    (const (dataOf historyMachine)).of_eq fun _ => rfl
  have readings : CodeComputable fun k => equational (historical.stage k).reading :=
    (const true).of_eq fun _ => rfl
  refine ⟨(CodedWalks.histories_iff _).mpr
    ⟨contraction_of_provider _ provider data readings, conversion_of_provider _ provider data⟩, ?_⟩
  rintro ⟨test, computable, agrees⟩
  refine (SchematicConversion.history_conversion SchematicConversion.tuples_empty).2.1
    ⟨fun p => test (Nat.pair 0 p.1, p.2), computable.comp
      ((Primrec₂.natPair.to_comp.comp (Computable.const 0) Computable.fst).pair Computable.snd), fun s t => ?_⟩
  have read := agrees ((0 : ℕ), s) t
  rw [code_pair] at read
  exact read

end Boundary

#print axioms offers_uniform
#print axioms catalogue_rewrites
#print axioms family_of_supply
#print axioms family_iff
#print axioms catalogue_iff_of_family
#print axioms numbered_enumerable
#print axioms numbered_not_catalogue
#print axioms conversion_of_provider
#print axioms contraction_of_provider
#print axioms conversion_of_free
#print axioms contraction_of_free
#print axioms walks_of_provider
#print axioms family_iff_of_provider
#print axioms family_iff_of_free
#print axioms growing_walks
#print axioms growing_conversion
#print axioms growing_reduces
#print axioms asking_walks_iff
#print axioms asking_computable
#print axioms asking_oracle
#print axioms historical_walks

end Mettapedia.GSLT.Compilation.Correctness.SchematicFamilies
