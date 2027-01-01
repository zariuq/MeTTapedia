module

public import Mettapedia.GSLT.Compilation.Uniform.OrderedDataCarrier
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# Rewriting with query premises, hosted strictly

`QueryRulesOnTheStep.compile` sends a language whose rewrites are first-order over ordered patterns, and whose premises
query relations, to one transform rule per rewrite with one condition per query. The conditions are read at the graph
of the relations (`ComputedConditions.specialized`, `ComputedConditions.relationGraph`): `graphProgram`. The source is
the language's one-step reduction by the engine (`RootRewritesOnTheStep.sourceSystem`), on a carrier of data closed
under its steps (`QueryRulesOnTheStep.DataCarrier`). The hypotheses are those of
`QueryRulesOnTheStep.stepCorrespondence`: the relations are moded (`QueryPremises.Moded`) and answer data with data
(`QueryPremises.DataRows`).

* **Strict** (`rowsWeak`, `stepWeak`): weak correspondences with potential zero, to the evaluation of the compiled
  rules at the relations (`ComputedConditions.relationEvaluation`) and to the step of `graphProgram` at one frame
  (`ComputedConditions.programSystem`). A term of the carrier is hosted by the states that read as its one row
  (`stepWeak_related_iff`). This is the relation of `QueryRulesOnTheStep.stepCorrespondence`
  (`stepWeak_related_iff_existing`), which is therefore the operational correspondence of a strict one.
* **Footprint** (`taken_single`, `footprint_eq_present`): every admitted firing of `graphProgram` takes one occurrence
  and reads none, since its queries are answered at the graph, not read from the state; at a state that hosts a term,
  its footprint is the whole configuration, the term's one row.
* **No residue** (`no_residue`), on rows.
* **Equations refused** (`compile_refuses_equations`).
* **Controls.** The counter that asks the successor relation at the input its left side binds meets all four
  hypotheses together (`Controls.counter_hypotheses`), and its step from `N(Z)` to `N(S(Z))` is one firing of the
  compiled program at the graph (`Controls.counter_fires`). With the same language and relation, the carrier of all
  patterns fails alone: a collection with a rest is not data (`Controls.all_patterns_not_carrier`). Other hypotheses
  fail in existing controls: an unbound input is refused (`QueryRulesOnTheStep.Controls.unbound_refused`), and a
  relation that looks at its output slot is not moded (`QueryPremises.Controls.peek_not_moded`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Queries

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (RuleWithCondition relationEvaluation relationGraph programSystem specialized
  rewritesBy_relations_iff relations_fragment readsBag_backward_determined readsBag_forward_determined
  makesDetermined_of_writes DeterminedPositive)
open Mettapedia.GSLT.Compilation.Uniform
open QueryPremises (Moded DataRows)
open QueryRulesOnTheStep (compile relations DataCarrier EncodedBag relationStep_of_step relationStep_image
  compiled_restricted compile_origins)
open RootRewritesOnTheStep (encode encode_injective sourceSystem)

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {inputs : String → ℕ → Bool}
  {program : List (RuleWithCondition ℕ Tm)} {carrier : Pattern → Prop}

/-- **The compiled program at the graph of the presentation's relations**: the program the hosting fires. -/
abbrev graphProgram (relEnv : RelationEnv) (language : LanguageDef.Source) (program : List (RuleWithCondition ℕ Tm)) :
    Program (OneFrame.Terms Tm) :=
  specialized ComputedConditions.rows (relationGraph (relations relEnv language)) {ρ | ρ ∈ program}

/-- **The compiled program at the graph is in the determined positive fragment.** -/
theorem fragment (compiled : compile inputs language = .ok program) :
    ∀ r ∈ graphProgram relEnv language program, DeterminedPositive r :=
  relations_fragment
    (fun ρ inProgram => by
      obtain ⟨_, -, origin⟩ := (compile_origins compiled).2 ρ inProgram
      obtain ⟨_, _, _, -, -, rfl⟩ := origin.sides
      simp [rowRule])
    (fun ρ inProgram => by
      obtain ⟨_, -, origin⟩ := (compile_origins compiled).2 ρ inProgram
      obtain ⟨_, _, _, -, -, rfl⟩ := origin.sides
      simp [rowRule])
    (compiled_restricted compiled)

/-! ## The rows layer -/

/-- **A term of the carrier, hosted by the one-row bag of its row**, for the evaluation of the compiled rules at the
relations: one source step for one relation step, both ways, with no silent step. -/
def rowsWeak (moded : Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : DataCarrier relEnv language carrier) (compiled : compile inputs language = .ok program) :
    WeakCorrespondence (sourceSystem relEnv language)
      (relationEvaluation (relations relEnv language) {ρ | ρ ∈ program}) :=
  strictOfMatchingSteps (EncodedBag carrier)
    (by
      rintro a b M ⟨-, rfl⟩ ⟨-, same⟩
      exact encode_injective (Multiset.singleton_inj.mp same))
    (by
      rintro a M M' ⟨inCarrier, rfl⟩ ⟨ρ, inProgram, fired⟩
      obtain ⟨b, sourceStep, rfl⟩ :=
        relationStep_image moded dataRows compiled (carried.data a inCarrier) inProgram fired
      exact ⟨b, sourceStep, carried.closed a b inCarrier sourceStep, rfl⟩)
    (by
      rintro a b M ⟨inCarrier, rfl⟩ sourceStep
      have inB := carried.closed a b inCarrier sourceStep
      exact ⟨_, relationStep_of_step moded dataRows compiled (carried.data a inCarrier)
        (carried.data b inB) sourceStep, inB, rfl⟩)

theorem rowsWeak_strict (moded : Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : DataCarrier relEnv language carrier) (compiled : compile inputs language = .ok program) :
    Strict (rowsWeak moded dataRows carried compiled) :=
  fun _ _ _ => rfl

/-! ## On the step of the program at the graph -/

/-- **A term of the carrier, hosted by the states that read as the one-row bag of its row**, on the step of the
compiled program at the graph of the relations, at one frame. -/
def stepWeak (O : Type) [DecidableEq O] [Infinite O] (moded : Moded relEnv language inputs)
    (dataRows : DataRows relEnv language) (carried : DataCarrier relEnv language carrier)
    (compiled : compile inputs language = .ok program) :
    WeakCorrespondence (sourceSystem relEnv language) (programSystem O (graphProgram relEnv language program)) where
  related a s := ∃ M, EncodedBag carrier a M ∧ ReadsBag s M
  shows a s := ∃ M, EncodedBag carrier a M ∧ ReadsBag s M
  shows_unique := by
    rintro a b s ⟨M, ⟨-, rfl⟩, readsA⟩ ⟨M', ⟨-, rfl⟩, readsB⟩
    exact encode_injective (Multiset.singleton_inj.mp
      (readsAs_unique (ReadsBag.readsAs readsA).1 (ReadsBag.readsAs readsA).2 (ReadsBag.readsAs readsB).2))
  potential := fun _ _ => 0
  readStep := by
    rintro a s s' ⟨M, ⟨inCarrier, rfl⟩, reads⟩ ⟨g, admitted, rfl⟩
    obtain ⟨M', rewrites, reads'⟩ := readsBag_backward_determined reads g admitted
      (makesDetermined_of_writes (fragment compiled g.rule g.member).2.2)
    obtain ⟨ρ, inProgram, fired⟩ :=
      (rewritesBy_relations_iff (R := relations relEnv language) (P := {ρ | ρ ∈ program})).mp
        ⟨g.rule, g.member, rewrites⟩
    obtain ⟨b, sourceStep, rfl⟩ :=
      relationStep_image moded dataRows compiled (carried.data a inCarrier) inProgram fired
    have inB := carried.closed a b inCarrier sourceStep
    exact Or.inr ⟨b, sourceStep, ⟨_, ⟨inB, rfl⟩, reads'⟩, ⟨_, ⟨inB, rfl⟩, reads'⟩⟩
  forward := by
    rintro a b s ⟨M, ⟨inCarrier, rfl⟩, reads⟩ sourceStep
    have inB := carried.closed a b inCarrier sourceStep
    obtain ⟨r, member, single⟩ :=
      (rewritesBy_relations_iff (R := relations relEnv language) (P := {ρ | ρ ∈ program})).mpr
        (relationStep_of_step moded dataRows compiled (carried.data a inCarrier) (carried.data b inB) sourceStep)
    obtain ⟨g, admitted, -, reads'⟩ := readsBag_forward_determined member (fragment compiled r member) reads single
    exact ⟨s, _, .refl, ⟨g, admitted, rfl⟩, ⟨_, ⟨inB, rfl⟩, reads'⟩, ⟨_, ⟨inB, rfl⟩, reads'⟩⟩

variable (O : Type) [DecidableEq O] [Infinite O]

theorem stepWeak_strict (moded : Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : DataCarrier relEnv language carrier) (compiled : compile inputs language = .ok program) :
    Strict (stepWeak O moded dataRows carried compiled) :=
  fun _ _ _ => rfl

theorem stepWeak_related_iff (moded : Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : DataCarrier relEnv language carrier) (compiled : compile inputs language = .ok program)
    {a : Pattern} {s : SState O} :
    (stepWeak O moded dataRows carried compiled).related a s ↔ carrier a ∧ ReadsBag s {encode a} := by
  constructor
  · rintro ⟨M, ⟨inCarrier, rfl⟩, reads⟩
    exact ⟨inCarrier, reads⟩
  · rintro ⟨inCarrier, reads⟩
    exact ⟨_, ⟨inCarrier, rfl⟩, reads⟩

/-- **The relation is the one of the existing correspondence.** -/
theorem stepWeak_related_iff_existing (moded : Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : DataCarrier relEnv language carrier) (compiled : compile inputs language = .ok program)
    {a : Pattern} {s : SState O} :
    (stepWeak O moded dataRows carried compiled).related a s ↔
      (QueryRulesOnTheStep.stepCorrespondence (O := O) moded dataRows carried compiled).related a s :=
  Iff.rfl

omit [Infinite O]

/-! ## Footprint -/

/-- An admitted firing of a compiled rule at the graph takes one occurrence and reads none. -/
theorem taken_single (compiled : compile inputs language = .ok program) {s : SState O}
    (g : Firing O E (graphProgram relEnv language program) s.frame)
    (admitted : (step X O E (graphProgram relEnv language program)).Admits (s := s) g) :
    ∃ o, g.selection.taken = [o] ∧ g.selection.read = [] ∧ o ∈ s.present := by
  obtain ⟨-, ⟨-, -, takeLength, readLength, -, -⟩, enabled, -⟩ := (admits_iff g).mp admitted
  obtain ⟨ρ, inProgram, points, -, -, ruleIs⟩ := ComputedConditions.mem_specialized.mp g.member
  obtain ⟨_, -, origin⟩ := (compile_origins compiled).2 ρ inProgram
  obtain ⟨_, _, _, -, -, rfl⟩ := origin.sides
  rw [ruleIs] at takeLength readLength
  obtain ⟨o, takenIs⟩ : ∃ o, g.selection.taken = [o] :=
    List.length_eq_one_iff.mp (show g.selection.taken.length = 1 from takeLength.symm)
  have readIs : g.selection.read = [] :=
    List.length_eq_zero_iff.mp (show g.selection.read.length = 0 from readLength.symm)
  refine ⟨o, takenIs, readIs, enabled.taken_subset ?_⟩
  show o ∈ g.selection.taken.toFinset
  rw [takenIs]
  exact List.mem_toFinset.mpr (List.mem_singleton_self o)

omit [DecidableEq O] in
/-- **A state that reads as one row has one row.** -/
theorem card_present {s : SState O} {e : Expr} (reads : ReadsBag s {e}) : s.present.card = 1 := by
  obtain ⟨rows, -, bagIs⟩ := reads
  have counted := congrArg Multiset.card bagIs
  rw [Multiset.card_map, Multiset.card_singleton] at counted
  exact counted

/-- **The footprint of every admitted firing at a hosting state is the whole configuration**, its one row. -/
theorem footprint_eq_present (compiled : compile inputs language = .ok program) {a : Pattern} {s : SState O}
    (reads : ReadsBag s {encode a}) (g : Firing O E (graphProgram relEnv language program) s.frame)
    (admitted : (step X O E (graphProgram relEnv language program)).Admits (s := s) g) :
    footprint (step X O E (graphProgram relEnv language program)).toStep g = s.present ∧ s.present.card = 1 := by
  have one := card_present O reads
  obtain ⟨o, takenIs, readIs, present⟩ := taken_single O compiled g admitted
  obtain ⟨only, presentIs⟩ := Finset.card_eq_one.mp one
  have isOnly : o = only := Finset.mem_singleton.mp (presentIs ▸ present)
  refine ⟨?_, one⟩
  ext q
  rw [mem_footprint, presentIs, Finset.mem_singleton]
  show q ∈ g.selection.taken ∨ q ∈ g.selection.read ↔ q = only
  rw [takenIs, readIs, isOnly]
  simp

/-! ## Residue and equations -/

/-- **No proper part of the bag that hosts a term hosts it.** -/
theorem no_residue (moded : Moded relEnv language inputs) (dataRows : DataRows relEnv language)
    (carried : DataCarrier relEnv language carrier) (compiled : compile inputs language = .ok program)
    {a : Pattern} {M : Multiset Expr} (related : (rowsWeak moded dataRows carried compiled).related a M) :
    ¬ HoldsResidue (rowsWeak moded dataRows carried compiled).related (fun x y : Multiset Expr => x < y) a M := by
  obtain ⟨-, wholeIs⟩ := related
  rintro ⟨part, smaller, -, partIs⟩
  have smaller' : @LT.lt (Multiset Expr) _ part M := smaller
  rw [partIs, wholeIs] at smaller'
  exact lt_irrefl _ smaller'

/-- **A language with an authored equation is refused**, by the existing refusal. -/
theorem compile_refuses_equations (equations : language.equations ≠ []) :
    compile inputs language = .error .staticEquations := by
  have notEmpty : language.equations.isEmpty = false := by
    cases isIs : language.equations with
    | nil => exact absurd isIs equations
    | cons _ _ => rfl
  simp [compile, notEmpty]

/-! ## Controls -/

namespace Controls

open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open QueryPremises.Controls (firstInput successor successor_moded successor_data)
open QueryRulesOnTheStep.Controls (counting counter counter_compiles)
open OrderedMatching (isData)

/-- **The four hypotheses hold together**: the counter that asks the successor relation at the input its left side
binds compiles, its relations are moded and answer data with data, and its data are closed under its steps. -/
theorem counter_hypotheses :
    ∃ program, compile firstInput (counter "x") = .ok program ∧ Moded successor (counter "x") firstInput ∧
      DataRows successor (counter "x") ∧ DataCarrier successor (counter "x") (fun term => isData term = true) := by
  obtain ⟨program, compiled⟩ := counter_compiles
  exact ⟨program, compiled, successor_moded _, successor_data _,
    OrderedDataCarrier.carrier compiled (successor_data _) (by decide +kernel)⟩

/-- **Negative: the carrier fails alone.** The same language and relation compile, are moded and answer data with
data, but the carrier of all patterns holds a collection with a rest, which is not data. -/
theorem all_patterns_not_carrier :
    (∃ program, compile firstInput (counter "x") = .ok program) ∧ Moded successor (counter "x") firstInput ∧
      DataRows successor (counter "x") ∧ ¬ DataCarrier successor (counter "x") (fun _ => True) := by
  refine ⟨counter_compiles, successor_moded _, successor_data _, fun carried => ?_⟩
  have data := carried.data (.collection .vec [] (some "tail")) trivial
  simp [isData] at data

/-- `N(Z)`. -/
def countZero : Pattern := .apply "N" [.apply "Z" []]

/-- `N(S(Z))`. -/
def countOne : Pattern := .apply "N" [.apply "S" [.apply "Z" []]]

/-- **One source step and its firing.** The counter steps from `N(Z)` to `N(S(Z))`, asking the successor relation at
`Z`; from the one-row state of `N(Z)`, the compiled program at the graph fires once, to a state that reads as the row
of `N(S(Z))`. -/
theorem counter_fires :
    ∃ program, compile firstInput (counter "x") = .ok program ∧
      Step (engineBasePremises successor) (counter "x") countZero countOne ∧
      ∃ next, (programSystem ℕ (graphProgram successor (counter "x") program)).Step (rowState (encode countZero))
        next ∧ ReadsBag next {encode countOne} := by
  obtain ⟨program, compiled⟩ := counter_compiles
  have carried := OrderedDataCarrier.carrier compiled (successor_data _) (by decide +kernel)
  have stepped : Step (engineBasePremises successor) (counter "x") countZero countOne := by
    refine (QueryPremises.step_iff_instance (successor_moded _) (successor_data _)
      (fun rule member => ((compile_origins compiled).1 rule member).elim fun _ found => found.2.source)
      (by decide +kernel) countOne).mpr
      ⟨counting "x", List.mem_singleton_self _, [("x", .apply "Z" []), ("y", .apply "S" [.apply "Z" []])],
        by decide +kernel, by decide +kernel, ?_⟩
    intro relation arguments member
    simp only [counting, List.mem_singleton, Premise.relationQuery.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    decide +kernel
  have start := (stepWeak_related_iff ℕ (successor_moded _) (successor_data _) carried compiled).mpr
    ⟨show isData countZero = true by decide +kernel, rowState_reads (encode countZero)⟩
  obtain ⟨next, fired, related, -⟩ :=
    (stepWeak_strict ℕ (successor_moded _) (successor_data _) carried compiled).forward_one start stepped
  exact ⟨program, compiled, stepped, next, fired,
    ((stepWeak_related_iff ℕ (successor_moded _) (successor_data _) carried compiled).mp related).2⟩

end Controls

#print axioms fragment
#print axioms rowsWeak
#print axioms stepWeak
#print axioms stepWeak_related_iff_existing
#print axioms footprint_eq_present
#print axioms no_residue
#print axioms compile_refuses_equations
#print axioms Controls.counter_hypotheses
#print axioms Controls.all_patterns_not_carrier
#print axioms Controls.counter_fires

end Mettapedia.GSLT.Compilation.Hosting.Queries
