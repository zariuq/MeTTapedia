module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.Congruence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.Strict
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Mechanisms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.FirstOrderIndependence
public import Mettapedia.GSLT.Compilation.Hosting.Measures

/-!
# The native placement of the reflective calculus, measured

The reflective higher-order calculus is placed on two target steps of the interface by three schemas, communication,
heating and clearing (`FragmentsOfTheStep.ReflectiveCalculus.Rules`): a parallel composition is the union of rows, and
the equations of the source are carried by canonical forms inside rows and by the multiset of rows. It is the control
for the measures of `Hosting.Measures`: each measure the demand run fails (`DemandRunCollapse`) holds here.

The tree places the calculus twice, and both are measured. The placement **by instantiation**
(`ReflectiveCalculus.ByInstantiation`) is a four-rule program of `RuleSyntax.step` at contextual frames, whose
composition is the tensor of states. The placement **by schemas** (`ReflectiveCalculus.Bisimulation`) runs on the
first-order step (`AnnotatedRuns.firstOrder`), an instance of the same interface, with rule instances indexed apart;
its transport is `AnnotatedRuns.firstOrderTransport`. The first bullet is about the first, the others about the
second.

* **Uniform** (`nativeRho_uniform`): the placement by instantiation is a `UniformTranslation` into the step it
  targets, with composition restricted to solvable joint knowledge; it is homomorphic on the nose
  (`Encodings.strict_separation_solvable`, `Encodings.encode_par`).
* **Parallel composition is store union** (`nativeRho_parallelIsUnion`, from `union_represents`).
* **The equations are absorbed** (`nativeRho_absorbsEquations`, from `represents_respects_equations`): an equation
  step of the source costs no firing.
* **Communications that take no common row are independent** (`communications_independent`): at a store that
  represents a process, two admitted communications opened at different instances, the second new to the store,
  are independent in the transport of the first-order step (`AnnotatedRuns.firstOrderTransport`) whenever they take
  no common row. The joint solution is built from the two solutions, since the knowledge of a represented store
  determines its rows. So **the placement preserves the interchange** of the two reductions they complete
  (`nativeRho_preservesInterchange`). For any two firings of the three schemas, when one order runs and neither
  firing makes, reads or reuses what the other takes, both orders run (`independent_of_noninterference`, from
  `GuardFreeProcessOrders.swap_valid`).
* **The footprint of a communication is two rows** (`communication_footprint`, `communication_footprint_card`),
  whatever else the store holds, and it leaves one row fewer (`communication_leaves_one_fewer`).
* **A store of one row communicates nothing** (`one_row_never_communicates`, from
  `Mechanisms.communication_takes_two_rows`): the placement moves only once heating has spread the process over
  rows.
* **One firing for one reduction** (`communication_costs_one`, from `communication_sound`): at a store that
  represents a process, an admitted communication ends at a store that represents a reduct. Before it, heating and
  clearing fire at most the weight of the store (`administration_bounded`, `communication_complete`).
* **A heated store holds no residue** (`heated_holds_no_residue`): no store with its knowledge and strictly fewer of
  its rows represents the same process. A null row is residue, and clearing fires on it
  (`Controls.null_row_is_residue`). The knowledge is another matter: every communication adds its equations to it,
  and no firing removes an equation.

Controls, at the store of four rows that represents `@0?.0 | @0!(0) | @(@0!(0))?.0 | @(@0!(0))!(0)`
(`Controls.fourRows_represents`), whose two names are not equivalent (`Controls.names_differ`):

* `Controls.two_communications_independent`, `Controls.two_reductions_interchange`,
  `Controls.two_reductions_in_either_order`: the communications on the two names are independent and complete two
  reductions of the process, each admitted after the other;
* `Controls.reduction_in_one_firing`, `Controls.fourRows_holds_no_residue`: a reduct is one firing away, and the
  four rows hold no residue;
* `Controls.same_rows_not_independent`: the communication on `@0` opened at two instances takes the same two rows
  both times; both are admitted, and they are independent in no order.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.NativePlacement

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize IsCanonical IsCanonicalList)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefRewriteSystem
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalBag
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalReaction (input output)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns (firstOrderTransport
  firstOrder_independent_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GuardFreeProcessOrders (NoCause NoAsym NoReuse
  SameUpTo swap_valid)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NullsOnTheStep.ParallelClosed (UniformTranslation)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

/-! ## Uniformity, union and equations -/

/-- **The native placement is uniform**: a uniform translation of the reflective calculus into the step, with
composition restricted to solvable joint knowledge, at the success channel `@0`. -/
theorem nativeRho_uniform :
    Nonempty (UniformTranslation (Encodings.rhoParallel ByInstantiation.nameZero)
      (Encodings.stepParallelSolvable ByInstantiation.nameZero)) :=
  (Encodings.strict_separation_solvable Encodings.nameZero_closed).1

/-- **Parallel composition is the union of stores**, for stores that share no occurrence and no rule instance. -/
theorem nativeRho_parallelIsUnion :
    ParallelIsUnion (fun (P : RhoProcess) (C : Store) => Represents C P) parallel unionStore
      (fun C D => Disjoint C.present D.present ∧ Disjoint (mentioned C) (mentioned D)) :=
  fun _ _ _ _ ⟨_, left⟩ ⟨_, right⟩ ⟨apart, separate⟩ => ⟨_, union_represents left right apart separate⟩

/-- **The equations of the source are absorbed**: a store that represents a process represents every process
equal to it. -/
theorem nativeRho_absorbsEquations :
    AbsorbsEquations (fun (P : RhoProcess) (C : Store) => Represents C P) rhoProcessEquations.r :=
  fun _ _ _ equal represented => represents_respects_equations represented equal

/-! ## The footprint of a communication -/

/-- **The footprint of a communication is two rows**: it takes two occurrences and reads none. -/
theorem communication_footprint {C : Store} {index : Nat} {selection : Selection Occ}
    (valid : selection.Valid action label (comm index) C) :
    ∃ o₁ o₂ : Occ, selection.taken = [o₁, o₂] ∧ selection.read = [] ∧ o₁ ∈ C.present ∧ o₂ ∈ C.present := by
  have takes : selection.taken.length = 2 := valid.take_length.symm
  have reads : selection.read.length = 0 := valid.read_length.symm
  obtain ⟨o₁, o₂, takenIs⟩ := List.length_eq_two.mp takes
  refine ⟨o₁, o₂, takenIs, List.length_eq_zero_iff.mp reads, ?_, ?_⟩
  · exact valid.occurrences.taken_subset (List.mem_toFinset.mpr (by rw [takenIs]; simp))
  · exact valid.occurrences.taken_subset (List.mem_toFinset.mpr (by rw [takenIs]; simp))

/-- **The footprint of a communication has two rows**, whatever else the store holds. -/
theorem communication_footprint_card {C : Store} {index : Nat} {selection : Selection Occ}
    (valid : selection.Valid action label (comm index) C) :
    (footprint (AnnotatedRuns.firstOrder action label).toStep (s := C)
      (AnnotatedRuns.Firing.ofPlain (comm index, selection))).card = 2 := by
  obtain ⟨o₁, o₂, taken, read, -, -⟩ := communication_footprint valid
  have distinct : o₁ ≠ o₂ := by
    have nodup := valid.take_distinct
    rw [taken] at nodup
    simpa using nodup
  have whole : footprint (AnnotatedRuns.firstOrder action label).toStep (s := C)
      (AnnotatedRuns.Firing.ofPlain (comm index, selection)) = {o₁, o₂} := by
    ext o
    rw [mem_footprint]
    show o ∈ selection.taken ∨ o ∈ selection.read ↔ _
    rw [taken, read]
    simp
  rw [whole, Finset.card_pair distinct]

/-- **A communication leaves one row fewer**: it takes two rows and makes one. -/
theorem communication_leaves_one_fewer {C : Store} {index : Nat} {selection : Selection Occ}
    (valid : selection.Valid action label (comm index) C) :
    (selection.result label (comm index) C).present.card + 1 = C.present.card := by
  have admitted : (AnnotatedRuns.firstOrder action label).Admits (s := C)
      (AnnotatedRuns.Firing.ofPlain (comm index, selection)) :=
    (AnnotatedRuns.Firing.valid_ofPlain_iff action label (comm index, selection) C).mpr valid
  have counted := card_present_result (AnnotatedRuns.firstOrder action label).toStep admitted
    valid.take_distinct valid.output_distinct
  have takes : selection.taken.length = 2 := valid.take_length.symm
  have makes : selection.made.length = 1 := by
    have lengths := congrArg List.length valid.outputs
    rw [List.length_map] at lengths
    exact lengths
  have counted' : (selection.result label (comm index) C).present.card + selection.taken.length =
      C.present.card + selection.made.length := counted
  omega

/-- **A store of one row communicates nothing**: the process must first be spread over rows. -/
theorem one_row_never_communicates {C C' : Store} (oneRow : C.present.card ≤ 1) : ¬ Communicates C C' := by
  intro fires
  have two := Mechanisms.communication_takes_two_rows fires
  omega

/-! ## One firing for one reduction -/

/-- **The firings of the three schemas, as a system**: stores under the firings of the rule set. -/
abbrev nativeSystem : GSLT := equalityGSLT Store fun C C' => ∃ rule, Rules rule ∧ Fires rule C C'

/-- **A communication completes a reduction in one firing**: at a store that represents `P`, an admitted
communication ends at a store that represents a reduct of `P`, so that reduct does not cost two firings. -/
theorem communication_costs_one {C : Store} {P : RhoProcess} {meaning : Occ → Pattern}
    (represented : RepresentsBy C P meaning) {index : Nat} {selection : Selection Occ}
    (valid : selection.Valid action label (comm index) C) :
    ∃ P' : RhoProcess, rhoLanguageDefGSLT.Step P P' ∧
      ¬ CostsAtLeast (source := rhoLanguageDefGSLT) (target := nativeSystem)
        (fun (Q : RhoProcess) (D : Store) => Represents D Q) P' C 2 := by
  obtain ⟨P', meaning', step, represented'⟩ := communication_sound represented ⟨index, selection, valid, rfl⟩
  refine ⟨P', step, fun costs => ?_⟩
  have fired : nativeSystem.Step C (selection.result label (comm index) C) :=
    show ∃ rule, Rules rule ∧ Fires rule C _ from ⟨comm index, ⟨.comm, index, rfl⟩, selection, valid, rfl⟩
  exact Nat.not_succ_le_self 1 (costs _ (.cons ⟨fired⟩ (.refl _)) ⟨meaning', represented'⟩)

/-! ## Residue -/

/-- **A proper part of a store**: the same knowledge, and strictly fewer of its rows. -/
def ProperPart (D C : Store) : Prop := D.equations = C.equations ∧ D.present ⊂ C.present

/-- **A heated store holds no residue**: no store with its knowledge and strictly fewer of its rows represents the
same process. Every row is a prime of the process. -/
theorem heated_holds_no_residue {C : Store} {P : RhoProcess} {meaning : Occ → Pattern}
    (represented : RepresentsBy C P meaning) (heated : Heated C meaning) :
    ¬ HoldsResidue (fun (Q : RhoProcess) (D : Store) => Represents D Q) ProperPart P C := by
  rintro ⟨D, ⟨knowledge, fewer⟩, meaning', part⟩
  obtain ⟨g, holds⟩ := represented.consistent
  have holdsD : Holds g D.equations := by
    rw [knowledge]
    exact holds
  have same : inventory D.present meaning' = inventory D.present meaning :=
    Finset.sum_congr rfl fun o member => by
      have agree : meaning' o = meaning o :=
        (part.determined g holdsD o member).symm.trans (represented.determined g holds o (fewer.subset member))
      rw [agree]
  obtain ⟨o, inC, notInD⟩ := Finset.exists_of_ssubset fewer
  have split : inventory C.present meaning =
      inventory D.present meaning + inventory (C.present \ D.present) meaning := by
    unfold inventory
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset fewer.subset]
  have one : 1 ≤ Multiset.card (inventory (C.present \ D.present) meaning) := by
    have single : Multiset.card (primes (meaning o)) ≤
        ∑ x ∈ C.present \ D.present, Multiset.card (primes (meaning x)) :=
      Finset.single_le_sum (f := fun x => Multiset.card (primes (meaning x))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_sdiff.mpr ⟨inC, notInD⟩)
    rw [primes_of_isPrime (heated o inC), Multiset.card_singleton] at single
    unfold inventory
    rw [Multiset.card_sum]
    exact single
  have counted := congrArg Multiset.card (represented.inventory_eq.symm.trans split)
  rw [Multiset.card_add, ← same, part.inventory_eq] at counted
  omega

/-! ## Interchange -/

/-- No rule of the three schemas has a check. -/
theorem rules_checks {rule : RuleInstance Tm} (inRules : Rules rule) : rule.checks = [] := by
  obtain ⟨index, rfl | rfl | rfl⟩ := (rules_iff rule).mp inRules <;> rfl

/-- **Firings of the native placement whose footprints do not interfere are independent**, when one order runs:
the first makes nothing the second takes or reads, reads nothing the second takes, and the second makes no
identity the first took. -/
theorem independent_of_noninterference {C : Store} {f g : ConditionalSchedule.Firing Tm Occ} (inF : Rules f.1)
    (inG : Rules g.1) (noCause : NoCause f g) (noAsym : NoAsym f g) (noReuse : NoReuse f g)
    (first : f.2.Valid action label f.1 C) (second : g.2.Valid action label g.1 (f.2.result label f.1 C)) :
    (firstOrderTransport action label).Independent C (AnnotatedRuns.Firing.ofPlain f)
      (AnnotatedRuns.Firing.ofPlain g) := by
  obtain ⟨gValid, fAfter, -⟩ :=
    swap_valid action label (rules_checks inF) (rules_checks inG) noCause noAsym noReuse first second
  exact (firstOrder_independent_iff action label).mpr
    ⟨(AnnotatedRuns.Firing.valid_ofPlain_iff action label f C).mpr first,
      (AnnotatedRuns.Firing.valid_ofPlain_iff action label g C).mpr gValid,
      (AnnotatedRuns.Firing.valid_ofPlain_iff action label g _).mpr second,
      (AnnotatedRuns.Firing.valid_ofPlain_iff action label f _).mpr fAfter⟩

/-- The take equations of a communication at two rows, at a grounding. -/
theorem holds_take_iff (g : Unknown → Pattern) (index : Nat) (o₁ o₂ : Occ) :
    Holds g (Selection.equations label (comm index).take [o₁, o₂]) ↔
      input (g ⟨index, .channel⟩) (g ⟨index, .body⟩) = (label o₁).eval g ∧
        output (g ⟨index, .channel⟩) (g ⟨index, .payload⟩) = (label o₂).eval g := by
  show Holds g [(Tm.input (unknown index .channel) (unknown index .body), label o₁),
    (Tm.output (unknown index .channel) (unknown index .payload), label o₂)] ↔ _
  rw [holds_cons, holds_cons]
  exact ⟨fun ⟨one, two, _⟩ => ⟨one, two⟩, fun ⟨one, two⟩ => ⟨one, two, holds_nil g⟩⟩

theorem extend_same (g : Unknown → Pattern) (index : Nat) (values : Port → Pattern) (port : Port) :
    extend g index values ⟨index, port⟩ = values port := by
  simp [extend]

theorem extend_other (g : Unknown → Pattern) {index other : Nat} (values : Port → Pattern) (port : Port)
    (different : other ≠ index) : extend g index values ⟨other, port⟩ = g ⟨other, port⟩ := by
  simp [extend, different]

/-- **Two communications at one represented store are independent when they take no common row** and are opened
at different instances, the second new to the store: both are admitted, each is admitted after the other, and the
two orders reach one class of stores. -/
theorem communications_independent {C : Store} {P : RhoProcess} {meaning : Occ → Pattern}
    (represented : RepresentsBy C P meaning) {i j : Nat} {first second : Selection Occ}
    (firstValid : first.Valid action label (comm i) C) (secondValid : second.Valid action label (comm j) C)
    (apart : ∀ o ∈ first.taken, o ∉ second.taken) (other : j ≠ i) (fresh : j ∉ mentioned C) :
    (firstOrderTransport action label).Independent C (AnnotatedRuns.Firing.ofPlain (comm i, first))
      (AnnotatedRuns.Firing.ofPlain (comm j, second)) := by
  obtain ⟨a₁, a₂, firstTaken, firstRead, a₁In, a₂In⟩ := communication_footprint firstValid
  obtain ⟨b₁, b₂, secondTaken, secondRead, b₁In, b₂In⟩ := communication_footprint secondValid
  have madeApart : ∀ o ∈ second.made, o ∉ first.made := by
    intro o inSecond inFirst
    have one : label o ∈ first.made.map label := List.mem_map.mpr ⟨o, inFirst, rfl⟩
    have two : label o ∈ second.made.map label := List.mem_map.mpr ⟨o, inSecond, rfl⟩
    rw [firstValid.outputs] at one
    rw [secondValid.outputs] at two
    have same : Tm.react (unknown i .body) (unknown i .payload) =
        Tm.react (unknown j .body) (unknown j .payload) :=
      (List.mem_singleton.mp one).symm.trans (List.mem_singleton.mp two)
    have indices := congrArg Tm.indices same
    simp [Tm.indices, unknown] at indices
    exact other indices.symm
  have secondAfter : second.Valid action label (comm j) (first.result label (comm i) C) := by
    obtain ⟨g₁, holds₁⟩ := (consistent_iff _).mp firstValid.consistent
    obtain ⟨g₂, holds₂⟩ := (consistent_iff _).mp secondValid.consistent
    obtain ⟨holdsC₁, takes₁, -, -⟩ := holds_problem.mp holds₁
    obtain ⟨holdsC₂, takes₂, -, -⟩ := holds_problem.mp holds₂
    rw [firstTaken] at takes₁
    rw [secondTaken] at takes₂
    obtain ⟨in₁, out₁⟩ := (holds_take_iff g₁ i a₁ a₂).mp takes₁
    obtain ⟨in₂, out₂⟩ := (holds_take_iff g₂ j b₁ b₂).mp takes₂
    refine ⟨secondValid.take_distinct, secondValid.output_distinct, secondValid.take_length,
      secondValid.read_length, secondValid.outputs, ⟨?_, ?_, secondValid.occurrences.apart, ?_, ?_⟩, ?_, ?_⟩
    · intro o member
      refine mem_fire.mpr (.inl ⟨secondValid.occurrences.taken_subset member, fun inFirst => ?_⟩)
      exact apart o (List.mem_toFinset.mp inFirst) (List.mem_toFinset.mp member)
    · intro o member
      have inRead : o ∈ second.read := List.mem_toFinset.mp member
      rw [secondRead] at inRead
      exact absurd inRead List.not_mem_nil
    · rw [Finset.disjoint_left]
      intro o member inResult
      rcases mem_fire.mp inResult with ⟨present, -⟩ | made
      · exact Finset.disjoint_left.mp secondValid.occurrences.fresh member present
      · exact madeApart o (List.mem_toFinset.mp member) (List.mem_toFinset.mp made)
    · intro query member
      exact absurd member List.not_mem_nil
    · let g : Unknown → Pattern := extend g₁ j fun port => g₂ ⟨j, port⟩
      have atFirst : ∀ port, g ⟨i, port⟩ = g₁ ⟨i, port⟩ := fun port =>
        extend_other g₁ _ port (Ne.symm other)
      have atSecond : ∀ port, g ⟨j, port⟩ = g₂ ⟨j, port⟩ := fun port => extend_same g₁ j _ port
      have keeps : ∀ {o : Occ}, o ∈ C.present → (label o).eval g = (label o).eval g₁ := fun member =>
        eval_extend_of_fresh g₁ _ (not_mem_label_indices fresh member)
      have agrees : ∀ {o : Occ}, o ∈ C.present → (label o).eval g₁ = (label o).eval g₂ := fun {o} member =>
        (represented.determined g₁ holdsC₁ o member).trans (represented.determined g₂ holdsC₂ o member).symm
      refine (consistent_iff _).mpr ⟨g, holds_problem.mpr ⟨?_, ?_, ?_, holds_nil g⟩⟩
      · show Holds g (first.problem label (comm i) C)
        refine holds_problem.mpr
          ⟨holds_extend_of_fresh holdsC₁ (not_mem_storeIndices fresh) _, ?_, ?_, holds_nil g⟩
        · rw [firstTaken]
          refine (holds_take_iff g i a₁ a₂).mpr ⟨?_, ?_⟩
          · rw [atFirst, atFirst, keeps a₁In]
            exact in₁
          · rw [atFirst, atFirst, keeps a₂In]
            exact out₁
        · rw [firstRead]
          exact holds_nil g
      · rw [secondTaken]
        refine (holds_take_iff g j b₁ b₂).mpr ⟨?_, ?_⟩
        · rw [atSecond, atSecond, keeps b₁In, agrees b₁In]
          exact in₂
        · rw [atSecond, atSecond, keeps b₂In, agrees b₂In]
          exact out₂
      · rw [secondRead]
        exact holds_nil g
    · intro check member
      exact absurd member List.not_mem_nil
  have noCause : NoCause (comm i, first) (comm j, second) := by
    intro o made
    have absent : o ∉ C.present := fun present =>
      Finset.disjoint_left.mp firstValid.occurrences.fresh (List.mem_toFinset.mpr made) present
    exact ⟨fun taken => absent (secondValid.occurrences.taken_subset (List.mem_toFinset.mpr taken)),
      fun read => absent (secondValid.occurrences.kept_subset (List.mem_toFinset.mpr read))⟩
  have noAsym : NoAsym (comm i, first) (comm j, second) := by
    intro o read
    have inRead : o ∈ first.read := read
    rw [firstRead] at inRead
    exact absurd inRead List.not_mem_nil
  have noReuse : NoReuse (comm i, first) (comm j, second) := by
    intro o made taken
    exact Finset.disjoint_left.mp secondValid.occurrences.fresh (List.mem_toFinset.mpr made)
      (firstValid.occurrences.taken_subset (List.mem_toFinset.mpr taken))
  exact independent_of_noninterference ⟨.comm, i, rfl⟩ ⟨.comm, j, rfl⟩ noCause noAsym noReuse firstValid
    secondAfter

/-- **The native placement preserves interchange.** At a store that represents `P`, two admitted communications
that take no common row complete two reductions of `P` by independent firings. -/
theorem nativeRho_preservesInterchange {C : Store} {P : RhoProcess} {meaning : Occ → Pattern}
    (represented : RepresentsBy C P meaning) {i j : Nat} {first second : Selection Occ}
    (firstValid : first.Valid action label (comm i) C) (secondValid : second.Valid action label (comm j) C)
    (apart : ∀ o ∈ first.taken, o ∉ second.taken) (other : j ≠ i) (fresh : j ∉ mentioned C) :
    ∃ P₁ P₂ : RhoProcess, rhoLanguageDefGSLT.Step P P₁ ∧ rhoLanguageDefGSLT.Step P P₂ ∧
      PreservesInterchange (AnnotatedRuns.firstOrder action label).toStep
        (fun (Q : RhoProcess) (D : Store) => Represents D Q) (firstOrderTransport action label) P₁ P₂ C := by
  obtain ⟨P₁, meaning₁, step₁, represented₁⟩ := communication_sound represented ⟨i, first, firstValid, rfl⟩
  obtain ⟨P₂, meaning₂, step₂, represented₂⟩ := communication_sound represented ⟨j, second, secondValid, rfl⟩
  exact ⟨P₁, P₂, step₁, step₂, AnnotatedRuns.Firing.ofPlain (comm i, first),
    AnnotatedRuns.Firing.ofPlain (comm j, second),
    communications_independent represented firstValid secondValid apart other fresh,
    ⟨(AnnotatedRuns.Firing.valid_ofPlain_iff action label (comm i, first) C).mpr firstValid, meaning₁,
      represented₁⟩,
    ⟨(AnnotatedRuns.Firing.valid_ofPlain_iff action label (comm j, second) C).mpr secondValid, meaning₂,
      represented₂⟩⟩

/-! ## Controls: four rows on two names -/

namespace Controls

/-- The name `@0`. -/
def nameA : Pattern := .apply "NQuote" [zeroPattern]

/-- The name `@(@0!(0))`. -/
def nameB : Pattern := .apply "NQuote" [output nameA zeroPattern]

theorem receiveA_prime : IsPrime (input nameA zeroPattern) := by
  refine ⟨(rhoClosedTermWellSorted_process_iff _).mpr ⟨.input (.quote .unit) .unit, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [input, nameA, zeroPattern, IsCanonical, IsCanonicalList]
  · simp [input]
  · intro elements
    simp [input]

theorem sendA_prime : IsPrime (output nameA zeroPattern) := by
  refine ⟨(rhoClosedTermWellSorted_process_iff _).mpr ⟨.output (.quote .unit) .unit, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [output, nameA, zeroPattern, IsCanonical, IsCanonicalList]
  · simp [output]
  · intro elements
    simp [output]

theorem receiveB_prime : IsPrime (input nameB zeroPattern) := by
  refine ⟨(rhoClosedTermWellSorted_process_iff _).mpr
    ⟨.input (.quote (.output (.quote .unit) .unit)) .unit, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [input, output, nameA, nameB, zeroPattern, IsCanonical, IsCanonicalList]
  · simp [input]
  · intro elements
    simp [input]

theorem sendB_prime : IsPrime (output nameB zeroPattern) := by
  refine ⟨(rhoClosedTermWellSorted_process_iff _).mpr
    ⟨.output (.quote (.output (.quote .unit) .unit)) .unit, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · simp [output, nameA, nameB, zeroPattern, IsCanonical, IsCanonicalList]
  · simp [output]
  · intro elements
    simp [output]

/-- The two names are not equivalent: their canonical forms differ. -/
theorem names_differ : canonicalize nameA ≠ canonicalize nameB := by
  rw [channel_canonical receiveA_prime, channel_canonical receiveB_prime]
  decide

def receiveA : Occ := (0, .lit (input nameA zeroPattern))
def sendA : Occ := (1, .lit (output nameA zeroPattern))
def receiveB : Occ := (2, .lit (input nameB zeroPattern))
def sendB : Occ := (3, .lit (output nameB zeroPattern))
def madeA : Occ := (4, .react (unknown 0 .body) (unknown 0 .payload))
def madeB : Occ := (5, .react (unknown 1 .body) (unknown 1 .payload))

/-- The store of four rows: a receive and a send on each of the two names. -/
def fourRows : Store := ⟨[], {receiveA, sendA, receiveB, sendB}⟩

/-- The canonical bag of the four primes. -/
def fourBag : Bag :=
  ⟨{input nameA zeroPattern} + ({output nameA zeroPattern} +
      ({input nameB zeroPattern} + {output nameB zeroPattern})), by
    intro pattern member
    simp only [Multiset.mem_add, Multiset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact receiveA_prime
    · exact sendA_prime
    · exact receiveB_prime
    · exact sendB_prime⟩

/-- The process `@0?.0 | @0!(0) | @(@0!(0))?.0 | @(@0!(0))!(0)`, through its canonical bag. -/
def fourProcess : RhoProcess := toProcess fourBag

/-- What a row of the four means: its literal. -/
def meaning (o : Occ) : Pattern := (label o).eval fun _ => zeroPattern

/-- **The four rows represent the process.** -/
theorem fourRows_represents : RepresentsBy fourRows fourProcess meaning := by
  refine ⟨⟨fun _ => zeroPattern, holds_nil _⟩, ?_, ?_, ?_⟩
  · intro g _ o member
    simp only [fourRows, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  · intro o member
    simp only [fourRows, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact isPrime_row receiveA_prime
    · exact isPrime_row sendA_prime
    · exact isPrime_row receiveB_prime
    · exact isPrime_row sendB_prime
  · have distinct₁ : receiveA ∉ ({sendA, receiveB, sendB} : Finset Occ) := by
      simp [receiveA, sendA, receiveB, sendB]
    have distinct₂ : sendA ∉ ({receiveB, sendB} : Finset Occ) := by
      simp [sendA, receiveB, sendB]
    have distinct₃ : receiveB ∉ ({sendB} : Finset Occ) := by
      simp [receiveB, sendB]
    have counted : ∑ o ∈ ({receiveA, sendA, receiveB, sendB} : Finset Occ), primes (meaning o) = fourBag.1 := by
      rw [Finset.sum_insert distinct₁, Finset.sum_insert distinct₂, Finset.sum_insert distinct₃,
        Finset.sum_singleton]
      show primes (input nameA zeroPattern) + (primes (output nameA zeroPattern) +
        (primes (input nameB zeroPattern) + primes (output nameB zeroPattern))) = fourBag.1
      rw [primes_of_isPrime receiveA_prime, primes_of_isPrime sendA_prime, primes_of_isPrime receiveB_prime,
        primes_of_isPrime sendB_prime]
      rfl
    exact counted.trans (congrArg Subtype.val (fromProcess_toProcess fourBag)).symm

/-- A communication between a receive row and a send row on one name, both present, with a made identity new to
the store, is admitted at a store without knowledge. -/
theorem comm_valid {present : Finset Occ} {index m₁ m₂ m₃ : Nat} {name : Pattern}
    (receivePresent : (m₁, Tm.lit (input name zeroPattern)) ∈ present)
    (sendPresent : (m₂, Tm.lit (output name zeroPattern)) ∈ present)
    (madeFresh : (m₃, Tm.react (unknown index .body) (unknown index .payload)) ∉ present) :
    (⟨[(m₁, .lit (input name zeroPattern)), (m₂, .lit (output name zeroPattern))], [],
        [(m₃, .react (unknown index .body) (unknown index .payload))]⟩ : Selection Occ).Valid action label
      (comm index) ⟨[], present⟩ where
  take_distinct := List.nodup_cons.mpr ⟨by simp [input, output], List.nodup_singleton _⟩
  output_distinct := List.nodup_singleton _
  take_length := rfl
  read_length := rfl
  outputs := rfl
  occurrences := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro o member
      rcases List.mem_cons.mp (List.mem_toFinset.mp member) with rfl | rest
      · exact receivePresent
      · rcases List.mem_cons.mp rest with rfl | none
        · exact sendPresent
        · exact absurd none List.not_mem_nil
    · intro o member
      exact absurd (List.mem_toFinset.mp member) List.not_mem_nil
    · exact Finset.disjoint_left.mpr fun o _ kept => absurd (List.mem_toFinset.mp kept) List.not_mem_nil
    · refine Finset.disjoint_left.mpr fun o member inPresent => madeFresh ?_
      have same : o = (m₃, Tm.react (unknown index .body) (unknown index .payload)) :=
        List.mem_singleton.mp (List.mem_toFinset.mp member)
      exact same ▸ inPresent
    · intro query member
      exact absurd member List.not_mem_nil
  consistent := (consistent_iff _).mpr ⟨fun u => if u.port = .channel then name else zeroPattern,
    holds_problem.mpr ⟨holds_nil _, (holds_take_iff _ index _ _).mpr ⟨rfl, rfl⟩, holds_nil _, holds_nil _⟩⟩
  checks := fun _ inside => absurd inside List.not_mem_nil

/-- The communication on `@0`. -/
def commA : ConditionalSchedule.Firing Tm Occ := (comm 0, ⟨[receiveA, sendA], [], [madeA]⟩)

/-- The communication on `@(@0!(0))`. -/
def commB : ConditionalSchedule.Firing Tm Occ := (comm 1, ⟨[receiveB, sendB], [], [madeB]⟩)

/-- The communication on `@0` again, opened at the other instance: it takes the rows `commA` takes. -/
def commAgain : ConditionalSchedule.Firing Tm Occ := (comm 1, ⟨[receiveA, sendA], [], [madeB]⟩)

theorem commA_valid : commA.2.Valid action label commA.1 fourRows :=
  comm_valid (present := {receiveA, sendA, receiveB, sendB}) (index := 0) (m₁ := 0) (m₂ := 1) (m₃ := 4)
    (name := nameA) (by simp [receiveA]) (by simp [sendA]) (by simp [receiveA, sendA, receiveB, sendB])

theorem commB_valid : commB.2.Valid action label commB.1 fourRows :=
  comm_valid (present := {receiveA, sendA, receiveB, sendB}) (index := 1) (m₁ := 2) (m₂ := 3) (m₃ := 5)
    (name := nameB) (by simp [receiveB]) (by simp [sendB]) (by simp [receiveA, sendA, receiveB, sendB])

theorem commAgain_valid : commAgain.2.Valid action label commAgain.1 fourRows :=
  comm_valid (present := {receiveA, sendA, receiveB, sendB}) (index := 1) (m₁ := 0) (m₂ := 1) (m₃ := 5)
    (name := nameA) (by simp [receiveA]) (by simp [sendA]) (by simp [receiveA, sendA, receiveB, sendB])

theorem takes_apart : ∀ o ∈ commA.2.taken, o ∉ commB.2.taken := by
  simp [commA, commB, receiveA, sendA, receiveB, sendB]

theorem instance_fresh : 1 ∉ mentioned fourRows := by
  simp [mentioned, fourRows, storeIndices, label, IndexedOccurrences.label, Tm.indices, receiveA, sendA,
    receiveB, sendB]

/-- **Two communications on two names are independent.** At the store of four rows both are admitted, each is
admitted after the other, and the two orders reach one class of stores. -/
theorem two_communications_independent :
    (firstOrderTransport action label).Independent fourRows (AnnotatedRuns.Firing.ofPlain commA)
      (AnnotatedRuns.Firing.ofPlain commB) :=
  communications_independent fourRows_represents commA_valid commB_valid takes_apart (by decide) instance_fresh

/-- **The interchange of the two reductions is preserved**: the two communications complete two reductions of the
process by independent firings. -/
theorem two_reductions_interchange :
    ∃ P₁ P₂ : RhoProcess, rhoLanguageDefGSLT.Step fourProcess P₁ ∧ rhoLanguageDefGSLT.Step fourProcess P₂ ∧
      PreservesInterchange (AnnotatedRuns.firstOrder action label).toStep
        (fun (Q : RhoProcess) (D : Store) => Represents D Q) (firstOrderTransport action label) P₁ P₂ fourRows :=
  nativeRho_preservesInterchange fourRows_represents commA_valid commB_valid takes_apart (by decide)
    instance_fresh

/-- **Control: two communications that take the same rows are not independent**, although both are admitted and
they are opened at different instances. -/
theorem same_rows_not_independent :
    commA.2.Valid action label commA.1 fourRows ∧ commAgain.2.Valid action label commAgain.1 fourRows ∧
      ¬ (firstOrderTransport action label).Independent fourRows (AnnotatedRuns.Firing.ofPlain commA)
        (AnnotatedRuns.Firing.ofPlain commAgain) :=
  ⟨commA_valid, commAgain_valid,
    not_independent_of_common_take (AnnotatedRuns.firstOrder action label).toStep
      (firstOrderTransport action label) (o := receiveA)
      (show receiveA ∈ [receiveA, sendA] from List.mem_cons.mpr (.inl rfl))
      (show receiveA ∈ [receiveA, sendA] from List.mem_cons.mpr (.inl rfl))⟩

/-- **The two reductions are completed in either order**: each communication is admitted after the other. -/
theorem two_reductions_in_either_order :
    ∃ P₁ P₂ : RhoProcess, rhoLanguageDefGSLT.Step fourProcess P₁ ∧ rhoLanguageDefGSLT.Step fourProcess P₂ ∧
      CompletesInEitherOrder (AnnotatedRuns.firstOrder action label).toStep
        (fun (Q : RhoProcess) (D : Store) => Represents D Q) P₁ P₂ fourRows := by
  obtain ⟨P₁, P₂, step₁, step₂, preserves⟩ := two_reductions_interchange
  exact ⟨P₁, P₂, step₁, step₂, completesInEitherOrder_of_preservesInterchange _ _ _ preserves⟩

/-- **A reduct of the process is one firing away** from the four rows. -/
theorem reduction_in_one_firing :
    ∃ P' : RhoProcess, rhoLanguageDefGSLT.Step fourProcess P' ∧
      ¬ CostsAtLeast (source := rhoLanguageDefGSLT) (target := nativeSystem)
        (fun (Q : RhoProcess) (D : Store) => Represents D Q) P' fourRows 2 :=
  communication_costs_one fourRows_represents commA_valid

theorem fourRows_heated : Heated fourRows meaning := by
  intro o member
  simp only [fourRows, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact receiveA_prime
  · exact sendA_prime
  · exact receiveB_prime
  · exact sendB_prime

/-- **The four rows hold no residue.** -/
theorem fourRows_holds_no_residue :
    ¬ HoldsResidue (fun (Q : RhoProcess) (D : Store) => Represents D Q) ProperPart fourProcess fourRows :=
  heated_holds_no_residue fourRows_represents fourRows_heated

/-- The null process. -/
def nullProcess : RhoProcess := ⟨zeroPattern, (rhoClosedTermWellSorted_process_iff _).mpr ⟨.unit, rfl⟩⟩

/-- **Control: a null row is residue, and clearing fires on it.** The one-row store of the null process represents
it, and so does the store without the row; an administrative firing is admitted at the one-row store. -/
theorem null_row_is_residue :
    HoldsResidue (fun (Q : RhoProcess) (D : Store) => Represents D Q) ProperPart nullProcess
        (initialStore nullProcess) ∧
      ∃ C', Administers (initialStore nullProcess) C' := by
  refine ⟨⟨⟨[], ∅⟩, ⟨rfl, ?_⟩, fun _ => zeroPattern, ⟨fun _ => zeroPattern, holds_nil _⟩, ?_, ?_, ?_⟩, ?_⟩
  · show (∅ : Finset Occ) ⊂ {(0, Tm.lit (canonicalize nullProcess.1))}
    exact Finset.empty_ssubset.mpr (Finset.singleton_nonempty _)
  · intro g _ o member
    exact absurd member (Finset.notMem_empty o)
  · intro o member
    exact absurd member (Finset.notMem_empty o)
  · show inventory ∅ _ = (fromProcess nullProcess).1
    unfold inventory
    rw [Finset.sum_empty]
    exact primes_zero.symm.trans (primes_process nullProcess)
  · exact clear_exists (initial_represents nullProcess) (o := (0, Tm.lit (canonicalize nullProcess.1)))
      (Finset.mem_singleton_self _) rfl

end Controls

#print axioms nativeRho_uniform
#print axioms nativeRho_parallelIsUnion
#print axioms nativeRho_absorbsEquations
#print axioms communication_footprint
#print axioms communication_footprint_card
#print axioms communication_leaves_one_fewer
#print axioms one_row_never_communicates
#print axioms communication_costs_one
#print axioms heated_holds_no_residue
#print axioms independent_of_noninterference
#print axioms communications_independent
#print axioms nativeRho_preservesInterchange
#print axioms Controls.fourRows_represents
#print axioms Controls.names_differ
#print axioms Controls.two_communications_independent
#print axioms Controls.two_reductions_interchange
#print axioms Controls.same_rows_not_independent
#print axioms Controls.two_reductions_in_either_order
#print axioms Controls.reduction_in_one_firing
#print axioms Controls.fourRows_holds_no_residue
#print axioms Controls.null_row_is_residue

end Mettapedia.GSLT.Compilation.Hosting.NativePlacement
