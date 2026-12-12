module

public import Mettapedia.GSLT.Compilation.Uniform.ApartChannelsControls
public import Mettapedia.GSLT.Compilation.Hosting.DemandRunCollapse

/-!
# The demand run of the ρ-calculus, measured on three processes

The corpus ρ-calculus passes the compiler's checks (`TypedEquationsProcessCalculi.rho_compiledGSLT`), so the run of
its clauses is its sorted GSLT at the processes. The measures of `DemandRunCollapse` are read here on processes of
that presentation, with the compiler's own output.

* **Two communications on two names** (`two_communications_never_interchange`). `{@0?.0, @0!(0), @n?.0, @n!(0)}`, for
  the name `n = @(@0?.0)`, communicates on `@0` and on `n`. In the sorted GSLT the two steps form a square: after
  either, the other is still a step, and both orders reach `{0, 0}`. The run has the four moves. At every state at
  the row of the process, of two firings that complete the two moves, the second is not admitted after the first: the
  hosting completes them in no order, and preserves their interchange in no transport
  (`two_communications_in_no_transport`).
* **A receive and a send on one name** (`exchange_not_union`). The row of `{@0?.0, @0!(0)}` reaches the row of
  `{0}`. The row of `@0?.0` does not, and the row of `@0!(0)` does not: every process equal to either takes no
  sorted step (`receiveFree_no_sortedStepAt` for the send). So the image of the composition is related to the union of
  the images of its parts by no relation that respects reaching the row of `{0}`.
* **An equation step costs a move** (`equation_step_costs_a_move`). `{@(*@0)?.0, @0!(0)}` and `{@0?.0, @0!(0)}` are
  equal by `QuoteDrop`. No store is at the rows of both, so the hosting does not absorb the equation, and from the
  image of the first a store at the row of the second costs at least eight firings.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Hosting.DemandRunRho

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises rewriteAt mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Transport)
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (X E SState)
open RuleSyntax.Machines (exists_reads)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (Moves AtRow current runRules bagSystem)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow placeRow_inj)
open TypedEquations (ObjectMove)
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort)
open TypedCorrespondenceProcessCalculi (rho_valid rho_choice rho_typesRedexesAt nameZero exchange)
open TypedEquationsProcessCalculi (rho_compiledGSLT zeroProcess receiveZero sendApart communicated droppedExchange
  channel_step droppedObject exchangeObject exchange_sortedStep)
open ApartChannelsControls (receives receivesList apart equivalent_invariant apart_no_sortedStepAt
  matchBag_element_within matchRel_channel rho_rules)
open Mettapedia.GSLT.Corpus (rho)
open DemandRun

/-- The relations the compiled clauses of ρ ask: none is given. -/
abbrev relations := premiseRelations RelationEnv.empty rho

/-! ## The processes -/

/-- `@0!(0)`, a send on `@0`. -/
def sendZero : Pattern := .apply "POutput" [nameZero, zeroProcess]

/-- The name `@(@0?.0)`. -/
def otherName : Pattern := .apply "NQuote" [receiveZero]

/-- `@(@0?.0)?.0`, a receive on the other name. -/
def receiveOther : Pattern := .apply "PInput" [otherName, .lambda none zeroProcess]

/-- `{@0?.0, @0!(0), @n?.0, @n!(0)}`: a receive and a send on `@0`, and a receive and a send on `n = @(@0?.0)`. -/
def twoExchanges : Pattern := .collection .hashBag [receiveZero, sendZero, receiveOther, sendApart] none

/-- After the communication on `@0`. -/
def afterZero : Pattern := .collection .hashBag [zeroProcess, receiveOther, sendApart] none

/-- After the communication on the other name. -/
def afterOther : Pattern := .collection .hashBag [zeroProcess, receiveZero, sendZero] none

/-- After both communications. -/
def bothDone : Pattern := .collection .hashBag [zeroProcess, zeroProcess] none

def twoExchangesObject : ObjectTerm rho [] procSort :=
  ⟨twoExchanges, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def afterZeroObject : ObjectTerm rho [] procSort :=
  ⟨afterZero, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def afterOtherObject : ObjectTerm rho [] procSort :=
  ⟨afterOther, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def bothDoneObject : ObjectTerm rho [] procSort :=
  ⟨bothDone, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def receiveObject : ObjectTerm rho [] procSort :=
  ⟨receiveZero, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def sendObject : ObjectTerm rho [] procSort :=
  ⟨sendZero, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def communicatedObject : ObjectTerm rho [] procSort :=
  ⟨communicated, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- A step the engine computes at depth one from a process is a sorted step. -/
theorem sortedStep_of_rewriteAt {source target : Pattern}
    (object : OpenPatternWellSorted rho FreeTypeContext.empty [] procSort source)
    (computed : target ∈ rewriteAt (engineBasePremises RelationEnv.empty) rho 1 source) :
    SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort source target :=
  (rho_typesRedexesAt.step_iff_sortedStep rho_valid rho_choice
    (engineBasePremises_sorted (empty_rows rho _) (empty_builtinRows rho _)) nil_mem_collectionFreeContexts_empty
    object).mp ⟨1, mem_rewriteAt_iff_stepAt.mp computed⟩

/-! ## Two communications on two names -/

theorem twoExchanges_stepZero :
    SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort twoExchanges afterZero :=
  sortedStep_of_rewriteAt twoExchangesObject.2 (by decide +kernel)

theorem twoExchanges_stepOther :
    SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort twoExchanges afterOther :=
  sortedStep_of_rewriteAt twoExchangesObject.2 (by decide +kernel)

theorem afterZero_step :
    SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort afterZero bothDone :=
  sortedStep_of_rewriteAt afterZeroObject.2 (by decide +kernel)

theorem afterOther_step :
    SortedStep (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty [] procSort afterOther bothDone :=
  sortedStep_of_rewriteAt afterOtherObject.2 (by decide +kernel)

/-- The rows of processes with different numbers of receives are different. -/
theorem placeRow_ne {first second : Pattern} (different : receives first ≠ receives second) :
    placeRow [] procSort first ≠ placeRow [] procSort second :=
  fun same => different (congrArg receives (placeRow_inj same).2.2)

/-- **Two communications on two names form a square in the sorted GSLT, and the hosting completes them in no
order.** For the compiler's output on ρ: the two communications of `{@0?.0, @0!(0), @n?.0, @n!(0)}` are moves to
different processes, after either the other is still a move, and both orders reach `{0, 0}`; the run has the four
moves; a state at the row of the process exists; and at every state at that row, of two firings that complete the
two moves, the second is not admitted after the first. -/
theorem two_communications_never_interchange : ∃ program, clausesOf rho [] = .ok program ∧
    EquationRules.compile rho [] = .ok (runRules program moves) ∧
    (ObjectMove RelationEnv.empty rho [] procSort twoExchangesObject afterZeroObject ∧
      ObjectMove RelationEnv.empty rho [] procSort twoExchangesObject afterOtherObject ∧
      afterZero ≠ afterOther ∧
      ObjectMove RelationEnv.empty rho [] procSort afterZeroObject bothDoneObject ∧
      ObjectMove RelationEnv.empty rho [] procSort afterOtherObject bothDoneObject) ∧
    (Moves relations program moves (placeRow [] procSort twoExchanges) (placeRow [] procSort afterZero) ∧
      Moves relations program moves (placeRow [] procSort twoExchanges) (placeRow [] procSort afterOther) ∧
      Moves relations program moves (placeRow [] procSort afterZero) (placeRow [] procSort bothDone) ∧
      Moves relations program moves (placeRow [] procSort afterOther) (placeRow [] procSort bothDone)) ∧
    (∃ s : SState ℕ, AtRowState relations program (placeRow [] procSort twoExchanges) s) ∧
    ∀ {O : Type} [DecidableEq O] (s : SState O),
      AtRowState relations program (placeRow [] procSort twoExchanges) s →
        ¬ CompletesInEitherOrder (RuleSyntax.step X O E (runProgram relations program moves)).toStep
          (AtRowState relations program) (placeRow [] procSort afterZero) (placeRow [] procSort afterOther) s := by
  obtain ⟨program, computed, compiledIs, compiled⟩ := rho_compiledGSLT
  obtain ⟨move, -, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  have moded := (EquationRules.clausesOf_spec computed).2.2.2
  have zeroFirst : ObjectMove RelationEnv.empty rho [] procSort twoExchangesObject afterZeroObject :=
    .inl twoExchanges_stepZero
  have otherFirst : ObjectMove RelationEnv.empty rho [] procSort twoExchangesObject afterOtherObject :=
    .inl twoExchanges_stepOther
  have otherSecond : ObjectMove RelationEnv.empty rho [] procSort afterZeroObject bothDoneObject :=
    .inl afterZero_step
  have zeroSecond : ObjectMove RelationEnv.empty rho [] procSort afterOtherObject bothDoneObject :=
    .inl afterOther_step
  refine ⟨program, computed, compiledIs,
    ⟨zeroFirst, otherFirst, fun same => absurd (congrArg receives same) (by decide +kernel), otherSecond, zeroSecond⟩,
    ⟨(move twoExchangesObject _).mpr ⟨afterZeroObject, rfl, zeroFirst⟩,
      (move twoExchangesObject _).mpr ⟨afterOtherObject, rfl, otherFirst⟩,
      (move afterZeroObject _).mpr ⟨bothDoneObject, rfl, otherSecond⟩,
      (move afterOtherObject _).mpr ⟨bothDoneObject, rfl, zeroSecond⟩⟩, ?_, ?_⟩
  · obtain ⟨s, reads⟩ := exists_reads ({current (placeRow [] procSort twoExchanges)} : Multiset Expr)
    exact ⟨s, _, atRow_image _, reads⟩
  · intro O _ s at_
    exact demandRun_completes_no_two_moves moded at_ (placeRow_ne (by decide +kernel))
      (placeRow_ne (by decide +kernel))

/-- **In every transport, the hosting preserves the interchange of the two communications at no state.** -/
theorem two_communications_in_no_transport : ∃ program, clausesOf rho [] = .ok program ∧
    ∀ {O : Type} [DecidableEq O]
      (T : Transport (RuleSyntax.step X O E (runProgram relations program moves)).toStep) (s : SState O),
      AtRowState relations program (placeRow [] procSort twoExchanges) s →
        ¬ PreservesInterchange (RuleSyntax.step X O E (runProgram relations program moves)).toStep
          (AtRowState relations program) T (placeRow [] procSort afterZero) (placeRow [] procSort afterOther) s := by
  obtain ⟨program, computed, -, -, -, -, conflict⟩ := two_communications_never_interchange
  exact ⟨program, computed, fun T s at_ preserves =>
    conflict s at_ (completesInEitherOrder_of_preservesInterchange _ _ T preserves)⟩

/-! ## A receive and a send on one name -/

theorem receives_zero_of_mem : ∀ {elements : List Pattern}, receivesList elements = 0 →
    ∀ p ∈ elements, receives p = 0
  | [], _, _, inside => absurd inside List.not_mem_nil
  | first :: rest, zero, p, inside => by
      simp only [receivesList] at zero
      rcases List.mem_cons.mp inside with rfl | later
      · omega
      · exact receives_zero_of_mem (by omega) p later

/-- **A term without a receive takes no sorted step**: `Comm` asks a receive, and `ParCong` asks a step of a
component, which has no receive either. -/
theorem receiveFree_no_sortedStepAt : ∀ (fuel : Nat) {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern}, receives source = 0 →
      ¬ SortedStepAt (engineBasePremises RelationEnv.empty) rho FreeTypeContext.empty fuel bound type source target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ step; cases step
  | succ fuel inductionHypothesis =>
      intro bound type source target receiveFree step
      cases step with
      | rule member matched premises _typed _sortedBindings _spliced _applied =>
          rename_i rule _scope initial _final
          rw [matchPatternForRule_eq_syntactic] at matched
          have matchedRel := matchPattern_sound matched
          rcases rho_rules rule member with communication | ⟨congruence, premisesIs⟩
          · rw [communication] at matchedRel
            cases matchedRel with
            | collection _ bag =>
                obtain ⟨receive, receiveInside, receiveCaptures, receiveMatched, -⟩ :=
                  matchBag_element_within bag (List.mem_cons_self ..)
                obtain ⟨receiveChannel, _, rfl, -⟩ := matchRel_channel receiveMatched
                simp only [receives] at receiveFree
                have none := receives_zero_of_mem receiveFree _ receiveInside
                simp [receives] at none
          · rw [congruence] at matchedRel
            rw [premisesIs] at premises
            cases matchedRel with
            | collection _ bag =>
                obtain ⟨component, inside, captures, componentMatched, kept⟩ :=
                  matchBag_element_within bag (List.mem_cons_self ..)
                cases componentMatched
                have found : initial.find? (·.1 == "S") = some ("S", component) := kept _ _ (by simp)
                cases premises with
                | cons first _ =>
                    cases first with
                    | congruence inner _ _ =>
                        rw [show applyBindings initial (.fvar "S") = component by simp [applyBindings, found]]
                          at inner
                        simp only [receives] at receiveFree
                        exact inductionHypothesis (receives_zero_of_mem receiveFree _ inside) inner

/-- **A process no process equal to which takes a sorted step reaches, in the sorted GSLT, only itself.** -/
theorem stays_of_stuck {s : ObjectTerm rho [] procSort}
    (stuck : ∀ redex : ObjectTerm rho [] procSort,
      (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r s redex →
        ∀ (fuel : Nat) (target : Pattern), ¬ SortedStepAt (engineBasePremises RelationEnv.empty) rho
          FreeTypeContext.empty fuel [] procSort redex.1 target)
    {u : ObjectTerm rho [] procSort}
    (path : Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) rho [] procSort).Step s u) :
    u = s := by
  induction path with
  | refl => rfl
  | tail _ rewritten inductionHypothesis =>
      subst inductionHypothesis
      obtain ⟨redex, contractum, equivalent, ⟨fuel, sorted⟩, -⟩ := rewritten
      exact absurd sorted (stuck redex equivalent fuel _)

/-- **A receive and a send on one name: the image of their composition is not the union of their images.** For the
compiler's output on ρ: the row of `{@0?.0, @0!(0)}` reaches the row of `{0}` by moves, the row of `@0?.0` does not
and the row of `@0!(0)` does not; so no relation on stores that respects reaching the row of `{0}` relates the image
of the composition to the union of the images of its parts. Equality is such a relation. -/
theorem exchange_not_union : ∃ program, clausesOf rho [] = .ok program ∧
    EquationRules.compile rho [] = .ok (runRules program moves) ∧
    Relation.ReflTransGen (Moves relations program moves) (placeRow [] procSort exchange)
      (placeRow [] procSort communicated) ∧
    ¬ Relation.ReflTransGen (Moves relations program moves) (placeRow [] procSort receiveZero)
      (placeRow [] procSort communicated) ∧
    ¬ Relation.ReflTransGen (Moves relations program moves) (placeRow [] procSort sendZero)
      (placeRow [] procSort communicated) ∧
    ∀ same : Multiset Expr → Multiset Expr → Prop,
      (∀ first second, same first second →
        ((runCalculus relations program moves
            (fun bag => current (placeRow [] procSort communicated) ∈ bag) same).Succeeds first ↔
          (runCalculus relations program moves
            (fun bag => current (placeRow [] procSort communicated) ∈ bag) same).Succeeds second)) →
      ¬ same ({current (placeRow [] procSort exchange)} : Multiset Expr)
        ({current (placeRow [] procSort receiveZero)} + {current (placeRow [] procSort sendZero)}) := by
  obtain ⟨program, computed, compiledIs, compiled⟩ := rho_compiledGSLT
  obtain ⟨move, reach, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  have together : Relation.ReflTransGen (Moves relations program moves) (placeRow [] procSort exchange)
      (placeRow [] procSort communicated) :=
    .single ((move exchangeObject _).mpr ⟨communicatedObject, rfl, .inl exchange_sortedStep⟩)
  have receiveStuck : ∀ redex : ObjectTerm rho [] procSort,
      (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r receiveObject redex →
        ∀ (fuel : Nat) (target : Pattern), ¬ SortedStepAt (engineBasePremises RelationEnv.empty) rho
          FreeTypeContext.empty fuel [] procSort redex.1 target := fun redex equivalent fuel target =>
    apart_no_sortedStepAt fuel (by
      rw [← (equivalent_invariant equivalent).2]
      decide +kernel)
  have sendStuck : ∀ redex : ObjectTerm rho [] procSort,
      (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r sendObject redex →
        ∀ (fuel : Nat) (target : Pattern), ¬ SortedStepAt (engineBasePremises RelationEnv.empty) rho
          FreeTypeContext.empty fuel [] procSort redex.1 target := fun redex equivalent fuel target =>
    receiveFree_no_sortedStepAt fuel (by
      rw [← (equivalent_invariant equivalent).1]
      decide +kernel)
  have first : ¬ Relation.ReflTransGen (Moves relations program moves) (placeRow [] procSort receiveZero)
      (placeRow [] procSort communicated) := by
    intro reached
    obtain ⟨u, path, equivalent⟩ := (reach receiveObject communicatedObject).mp reached
    obtain rfl := stays_of_stuck receiveStuck path
    have counted : receives receiveZero = receives communicated := (equivalent_invariant equivalent).1
    revert counted
    decide +kernel
  have second : ¬ Relation.ReflTransGen (Moves relations program moves) (placeRow [] procSort sendZero)
      (placeRow [] procSort communicated) := by
    intro reached
    obtain ⟨u, path, equivalent⟩ := (reach sendObject communicatedObject).mp reached
    obtain rfl := stays_of_stuck sendStuck path
    have kept : apart sendZero = apart communicated := (equivalent_invariant equivalent).2
    revert kept
    decide +kernel
  exact ⟨program, computed, compiledIs, together, first, second, fun same respects =>
    image_not_union_of_interaction respects together first second⟩

/-! ## An equation step costs a move -/

/-- **An equation step costs a move.** For the compiler's output on ρ: `{@(*@0)?.0, @0!(0)}` and `{@0?.0, @0!(0)}`
are equal in the sorted GSLT, by `QuoteDrop` at the receive's channel; the hosting does not absorb the equations of
the processes; and from the image of the row of the first, a store at the row of the second costs at least eight
firings. -/
theorem equation_step_costs_a_move : ∃ program, clausesOf rho [] = .ok program ∧
    EquationRules.compile rho [] = .ok (runRules program moves) ∧
    (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r droppedObject exchangeObject ∧
    ¬ AbsorbsEquations
      (fun (term : ObjectTerm rho [] procSort) (bag : Multiset Expr) =>
        AtRow relations program (placeRow [] procSort term.1) bag)
      (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r ∧
    CostsAtLeast (source := equalityGSLT Expr (Moves relations program moves))
      (target := bagSystem relations (runRules program moves)) (AtRow relations program)
      (placeRow [] procSort exchange) ({current (placeRow [] procSort droppedExchange)} : Multiset Expr) 8 := by
  obtain ⟨program, computed, compiledIs, -⟩ := rho_compiledGSLT
  have equal : (objectEquations (engineBasePremises RelationEnv.empty) rho [] procSort).r droppedObject
      exchangeObject := Relation.EqvGen.rel _ _ channel_step
  have different : droppedExchange ≠ exchange := fun same => by
    have sized := congrArg sizeOf same
    revert sized
    decide +kernel
  refine ⟨program, computed, compiledIs, equal, ?_,
    move_costs_eight (compile_asksFirst computed) fun same => different (placeRow_inj same).2.2.symm⟩
  exact demandRun_absorbs_no_equation (fun term : ObjectTerm rho [] procSort => placeRow [] procSort term.1)
    (fun first second same => Subtype.ext (placeRow_inj same).2.2) _ equal
    (fun same => different (congrArg Subtype.val same))

#print axioms two_communications_never_interchange
#print axioms two_communications_in_no_transport
#print axioms receiveFree_no_sortedStepAt
#print axioms exchange_not_union
#print axioms equation_step_costs_a_move

end Mettapedia.GSLT.Compilation.Hosting.DemandRunRho
