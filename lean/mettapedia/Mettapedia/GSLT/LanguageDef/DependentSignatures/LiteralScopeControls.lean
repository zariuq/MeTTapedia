module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.SourceRootSearch
public import Mettapedia.GSLT.Compilation.BlackBoxHosting
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.GroundProgramScope
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.NativePrimitiveRecursion
import all Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps

/-! # One finite ground pool cannot cover all authored AddZero instances

Every natural numeral gives a well-typed redex. The variable in the
authored left side is observable in that redex, so its different numeral
values yield infinitely many distinct source states.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.LiteralScopeControls

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open CorpusSteps.Append (addZero inventory)
open FormationSensitive (Judgment Typing)
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep (Encoding)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions
open private checked from Mettapedia.GSLT.LanguageDef.DependentSignatures.CorpusSteps

abbrev number (n : Nat) : Tower.Tm 0 := NativePrimitiveRecursion.numeral n
def assignment (n : Nat) : Sub Tower.Head addZero.arity 0 := fun _ => number n
def input (n : Nat) : Tower.Tm 0 := subst (assignment n) addZero.left

theorem number_typed (n : Nat) : Typing Programs.rules (.nil : Tower.Ctx 0) (number n) natTm := by
  induction n with
  | zero =>
    exact (checked (Γ := .nil) (term := (zeroTm : Tower.Tm 0)) (type := natTm) (by decide +kernel)).typing
  | succ n ih =>
    have fn := (checked (Γ := .nil) (term := (.const succName : Tower.Tm 0))
      (type := .pi natTm natTm) (by decide +kernel)).typing
    exact Typing.appElim fn ih

theorem input_injective : Function.Injective input := by
  intro n k same
  have eq := Matching.unique_assignment addZero.left (by decide +kernel) same
  exact NativePrimitiveRecursion.numeral_injective (congrFun eq (0 : Fin 1))

theorem enabled (n : Nat) :
    InstanceAt Programs.rules {r | r ∈ inventory} .nil natTm (input n) (number n) := by
  refine ⟨addZero,(show addZero ∈ inventory from List.Mem.head _),assignment n,?_,rfl,rfl,.refl _⟩
  intro i
  obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
  exact number_typed n

theorem ground_pool_misses_enabled {Cert : Type}
    (E : Encoding (Tower.Tm 0)) (check : Cert → Option (Tower.Tm 0 × Tower.Tm 0)) (pool : List Cert) :
    ∃ n, InstanceAt Programs.rules {r | r ∈ inventory} .nil natTm (input n) (number n) ∧
      ∀ B : Executable.Builtins, Executable.successors B (GroundProgram.emit E check pool) (E.store (input n)) = [] := by
  obtain ⟨n,missing⟩ := GroundProgram.misses_input E check pool input input_injective
  exact ⟨n,enabled n,missing⟩

/-- The one-sided example is a well-typed schema at Nat. -/
theorem choice_qualified : SourceRootSearch.OneSided.choose.Qualified Programs.rules :=
  ⟨checked (by decide +kernel), checked (by decide +kernel), .refl _⟩

abbrev choose := SourceRootSearch.OneSided.choose

def choices := fiber Programs.rules ∅ {choose} (.nil : Tower.Ctx 0) natTm

def numeralObject (n : Nat) : choices.Term := ⟨number n, ⟨.nil,number_typed n⟩⟩

theorem choice_step (n : Nat) : choices.Step (numeralObject 0) (numeralObject n) := by
  refine ⟨_,_,.refl _,?_,.refl _⟩
  refine ⟨choose,Set.mem_singleton _,(fun _ => number n),?_,rfl,rfl,.refl _⟩
  intro i
  obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
  exact number_typed n

/-- Already at the one source zero, no list contains all these typed
successors. The finite-list, one-target-step hosting contract cannot realize
this GSLT. Bounded offered values and individual checked steps remain useful. -/
theorem no_single_round_listing :
    ¬Mettapedia.GSLT.Compilation.BlackBoxHosting.BlackBoxHosted choices := by
  classical
  intro hosted
  obtain ⟨next,enumerates⟩ := ((Mettapedia.GSLT.Compilation.BlackBoxHosting.blackBoxHosted_iff choices).mp hosted).2
  have injective : Function.Injective numeralObject :=
    fun _ _ same => NativePrimitiveRecursion.numeral_injective (congrArg Subtype.val same)
  apply Set.infinite_range_of_injective injective
  apply (next (numeralObject 0)).toFinset.finite_toSet.subset
  exact Set.range_subset_iff.mpr fun n => List.mem_toFinset.mpr ((enumerates _ _).mpr (choice_step n))

end Mettapedia.GSLT.LanguageDef.DependentSignatures.LiteralScopeControls
