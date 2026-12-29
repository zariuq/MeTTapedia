module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleOutcome

/-!
# Two legal orders and their boundary cases

The second article asks for choice before and after publishing it,
and tests quotient soundness immediately after the installation.
The questions leave the lists of declarations unchanged. Reversing
a dependency or repeating a publication violates the order test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision.Core (result)
open MixedArticleAgreement (publications)
open LeanDeclarations.Revised (collect)
open SelectedSpine (Host)
open Execution (Checks)

namespace CanonicalSchedule

noncomputable section

def index : Item → Fin 8
  | .equality => 0
  | .equivalence => 1
  | .existence => 2
  | .quotient => 3
  | .propositions => 4
  | .classes => 5
  | .choice => 6
  | .natural => 7

theorem separate : Function.Injective index := by
  intro i j
  cases i <;> cases j <;> decide

def sequential := catalogue.map Command.publish

def interleaved : List Command :=
  [.publish .natural, .publish .existence, .ask .choice (by decide), .publish .equality,
   .publish .quotient, .ask .classes (by decide), .publish .classes, .publish .choice,
   .ask .choice (by decide), .publish .equivalence, .ask .propositions (by decide),
   .publish .propositions]

theorem orders : ordered [] sequential = true ∧ ordered [] interleaved = true := by decide

theorem rearranged : (published sequential).Perm (published interleaved) := by decide

theorem equal_publications (large : Bool) (F G : Host (Fin 8)) :
    Checks F .open [] (article index large sequential) ∧ Checks G .open [] (article index large interleaved) ∧
    result .empty (publications (actions large sequential)) =
      result .empty (publications (actions large interleaved)) ∧
    ∀ l, PublicationPermutation.Same (collect .empty l (publications (actions large sequential)))
      (collect .empty l (publications (actions large interleaved))) :=
  same_outcome (Places.fin 8) separate large F G orders.1 orders.2 rearranged

theorem missing_equality (large : Bool) (F : Host (Fin 8)) :
    ¬ Checks F .open [] (article index large [.publish .quotient,.publish .equality]) := by
  rw [criterion (Places.fin 8) separate]
  decide

theorem missing_quotient (large : Bool) (F : Host (Fin 8)) :
    ¬ Checks F .open [] (article index large [.publish .equality,.ask .classes (by decide)]) := by
  rw [criterion (Places.fin 8) separate]
  decide

theorem missing_existence (large : Bool) (F : Host (Fin 8)) :
    ¬ Checks F .open [] (article index large [.publish .equality,.ask .choice (by decide)]) := by
  rw [criterion (Places.fin 8) separate]
  decide

theorem duplicate (large : Bool) (F : Host (Fin 8)) :
    ¬ Checks F .open [] (article index large
      [.publish .existence,.publish .choice,.publish .choice]) := by
  rw [criterion (Places.fin 8) separate]
  decide

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
