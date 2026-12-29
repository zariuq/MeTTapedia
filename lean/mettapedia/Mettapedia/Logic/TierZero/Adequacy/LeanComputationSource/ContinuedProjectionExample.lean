module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedProjection

/-!
# A finite article exercising a stored projection

The base contains all four supported families and roles and tests
choice before publishing it. The extension records an implication
computed by the backward projection. Both natural elimination
policies admit it. Ordinals two and above are always rejected.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open SelectedSpine (Host)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed)

variable {U : Nat} {large : Bool}

open FieldDefinition (entry typeAt)
open NaturalEntailment (backward)
open NatLitArith (litE)
open PrintedNames (used)

namespace ProjectionExample

def base : List Command :=
  [.publish (.standard .equivalence),.publish (.standard .existence),.ask .choice (by decide),
   .publish (.standard .choice),.publish (.standard .natural)]

def name : Name := `projectedImplication
def names := name :: vocabulary base
abbrev Letters := FiniteIndex.Alphabet names
abbrev slot := FiniteIndex.symbol names name
abbrev keys := FiniteIndex.keysAt names
abbrev index := FiniteIndex.index names

theorem included : published base ⊆ fourTopics := List.Subset.refl _

theorem available : ¬ exportedNames base name := by
  change name ∉ fourTopics.flatMap exports
  exact (List.nodup_cons.mp (nodup_of_namesNodupB
    (ns := name :: fourTopics.flatMap exports) (by decide +kernel))).1

theorem unreserved : isQuotFamily name = false := by
  have clear := (List.nodup_cons.mp (nodup_of_namesNodupB
    (ns := [name,quotName,quotMkName,quotLiftName,quotIndName]) (by decide +kernel))).1
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at clear
  apply Bool.eq_false_iff.mpr
  intro hit
  apply clear
  simpa only [isQuotFamily,Bool.or_eq_true,beq_iff_eq,or_assoc] using hit

theorem comparison (large : Bool) (U number ordinal : Nat) :
    let prefixArticle := article keys large base
    let extended := (finalTheory large base).append [entry name U number 1]
    ∃ positive negative,
      used negative = used positive ∧
      (∀ C : GuardedPremises.Interpretation (Names Letters),
        Presented C .open (prefixArticle ++ [.publish slot positive]) ∧
          ¬ Presented C .open (prefixArticle ++ [.publish slot negative])) ∧
      Printed (Active (finalTheory large base))
        ((directory keys large base index).book.scope (Places.fin _) U)
        (entry name U number (ordinal+2)) negative ∧
      ∀ V (ls : List VLevel), (∀ l ∈ ls, l.WF V) → ls.length = U → ∀ F : Host Letters,
        Comparison F ((slot,positive)::after [] prefixArticle) extended V
          ((directory keys large base index).book.scope (Places.fin _) V) (context Letters V)
          (.const name ls) ((backward (litE number)).instL ls) ((typeAt number).instL ls) := by
  obtain ⟨assigned,locations⟩ := FiniteIndex.addresses base [name] large
  obtain ⟨positive,negative,_,bad,same,_,both,query⟩ :=
    projection_publication (Places.fin _) assigned included rfl List.mem_cons_self
      (.tail _ (.tail _ (.tail _ List.mem_cons_self))) (locations name List.mem_cons_self available)
      available unreserved U number (k := ordinal+2) (by omega)
  exact ⟨positive,negative,same,fun C => ⟨(both C).1,(both C).2 []⟩,bad,query⟩

end ProjectionExample

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
