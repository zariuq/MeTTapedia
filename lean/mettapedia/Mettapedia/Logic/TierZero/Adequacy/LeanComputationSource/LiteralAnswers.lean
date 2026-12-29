module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralProtection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Page
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ObservedPrograms

/-!
# Projection chains in answers of the whole authored kernel

The protection property holds at the level of derivations. The
hypotheses and additional facts may supply arbitrary judgments other
than inhibition. Even allowing every side test and every choice of
rules cannot yield inhibition of a literal through its projections.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query)
open ParametricSource (objects relations)
open CodedDerivations FamilyFormation

namespace LiteralProtection

abbrev encoding := provedNumbers formers text.constructors text.judgments

variable {V : Type} [DecidableEq V] {B : Frame (objects text V)}
    {C : GuardedPremises.Interpretation B} {library : Query (relations text) B → Prop}
    {q : Query (relations text) B} {places : List Nat}
    (X : Places V) (M : Places B.Names)

theorem higher (n : Nat) : text.judgments.length + n ≠ blocked := by
  have bound : blocked < firstClaim := by decide +kernel
  rw [firstClaim_eq]
  omega

theorem protected_answer
    (facts : ∀ j, library j → numberOf formers j.conclusion ≠ blocked)
    (locals : ∀ j ∈ q.hypotheses, numberOf formers j ≠ blocked)
    (answer : Answers text C library q) :
    Safe (codeJudgment encoding X M (plain q.conclusion)) := by
  have closed : (pageOf text).proving.Closed B (fun s => Protected (codeSequent X M encoding s)) := by
    refine closed_of_keeps (codeOfSite formers) (fun _ _ h mem all => all h mem) ?_
    intro s
    exact preserved _ (text_coded.2 ▸
      List.mem_map_of_mem ((reading_mem (readings_found text_coded.1) s.reading).mpr ⟨s,rfl⟩))
  have derived : Protected (codeSequent X M encoding (allProved q)) := by
    refine mem_of_answered closed ?_ ?_ answer
    · intro Γ hs j _
      exact other (statedBy_code encoding X M _) (higher _)
    · rintro _ _ @⟨j,given,Δ,δ,hs⟩ _ _
      exact other (statedBy_code encoding X M _) (facts j given)
  refine derived ?_
  intro t mem
  obtain ⟨_,b,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,c,rfl⟩ := List.mem_map.mp b
  exact other (statedBy_code encoding X M _) (locals j c)

theorem excluded {x : Tree} (inside : ∀ i ∈ places, i < text.rules.length)
    (facts : ∀ j, library j → numberOf formers j.conclusion ≠ blocked)
    (locals : ∀ j ∈ q.hypotheses, numberOf formers j ≠ blocked)
    (subject : codeJudgment encoding X M (plain q.conclusion) = claim blocked x)
    (exposed : Exposed x) :
    ¬ Selection.Runs text C places (EqualityLaw ⊔ Told (library ⊔ Report text)) q := by
  intro selected
  have answer : Answers text C (library ⊔ Report text) q :=
    Selection.sound text_coded.1 inside (le_refl _) selected
  refine protected_answer X M ?_ locals answer x subject exposed
  rintro j (entry | side)
  · exact facts j entry
  cases side
  exact higher _

end LiteralProtection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
