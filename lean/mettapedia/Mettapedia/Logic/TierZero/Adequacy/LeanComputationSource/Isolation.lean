module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
import all Init.Data.Repr

/-!
# Questions decided inside a fragment of the logic

A definition gives the whole logic a judgment. A local specification of
its answers extends to the whole definition once every introduction has
been accounted for. The outside sources of information are explicit:
the equality laws, the issued declarations, and the hypotheses of the
current question. The hypotheses can also be under native binders.

Conversely every introduction really present in the fragment is available
in any closed interpretation of the logic. This direction needs no
restriction on the additional facts in the interpretation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Isolation

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children lift_nothing)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open LogicRange
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {p : Nat → Bool} {rs : List InferenceCode} {V : Type}
  {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (X : Places V) (M : Places B.Names)

/-- Only the judgments selected by the fragment need a nontrivial meaning. -/
structure Meaning (p : Nat → Bool) (rs : List InferenceCode) where
  accepts : Tree → Prop
  external : ∀ c : (claims H).Site, p (numbers.judgment (.inr c)) = false
  outside : ∀ {t i}, statedBy t = some i → p i = false → accepts t
  respects : ∀ c ∈ rs, c.Keeps fun q => (∀ h ∈ q.hypotheses, accepts h) → accepts q.conclusion

def observes (m : Meaning p rs) (s : SequentCode) : Prop :=
  (∀ h ∈ s.hypotheses, m.accepts h) → m.accepts s.conclusion

set_option smartUnfolding false

def apart (p : Nat → Bool) (j : J B Γ) : Prop := p (numbers.judgment j.head.index) = false

theorem Meaning.closed (m : Meaning p rs) (full : Exhausts p rs) :
    (pageOf logicText).Closed B fun q => observes m (codeSequent X M numbers (allProved q)) :=
  full.closed (P := observes m) X M m.external (fun _ _ h mem all => all h mem)
    (fun _ _ tag h _ => m.outside tag h) m.respects

theorem Meaning.other (m : Meaning p rs) {j : J B Γ} (h : apart p j) :
    m.accepts (codeJudgment numbers X M (plain j)) :=
  m.outside (statedBy_code numbers X M (plain j)) h

theorem Meaning.extra (m : Meaning p rs) {A : ClosedJudgment Judged B → Prop}
    (issued : ∀ j, A j → apart p j) : ∀ ps q, (EqualityLaw ⊔ Lines A) ps q → apart p q.conclusion := by
  rintro ps q (law | ⟨_, line⟩)
  · cases law <;> exact m.external _
  · exact issued _ line

theorem Meaning.necessary [DecidableEq V] (m : Meaning p rs) (full : Exhausts p rs)
    {C : GuardedPremises.Interpretation B} {A : ClosedJudgment Judged B → Prop}
    (issued : ∀ j, A j → apart p j) {hs : Facts Judged B Γ} (localFacts : ∀ j ∈ hs, apart p j)
    {j : J B Γ} (derived : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, j⟩) :
    m.accepts (codeJudgment numbers X M (plain j)) := by
  refine derived (fun q => observes m (codeSequent X M numbers (allProved q))) ?_ ?_ ?_
  · exact (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
      (((pageOf logicText).closed_logic B C _).mpr (m.closed X M full))
  · intro ps q rule _ _
    exact m.other X M (m.extra issued ps q rule)
  · intro t mem
    obtain ⟨_, b, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, c, rfl⟩ := List.mem_map.mp b
    exact m.other X M (localFacts j c)

theorem available {D : Query Judged B → Prop} (d : (pageOf logicText).Closed B D)
    {r : InferenceCode} (site : ∃ s : Site logicText, codeOfReading s.reading = r) :
    r.KeptBy numbers X M (Recorded D) := by
  obtain ⟨s, rfl⟩ := site
  exact (kept_iff (codeOfSite logicFormers s)).mpr fun σ θ hs premises =>
    ((pageOf logicText).closed_recorded.mpr d).rule s σ θ hs premises fun _ none => (List.not_mem_nil none).elim

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Isolation
