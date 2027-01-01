module

public import Mettapedia.GSLT.Compilation.RestrictionQuotientSearch

/-! # Exact representative search for CCS and π reactions modulo structural equations

The carrier is the object-process region of the generated native logic.
Its own static equivalence and visible reduction define the GSLT. Finite
CCS explores the standard form directly. π enumerates the presentations
of its replicated form before taking communications. A unit of search
depth counts one such reaction.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.Regions

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (StepValid)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.ProcessCalculi
open LanguageDef RepresentativeSearch

abbrev Terms (domain : Pattern → Bool) := {p : Pattern // domain p = true}

/-- Restrict the existing structural equivalence and native visible step
to the admitted object terms. An observation can select a rule or a
context through its existing native label. -/
abbrev region (L : LanguageDef.Source) (reading : LanguageReading) (domain : Pattern → Bool)
    (states : ∀ {p}, domain p = true → IsState p) (label : StepLabel) : GSLT where
  Term := Terms domain
  equations := ⟨fun p q => ObjectEquivalent RelationEnv.empty L reading p.1 q.1,
    ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h k => .trans _ _ _ h k⟩⟩
  rewrites p q := (referenceStructure RelationEnv.empty L reading).step p.1 label q.1
  rewrites_resp_left := by
    rintro s s' t equal ⟨_, ht, r, c, w, placed, hr, ok, hc, after, permitted⟩
    exact ⟨t, ⟨states s'.2, ht, r, c, w, Placed.of_equivalent (.symm _ _ equal) placed, hr, ok, hc, after, permitted⟩,
      .refl _⟩
  rewrites_resp_right := by
    rintro s t t' ⟨hs, _, r, c, w, placed, hr, ok, hc, after, permitted⟩ equal
    exact ⟨hs, states t'.2, r, c, w, placed, hr, ok, hc, .trans _ _ _ after equal, permitted⟩

variable {L : LanguageDef.Source} {reading : LanguageReading} {domain : Pattern → Bool}
    {states : ∀ {p}, domain p = true → IsState p} {label : StepLabel} {nf : Pattern → Pattern}

def sectionOf (forms : Canonical RelationEnv.empty L nf domain reading) :
    ComputableSetoidSection (Terms domain) (region L reading domain states label).equations where
  normalize p := ⟨nf p.1, forms.admitted_canon p.2⟩
  equivalent p := .symm _ _ (forms.equivalent p.2)
  complete {s _t} equal := Subtype.ext (forms.same s.2 equal)

def successorsFrom (D : Pattern → Bool) (targets : Pattern → List Pattern) (s : Terms D) : List (Terms D) :=
  (targets s.1).filterMap fun t => if h : D t = true then some ⟨t,h⟩ else none

theorem mem_successorsFrom (targets : Pattern → List Pattern) (s t : Terms domain) :
    t ∈ successorsFrom domain targets s ↔ t.1 ∈ targets s.1 := by
  simp only [successorsFrom, List.mem_filterMap]
  constructor
  · rintro ⟨v, inside, eq⟩
    split at eq
    · cases eq; exact inside
    · cases eq
  · exact fun member => ⟨t.1, member, dite_eq_left t.2⟩

/-- A certified finite enumerator endows representative search with
class coverage at its stated native label. -/
theorem coversOf (forms : Canonical RelationEnv.empty L nf domain reading) (targets : Pattern → List Pattern)
    (preserves : ∀ {s t : Pattern}, domain s = true →
      (referenceStructure RelationEnv.empty L reading).step s label t → domain t = true)
    (sound : ∀ {s t}, domain s = true → t ∈ targets s →
      (referenceStructure RelationEnv.empty L reading).step s label t)
    (complete : ∀ {s t}, domain s = true → (referenceStructure RelationEnv.empty L reading).step s label t →
      ∃ u ∈ targets s, ObjectEquivalent RelationEnv.empty L reading t u) :
    CoversClasses (S := region L reading domain states label) (sectionOf forms) (successorsFrom domain targets) where
  sound s t found := sound s.2 ((mem_successorsFrom targets s t).mp found)
  covers s t move := by
    obtain ⟨u, found, eq⟩ := complete s.2 move
    let r : Terms domain := ⟨u, preserves s.2 (sound s.2 found)⟩
    exact ⟨r, (mem_successorsFrom targets s r).mpr found, Subtype.ext (forms.same t.2 eq).symm⟩

/-- The equations are the specified static reading; the middle step is a
literal reaction of the authored module. -/
theorem module_step_iff (moduleL : LanguageDef.Source)
    (forms : Canonical RelationEnv.empty L nf domain reading)
    (agrees : ∀ r c, domain r = true →
      ((∃ w, RuleValid RelationEnv.empty L reading.rules r w c) ↔ Step base moduleL r c))
    (s t : Terms domain) :
    (region L reading domain states .any).Step s t ↔
      ∃ r c, ObjectEquivalent RelationEnv.empty L reading s.1 r ∧ IsState r ∧
        Step base moduleL r c ∧ IsState c ∧ ObjectEquivalent RelationEnv.empty L reading c t.1 := by
  constructor
  · rintro ⟨_, _, r, c, w, placed, hr, ok, hc, after, _⟩
    exact ⟨r, c, placed, hr, (agrees r c (forms.invariant s.2 placed)).mp ⟨w,ok⟩, hc, after⟩
  · rintro ⟨r, c, placed, hr, step, hc, after⟩
    obtain ⟨w, ok⟩ := (agrees r c (forms.invariant s.2 placed)).mpr step
    exact ⟨states s.2, states t.2, r, c, w, placed, hr, ok, hc, after, rfl⟩

namespace CCS
open Mettapedia.Languages.ProcessCalculi.CCS (ccsCalc)

abbrev system := region ccsCalc CCSForms.reading CCSForms.domain CCSPartners.isState_of_process .any
abbrev section_ : ComputableSetoidSection system.Term system.equations := sectionOf CCSForms.canonical
def listed (s : Pattern) := CCSPartners.rawSuccessors (CCSForms.canon s)
abbrev next := successorsFrom CCSForms.domain listed

theorem covers : CoversClasses (S := system) section_ next := by
  apply coversOf CCSForms.canonical listed CCSPartners.reduces_process CCSPartners.reduces_of_listed
  intro s t hs move
  obtain ⟨u, member, _, eq⟩ := CCSPartners.reduces_canonical hs move
  exact ⟨u, member, eq⟩

local instance : DecidableEq system.Term := inferInstanceAs (DecidableEq (Terms CCSForms.domain))

theorem exact_depth (n : Nat) (s t : system.Term) :
    t ∈ atDepth (S := system) section_ next .canonical n (section_.normalize s) ↔
      ∃ u, TierLattice.StepsIn system n s u ∧ section_.normalize u = t :=
  mem_atDepth_canonical section_ next covers n s t

theorem authored (s t : system.Term) :
    system.Step s t ↔ ∃ r c, ObjectEquivalent RelationEnv.empty ccsCalc CCSForms.reading s.1 r ∧ IsState r ∧
      Step base Corpus.ccs r c ∧ IsState c ∧ ObjectEquivalent RelationEnv.empty ccsCalc CCSForms.reading c t.1 :=
  module_step_iff (L := ccsCalc) (reading := CCSForms.reading) (states := CCSPartners.isState_of_process)
    Corpus.ccs CCSForms.canonical (fun r c good => (CCSForms.reference_iff_raw good).trans (FiniteCCS.authored_reaction r c).symm) s t

end CCS

namespace Pi
open PiCalculus.PiCalcInstance (piCalc)

abbrev system := region piCalc PiPrenexForms.reading PiPrenexForms.domain PiPartners.isState_of_process .any
abbrev section_ : ComputableSetoidSection system.Term system.equations := sectionOf PiPrenexForms.canonical
abbrev next := successorsFrom PiPrenexForms.domain PiPartners.listed

theorem covers : CoversClasses (S := system) section_ next := by
  apply coversOf PiPrenexForms.canonical PiPartners.listed PiPartners.reduces_process PiPartners.reduces_of_listed
  intro s t hs move
  obtain ⟨u, member, _, eq⟩ := PiPartners.reduces_listed hs move
  exact ⟨u, member, eq⟩

local instance : DecidableEq system.Term := inferInstanceAs (DecidableEq (Terms PiPrenexForms.domain))

theorem exact_depth (n : Nat) (s t : system.Term) :
    t ∈ atDepth (S := system) section_ next .canonical n (section_.normalize s) ↔
      ∃ u, TierLattice.StepsIn system n s u ∧ section_.normalize u = t :=
  mem_atDepth_canonical section_ next covers n s t

theorem authored (s t : system.Term) :
    system.Step s t ↔ ∃ r c, ObjectEquivalent RelationEnv.empty piCalc PiPrenexForms.reading s.1 r ∧ IsState r ∧
      Step base Corpus.pi r c ∧ IsState c ∧ ObjectEquivalent RelationEnv.empty piCalc PiPrenexForms.reading c t.1 :=
  module_step_iff (L := piCalc) (reading := PiPrenexForms.reading) (states := PiPartners.isState_of_process)
    Corpus.pi PiPrenexForms.canonical (fun r c good => (PiPrenexForms.step_iff_raw good).trans
    (RestrictionQuotientSearch.Pi.authored_reaction r c).symm) s t

end Pi
end Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.Regions
