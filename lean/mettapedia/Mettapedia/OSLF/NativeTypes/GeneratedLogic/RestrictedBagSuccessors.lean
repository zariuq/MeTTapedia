module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagPresentations

/-!
# Complete successor lists for arbitrary paths of restriction rules

The chosen presentation offers all active components in one bag.
A matched action keeps its rule index through canonicalization. Test the
support of its selected multiset to know which paths can expose it. The
criterion is exact before introducing a premise fuel. An incomplete
premise search returns no list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open ReferenceStep (Witness StepValid)
open Mettapedia.GSLT.Compilation.Correctness (ScopedSearch.steps ScopedSearch.completeAt
  ScopedSearch.steps_sound ScopedSearch.steps_complete)

def accepts (language : LanguageDef.Source) (b : Block) (l : StepLabel) (s : Pattern) (w : Witness) : Bool :=
  (inspect language s w).any fun q => q.check language b 0 l

variable {language : LanguageDef.Source} {b : Block} {carrier : GrammarRule}
    {env : RelationEnv} {s t : Pattern} {l : StepLabel} {fuel : ℕ}

namespace Profile

variable (profile : Profile language b carrier)
include profile

/-- A labelled step exists exactly when some match of the canonical
presentation reaches the requested target class and passes the support
test. Negative label judgments therefore range over every presentation. -/
theorem labelled_iff (ok : domain language b s = true) (direct : l.isContext = false) :
    (referenceStructure env language (reading b)).step s l t ↔
      IsState t ∧ ∃ w u, StepValid env language (prepared b s) w u ∧
        accepts language b l (prepared b s) w = true ∧ ObjectEquivalent env language (reading b) u t := by
  let _ := profile.toBlockLanguage
  obtain ⟨ready,initial⟩ := prepared_equivalent (env := env) ok
  constructor
  · rintro ⟨_,target,p,q,w,source,_,valid,_,equiv,admit⟩
    have before := (placed_iff direct).mp source
    have inside := (typedDomain.equivalent_iff before).mp ok
    have equal := (equivalent_iff ok inside).mp before
    obtain ⟨targetOK,u,w',seen,step,record,allowed,agree⟩ :=
      profile.simulated inside valid (StepLabel.admits_of_base direct admit)
    have shown : prepared b s = ScopedBags.view b.unit b.restrict (canon b p) := by
      rw [prepared,equal]
    rw [← shown] at step record
    obtain ⟨formed,obj,_⟩ := profile.realize (admitted.mp ready).1 (admitted.mp ready).2 step
    have uOK := admitted.mpr ⟨formed,obj⟩
    refine ⟨target,w',u,step,?_,ObjectEquivalent.equivalence.trans
      ((equivalent_iff uOK targetOK).mpr agree) equiv⟩
    exact by simp only [accepts,record,Option.any_some,(checked_iff (profile.seen_scoped ready step record)).mpr allowed]
  · rintro ⟨target,w,u,step,passed,after⟩
    simp only [accepts,Option.any_eq_true] at passed
    obtain ⟨q,record,allowed⟩ := passed
    have enabled := profile.relabel ready step record allowed
    have before := ObjectEquivalent.equivalence.symm initial
    have saturation := referenceStructure_saturated env language (reading b)
    exact saturation.stepTarget (Indistinct.of_states enabled.2.1 target after)
      (saturation.stepSource (Indistinct.of_states (state ready) (state ok) before) enabled)

omit profile in
def enabled (env : RelationEnv) (language : LanguageDef.Source) (b : Block) (fuel : ℕ) (l : StepLabel) (s : Pattern) :
    Option (List Pattern) :=
  let p := prepared b s
  if !l.isContext && domain language b s && ScopedSearch.completeAt env language fuel p then
    some (((ScopedSearch.steps env language fuel p).filter (fun h => accepts language b l p h.1)).map Prod.snd)
  else none

theorem enabled_iff {next : List Pattern} (listed : enabled env language b fuel l s = some next) :
    (referenceStructure env language (reading b)).step s l t ↔
      IsState t ∧ ∃ u ∈ next, ObjectEquivalent env language (reading b) u t := by
  simp only [enabled] at listed
  split at listed
  · rename_i checks
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at checks
    cases listed
    rw [profile.labelled_iff checks.1.2 checks.1.1]
    constructor
    · rintro ⟨target,w,u,valid,pass,equiv⟩
      exact ⟨target,u,List.mem_map.mpr ⟨(w,u),List.mem_filter.mpr
        ⟨ScopedSearch.steps_complete env language checks.2 valid,pass⟩,rfl⟩,equiv⟩
    · rintro ⟨target,u,mem,equiv⟩
      obtain ⟨⟨w,v⟩,hit,rfl⟩ := List.mem_map.mp mem
      obtain ⟨raw,pass⟩ := List.mem_filter.mp hit
      exact ⟨target,w,v,ScopedSearch.steps_sound env language raw,pass,equiv⟩
  · contradiction

/-- Search over each matching witness, retaining multiplicity inside
the state. Different witnesses of one endpoint can then be compacted. -/
def labelled (env : RelationEnv) (fuel : ℕ) : Successors env language (reading b) where
  list := enabled env language b fuel
  sound := by
    intro l s next listed t mem
    refine (profile.enabled_iff listed).mpr ⟨?_,t,mem,.refl _⟩
    simp only [enabled] at listed
    split at listed
    · rename_i checks
      let _ := profile.toBlockLanguage
      simp only [Bool.and_eq_true] at checks
      have ready := (prepared_equivalent (env := env) checks.1.2).1
      cases listed
      obtain ⟨⟨w,q⟩,hit,rfl⟩ := List.mem_map.mp mem
      have raw := ScopedSearch.steps_sound env language (List.mem_filter.mp hit).1
      obtain ⟨typed,obj,_⟩ := profile.realize (admitted.mp ready).1 (admitted.mp ready).2 raw
      exact state (admitted.mpr ⟨typed,obj⟩)
    · contradiction
  complete := fun h u step => ((profile.enabled_iff h).mp step).2

/-- One premise round per leading restriction and one for the action
suffice, independently of the size of the specified label. -/
theorem exhaustive (ok : domain language b s = true) (direct : l.isContext = false)
    (enough : ScopedBags.Fuel.layers (prepared b s) < fuel) :
    ∃ next, enabled env language b fuel l s = some next ∧
      ∀ t, (referenceStructure env language (reading b)).step s l t ↔
        IsState t ∧ ∃ u ∈ next, ObjectEquivalent env language (reading b) u t := by
  have ready := ScopedBags.Fuel.sufficient env profile.supported fuel enough
  have found : ∃ next, enabled env language b fuel l s = some next := by
    simp only [enabled,direct,ok,ready,Bool.not_false,Bool.and_self,↓reduceIte]
    exact ⟨_,rfl⟩
  obtain ⟨next,h⟩ := found
  exact ⟨next,h,fun _ => profile.enabled_iff h⟩

end Profile
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
