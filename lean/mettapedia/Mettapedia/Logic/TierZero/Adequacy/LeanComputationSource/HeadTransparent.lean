module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadExpansion

/-!
# Conservativity of transparent declarations

The old equations and their types use only old names. At the new
constant, the action specializes the actual checked body. Distinct
but equivalent level vectors need not instantiate it to literally
the same term, so the argument uses conversion of instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace HeadAction

open LeanDeclarations.Revised (Admits constant_iff)
open NameCoverage (Active)
open ProjectionUniverses (Stable)
open TypeGeneration (Generation)

variable {t : Theory} {p : AxiomPolicy} {ci : ConstInfo} {v : Expr}

theorem visible_body (single : Revision.Single p t ci) (body : ci.hideProof.deltaValue? = some v) :
    v.LevelWF ci.hideProof.uvars ∧ Revision.Derives t ci.hideProof.uvars .safe [] v v ci.hideProof.type := by
  cases single with
  | definition _ _ _ scope _ typed => cases body; exact ⟨scope,typed⟩
  | assumption | proof | opaqueValue => cases body

theorem Reduction.transparent (history : Revision.History p t) (pinned : p.allowUnsafe = false)
    (stable : Stable t) (numbers : t.visible.lookup natName = some natInductInfo → NumericImport.Installed t)
    (step : Admits p t (.constant ci)) (body : ci.hideProof.deltaValue? = some v) :
    Reduction (t.append [ci]) t (expand ci.name v) := by
  have valid := history.valid
  obtain ⟨free,_,single⟩ := constant_iff.mp step
  obtain ⟨more,next⟩ := step.step.preserves valid
  obtain ⟨scope,typed⟩ := visible_body single body
  have op := expansion ci.name (valid.stored typed).1
  have names := NameCoverage.safe history pinned
  have before := (typed.forget (fun _ => valid.hidden)).namesIn names trivial
  have fixed {x : Expr} (seen : x.NamesIn (Active t)) := fixed_instance valid free op seen
  have ok := Generation.of_history history stable (.of_history pinned history)
  refine ⟨⟨⟨valid.revision,valid.revision,?_,fun _ h => h,fun _ h => h,?_⟩,op,valid.hidden,
    ?_,?_,?_⟩,.growth valid.revision more next.hidden,?_,?_⟩
  · intro n item hit kind
    have old := record_before valid single hit kind
    exact ⟨old,fixed_term valid free op (names.constant old (safe_record history pinned old kind)).2,
      untouched v (used valid free old)⟩
  · intro header
    exact fixed_literal valid free v (numbers (record_before valid single header .family))
  · intro U n item ls ms hit legal dom wf wf' size eq
    rcases PrintedNames.original valid hit with ⟨rfl,rfl⟩ | prior
    · rw [expanded,expanded,fixed before.2.2]
      exact ok.instances (P := Active t) .initial eq wf' (stable.specialize valid.revision wf typed)
    · rw [untouched v (used valid free prior),untouched v (used valid free prior),
        fixed (names.constant prior legal).2]
      exact .constDF prior legal dom wf wf' size eq
  · intro U n item x ls hit legal seen dom val wf size
    rcases PrintedNames.original valid hit with ⟨rfl,rfl⟩ | prior
    · have eq := Option.some.inj (seen.symm.trans body)
      subst x
      rw [expanded,fixed before.1,fixed before.2.2]
      exact stable.specialize valid.revision wf typed
    · rw [untouched v (used valid free prior),fixed (names.value prior legal seen),
        fixed (names.constant prior legal).2]
      exact .delta prior legal seen dom val wf size
  · intro U df ls law legal left right ty wf size
    have old := previous valid law
    obtain ⟨l,r,a⟩ := names.equation old legal
    rw [fixed l,fixed r,fixed a]
    exact .extra old legal left right ty wf size
  · intro U n item ls hit legal dom wf size
    rcases PrintedNames.original valid hit with ⟨rfl,rfl⟩ | prior
    · rw [expanded]
      exact .delta (posted valid ci) legal body dom scope wf size
    · rw [untouched v (used valid free prior)]
      exact .constDF hit legal dom wf wf size (ReferenceConversion.reflexive _)
  · intro n missing
    obtain ⟨old,ne⟩ := absent missing
    exact ⟨old,untouched v ne⟩

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
