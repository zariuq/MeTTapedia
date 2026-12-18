module

public import Mettapedia.GSLT.Compilation.Correctness.MemberSites
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedCompilation

/-!
# Collection evidence at an authored firing

The input contains the actual written members. A proof may list them
in any order justified by the collection's declaration. Replay checks
that justification and the exact addressed rule sequence together.
The comparison of representatives is on binding structure, while the
firing itself receives each displayed term unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.LanguageDef.ModuleSource (ApplicationPolicy)
open ContextualReduction (Judgment)
open AuthoredCompilation

structure Visit where
  context : DerivedContexts.OneHoleContext
  kind : CollType
  written : List Pattern
  observed : List Pattern

namespace Visit

def focus (v : Visit) := v.context.fill (carrier v.kind v.observed)

def input (v : Visit) := v.context.fill (carrier v.kind v.written)

def comparison (v : Visit) (terms : List Pattern) :=
  v.context.fill (carrier v.kind terms).eraseBinderMetadata

variable (v : Visit) (env : Engine.RelationEnv) (j : Judgment) (w : Witness) (t : Pattern)

def replay (d : Declaration) (data : List (ModuleReplay.Offer d.installation.receiver))
    (level : Nat) : Bool :=
  (admitted d.language v.kind v.written v.observed).run level &&
    replayAt env j v.focus w t d data level

/-- Both the local grammar witness and the whole typed derivation
are eventually seen at the same finite level. -/
theorem eventual (d : Declaration) (data : List (ModuleReplay.Offer d.installation.receiver)) :
    (∃ i, ∀ b ≥ i, v.replay env j w t d data b) ↔
      (SourceCollections d.language (carrier v.kind v.written).eraseBinderMetadata ∧
        View v.kind v.written v.observed) ∧
      AuthoredFormation.Observed env j.free j.ambient j.input j.output v.focus w t d.installation data := by
  constructor
  · rintro ⟨i,found⟩
    obtain ⟨ok,yes⟩ := Bool.and_eq_true_iff.mp (found i le_rfl)
    exact ⟨(admitted ..).sound i ok,ModuleReplay.verifySource_sound _ _ _ _ _ _ _ _ _ _ yes⟩
  · rintro ⟨license,tr,held,rfl⟩
    obtain ⟨i,site⟩ := (admitted ..).complete license
    obtain ⟨k,typed⟩ := ModuleReplay.verifySource_complete d.installation.receiver env j.free j.ambient
      j.input j.output v.focus w t d.source tr held
    exact ⟨max i k,fun b h => Bool.and_eq_true_iff.mpr ⟨site b (le_trans (le_max_left ..) h),
      typed b (le_trans (le_max_right ..) h)⟩⟩

variable {grammar : String} {files : ModuleGrammar.Files String} {pick : ApplicationPolicy}
  {choices : Proposals} {p : DeclaredImage}

/-- The chosen order realizes the collection equations in context and
specifies the exact operands for the compiled call and the public step. -/
theorem checked (issued : Compiled env grammar files pick choices p)
    (select : Nat → Bool) {data : List (ModuleReplay.Offer p.entry.installation.receiver)}
    {n : Nat} (accepted : v.replay env j w t p.entry data n) :
    Equivalent env p.entry.language (v.comparison v.written) (v.comparison v.observed) ∧
      ScopedContexts.fires .presentation select p.program v.focus w t ∧
      StepValid env p.entry.language v.focus w t ∧
      HasType p.entry.language j.free j.ambient v.focus j.input ∧
      HasType p.entry.language j.free j.ambient t j.output := by
  obtain ⟨good,replayed⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨fires,valid,_,types⟩ := checked_step _ _ _ _ _ j v.focus w t p issued select replayed
  exact ⟨contextual _ env v.context good,fires,valid,types⟩

/-- If no display normalization is needed at this occurrence, the
input itself is a step modulo the declared equations. -/
theorem modulo (issued : Compiled env grammar files pick choices p)
    {data : List (ModuleReplay.Offer p.entry.installation.receiver)}
    {n : Nat} (accepted : v.replay env j w t p.entry data n)
    (before : (carrier v.kind v.written).hasCanonicalBinderMetadata)
    (after : (carrier v.kind v.observed).hasCanonicalBinderMetadata) :
    StepModulo env p.entry.language v.input t := by
  obtain ⟨same,_,step,_⟩ := v.checked env j w t issued (fun _ => true) accepted
  simp only [comparison,Pattern.eraseBinderMetadata_eq_self_of_canonical before,
    Pattern.eraseBinderMetadata_eq_self_of_canonical after] at same
  exact ⟨v.focus,t,same,stepWith_equational_of_presentation _ ⟨w,step⟩,
    (equivalentSetoid env p.entry.language).iseqv.refl _⟩

end Visit

end Mettapedia.GSLT.Compilation.Correctness.MemberPresentations

#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.Visit.eventual
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.Visit.checked
#print axioms Mettapedia.GSLT.Compilation.Correctness.MemberPresentations.Visit.modulo
