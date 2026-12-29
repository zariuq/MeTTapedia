module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentFamilies
public import Mettapedia.Languages.Lean.Spec.Versions.HistoryControls
public import Mettapedia.Languages.Lean.Spec.FamilyBasis

/-!
# Equality without large elimination before installing quotients

The small declaration changes only the large-elimination flag
and regenerates the recursor from that policy. It keeps the
equality type and reflexivity constructor required for quotients.
The original large-elimination declaration remains distinct.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Layout (Request)
open Revision.Controls (eqNew)
open LeanDeclarations.Revised (Admits)
open IndependentFamilies (Sequence)

namespace SmallEquality

open Revision.HistoryControls (admitted)
open QuotientAdmission (SafeEqDecl)

def flags : Features := ⟨false,false,true,false,false⟩

def request : Request :=
  ⟨eqDecl,false,some [flags],Revision.Layout.data eqDecl false,
    [(Recursors.declared flags).record eqDecl false 0]⟩

abbrev signature := admitted request
abbrev quotient := Revision.addQuotient signature

theorem same_data : request.base = eqNew.base := rfl
theorem different_policy : (request.explicit.map (List.map Features.large)) = some [false] ∧
    (eqNew.explicit.map (List.map Features.large)) = some [true] := ⟨rfl,rfl⟩

theorem inactive : request.computations = [] := Request.no_small (by rfl) (by rfl)

theorem layout : Request.Matches .v438 request :=
  ⟨rfl,flags,[],rfl,Features.decideBlock_iff.mp (by decide +kernel),rfl⟩

theorem original_family : Revision.Family .standard .empty eqNew := by
  have checked := Revision.HistoryControls.equality
  simp only [Revision.HistoryControls.initial,Revision.Core.checkBlock,Bool.and_eq_true] at checked
  exact Revision.Core.family_sound (eqL := []) (fun _ m => nomatch m) checked.1

theorem basis : FamilyBasis.Basis .standard .empty request := by
  have previous := original_family
  refine ⟨layout,FamilyBasis.inherited layout rfl,by nofun,fun _ _ => rfl,
    previous.distinct,?_,previous.formed,previous.laid⟩
  intro ci member
  have used : ci.name ∈ eqNew.records.map ConstInfo.name :=
    show ci.name ∈ request.records.map ConstInfo.name from List.mem_map_of_mem member
  obtain ⟨_,hit,same⟩ := List.mem_map.mp used
  rw [← same]
  exact previous.reserved _ hit

theorem equality : Admits .standard .empty (.family request) :=
  LeanDeclarations.Revised.family_iff.mpr ((FamilyBasis.exact_criterion Theory.init).mp basis)

theorem history : Revision.History .standard signature := .step .empty equality.step

theorem stored (ci : ConstInfo) (member : ci ∈ request.records) :
    signature.env.lookup ci.name = some ci :=
  equality.lookup_iff.mpr (.inl ⟨member,rfl⟩)

theorem installed : SafeEqDecl signature.env := by
  refine ⟨2,1,0,[eqName],eqReflName,false,false,?_,
    .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false,?_,Nat.zero_lt_one,rfl⟩
  · exact stored (Block.typeInfo eqDecl false (eqDecl.types.head (by decide))) List.mem_cons_self
  · exact stored _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem free : ∀ ci ∈ signature.revision.quotientConstants, signature.env.lookup ci.name = none := by
  intro ci member
  have separate : (request.records.map ConstInfo.name ++
      signature.revision.quotientConstants.map ConstInfo.name).Nodup :=
    nodup_of_namesNodupB (by decide +kernel)
  have no : ci.name ∉ request.records.map ConstInfo.name :=
    fun h => (List.nodup_append.mp separate).2.2 _ h _ (List.mem_map_of_mem member) rfl
  change (request.records.foldl Env.extend Env.empty).lookup ci.name = none
  rw [Env.lookup_foldl_extend_of_not_mem no]
  rfl

theorem install : Admits .standard signature .quotient ∧
    quotient.revision.Installed quotient.env ∧ quotient.equations quotEqn := by
  obtain ⟨ready,h,_,law,_,_,computes⟩ :=
    QuotientAdmission.quotient_step_v438 history.valid installed rfl free
  exact ⟨LeanDeclarations.Revised.quotient_iff.mpr ⟨ready,law⟩,h,computes⟩

theorem declarations : Sequence .standard .empty [.family request,.quotient] :=
  .next equality (.next install.1 .empty)

theorem quotient_history : Revision.History .standard quotient :=
  .step history install.1.step

theorem only_quotient (df : Equation) : quotient.equations df ↔ df = quotEqn := by
  refine ⟨?_,by rintro rfl; exact install.2.2⟩
  rintro ⟨o,seen,_⟩
  rcases seen with earlier | ⟨_,member⟩
  · exact (Revision.HistoryControls.no_computation inactive
      ⟨df,o,earlier,history.valid.active earlier⟩).elim
  exact List.mem_singleton.mp member

end SmallEquality
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
