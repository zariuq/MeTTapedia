module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFamilies
public import Mettapedia.Languages.Lean.Spec.JudgmentSupport

/-!
# Name support through the stages of a family declaration

The declared type formers use only earlier names. The constructor
and auxiliary rows may use the type formers. Only the recursor types
have the constructors at their disposal. This order gives support
for all generated public types without presupposing support for the
signature about to be published.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Family HeaderStage)
open Revision.Layout (Request data)
open Block (typeInfos)
open _root_.Lean (Name DefinitionSafety)

namespace NameCoverage

variable {P : Name → Prop} {p : AxiomPolicy} {t : Theory} {s : DefinitionSafety}
    {r : Request} {cs : List ConstInfo} {c : ConstInfo}

theorem append (valid : t.Valid) (prior : NameSources P t.visible t.equations s)
    (visible : ∀ c ∈ cs, c.hideProof = c)
    (fresh : ∀ c ∈ cs, P c.name ∧ c.type.NamesIn P ∧ c.deltaValue? = none) :
    NameSources P (t.append cs).visible (t.append cs).equations s := by
  constructor
  · intro n ci hit allowed
    rw [FamilyAssignment.same_view t cs visible] at hit
    rcases Env.lookup_foldl_extend hit with ⟨mem,rfl⟩ | old
    · exact ⟨(fresh ci mem).1,(fresh ci mem).2.1⟩
    exact prior.constant old allowed
  · intro n ci v hit allowed body
    rw [FamilyAssignment.same_view t cs visible] at hit
    rcases Env.lookup_foldl_extend hit with ⟨mem,_⟩ | old
    · rw [(fresh ci mem).2.2] at body
      cases body
    exact prior.value old allowed body
  · rintro df ⟨o,seen,_⟩ allowed
    exact prior.equation ⟨o,seen,valid.active seen⟩ allowed

variable (valid : t.Valid) (block : Family p t r)
    (prior : NameSources P t.visible t.equations r.safety)
include valid block prior

theorem declared (member : c ∈ typeInfos r.d r.isUnsafe) : c.type.NamesIn P := by
  obtain ⟨head,seen,rfl⟩ := List.mem_map.mp member
  have formed := block.formed
  change Nested.Staged _ _ _ _ r.isUnsafe at formed
  have ty := (formed.declared head seen).2.2.2
  rw [InductDecl.container_of_take seen] at ty
  obtain ⟨l,h⟩ := ty
  change Revision.Derives t _ _ [] _ _ _ at h
  exact ((h.forget (fun _ => valid.hidden)).namesIn prior trivial).1

variable (issued : ∀ c ∈ r.records, P c.name)
include issued

theorem at_headers :
    let stage := t.append (typeInfos r.d r.isUnsafe)
    NameSources P stage.visible stage.equations r.safety := by
  have member := (HeaderStage.subset block.shape).subset
  apply append valid prior
  · exact fun ci hit => (TypeFormation.public_flags block.shape (member hit)).1
  intro ci hit
  exact ⟨issued ci (member hit),declared valid block prior hit,
    (TypeFormation.public_flags block.shape (member hit)).2.2.2⟩

theorem base (member : c ∈ r.base) : c.type.NamesIn P := by
  have stage := HeaderStage.ofCurrent block valid
  rw [block.shape.1] at member
  obtain ⟨_,proof⟩ := TypeFormation.header_type stage member
  exact ((proof.forget (fun _ => stage.closed)).namesIn (at_headers valid block prior issued) trivial).1

theorem at_constructors :
    NameSources P (t.append r.base).visible (t.append r.base).equations r.safety := by
  have member : r.base ⊆ r.records := List.subset_append_left _ _
  apply append valid prior
  · exact fun ci hit => (TypeFormation.public_flags block.shape (member hit)).1
  intro ci hit
  exact ⟨issued ci (member hit),base valid block prior issued hit,
    (TypeFormation.public_flags block.shape (member hit)).2.2.2⟩

theorem family (member : c ∈ r.records) : c.type.NamesIn P := by
  rcases List.mem_append.mp member with dataRow | recursor
  · exact base valid block prior issued dataRow
  have sub : r.base.Sublist r.records := List.sublist_append_left _ _
  have stage := ConstructorStage.current valid.hidden valid.active block.shape.1
    (fun ci m => block.fresh ci (sub.subset m))
    (block.distinct.sublist (sub.map ConstInfo.name)) block.formed
  obtain ⟨_,proof⟩ := (block.recursors _ recursor).2
  exact ((proof.forget (fun _ => stage.closed)).namesIn
    (at_constructors valid block prior issued) trivial).1

end NameCoverage
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
