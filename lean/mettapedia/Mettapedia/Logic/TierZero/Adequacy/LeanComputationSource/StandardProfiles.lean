module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CanonicalFamilies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerReception

/-!
# Internal syntax of the standard public families

The parameters and retained field domains of equality, equivalence,
existence and both natural number declarations use only local binders.
The recursive natural argument is resolved by its owner position.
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
open Revision (Theory Grows)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open CallerLevels (Registered Receives)
open ThreeFamilies (Symbol)
open Revision.Controls (eqNew natSmall dataRecord propOnly)
open Revision.HistoryControls (largeNat)
open CanonicalGroupReplay (iffNew nonemptyNew)
open CallerLevels (Internal InternalFamily UsesField UsesConstructor)
open Revision.CanonicalRecursion (display)

namespace CallerLevels

set_option smartUnfolding true in
theorem Internal.excludes {e : Expr} (simple : Internal e) (hidden : List _root_.Lean.Name) :
    e.mentions hidden = false := by
  induction simple <;> simp_all only [Expr.mentions,Bool.false_or]

theorem InternalFamily.external {d : InductDecl} (simple : InternalFamily d)
    (direct : DisplayedRecursor.Canonical d) (hidden : List _root_.Lean.Name) :
    DisplayBlock.External hidden d := by
  have supported := simple.constructors
  rw [DisplayedRecursor.fixed direct] at supported
  refine ⟨fun _ h => (simple.parameters _ h).excludes hidden,
    fun _ h => (simple.formers _ h).excludes hidden,?_,?_⟩
  · intro p present f mem
    have read := (supported _ present).1 f mem
    unfold UsesField at read
    unfold FieldViews.External
    cases how : f.kind with
    | nonrecursive => rw [how] at read; exact Internal.excludes read hidden
    | recursive =>
      rw [how] at read
      exact ⟨fun _ m => Internal.excludes (read.1 _ m) hidden,fun _ m => Internal.excludes (read.2 _ m) hidden⟩
  · exact fun _ h _ m => Internal.excludes ((supported _ h).2 _ m) hidden

end CallerLevels

namespace CanonicalFamilies

noncomputable section

def Group.features : Group → Features
  | .equality => ThreeFamilies.equalityFlags
  | .iff => dataRecord
  | .existence => propOnly
  | .large => {Revision.HistoryControls.plain with large := true}
  | .small => Revision.HistoryControls.plain

theorem Group.direct (g : Group) : MemberReferences.Direct g.request.d := by
  refine ⟨by cases g <;> rfl,?_,?_⟩
  · intro ty mem
    cases g <;> obtain rfl := List.mem_singleton.mp mem <;> rfl
  · intro p mem
    cases g with
    | equality | iff | existence =>
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl,rfl,rfl,rfl⟩
    | large | small =>
      rcases List.mem_cons.mp mem with rfl | m
      · exact ⟨rfl,rfl,rfl,rfl⟩
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨rfl,rfl,rfl,rfl⟩

theorem numbers : InternalFamily natDecl where
  plain := rfl
  parameters := fun _ h => nomatch h
  formers := by
    intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    exact .sort _
  constructors := by
    rw [show display natDecl = natDecl from rfl]
    intro p mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨by nofun,by nofun⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨List.forall_mem_singleton.mpr ⟨by nofun,by nofun⟩,by nofun⟩

theorem Group.internal (g : Group) : InternalFamily g.request.d := by
  cases g with
  | equality =>
    refine ⟨rfl,List.forall_mem_cons.mpr ⟨.sort _,List.forall_mem_singleton.mpr (.bvar _)⟩,?_,?_⟩
    · intro ty mem
      obtain rfl := List.mem_singleton.mp mem
      exact .forallE (.bvar _) (.sort _)
    · intro p mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨by nofun,List.forall_mem_singleton.mpr (Internal.bvar _)⟩
  | iff =>
    refine ⟨rfl,List.forall_mem_cons.mpr ⟨.sort _,List.forall_mem_singleton.mpr (.sort _)⟩,?_,?_⟩
    · intro ty mem
      obtain rfl := List.mem_singleton.mp mem
      exact .sort _
    · intro p mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨List.forall_mem_cons.mpr ⟨Internal.forallE (.bvar _) (.bvar _),
        List.forall_mem_singleton.mpr (Internal.forallE (.bvar _) (.bvar _))⟩,by nofun⟩
  | existence =>
    refine ⟨rfl,List.forall_mem_singleton.mpr (.sort _),?_,?_⟩
    · intro ty mem
      obtain rfl := List.mem_singleton.mp mem
      exact .sort _
    · intro p mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨List.forall_mem_singleton.mpr (Internal.bvar _),by nofun⟩
  | large | small => exact numbers

theorem Group.release (g : Group) :
    RecursorDeployment.Extension .standard g.request .v438 (FamilyControls.current g.request)
      (Revision.addFamily .empty g.request) :=
  .revised Theory.init ((FamilyAdmission.admissible Theory.init).mp (g.reference .standard))

end
end CanonicalFamilies
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
