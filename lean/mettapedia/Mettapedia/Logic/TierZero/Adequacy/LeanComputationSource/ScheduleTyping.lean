module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionCatalog
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleRecursor
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureScope

/-!
# Typing after an arbitrary legal order

The same test for earlier publications suffices for formation of
every inhabited type and for exposing both application spines.
This includes the structures and the quotient when present. The
instantiation theorem allows open universes to become zero. The
names usable in conversion are exactly those of the published items.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open MixedArticleAgreement (publications)
open Lean4Lean (VLevel)
open ReadbackTerms (Entered)
open TypedSpine (Spine)

namespace CanonicalSchedule

noncomputable section

theorem checked_item (large : Bool) (i : Item) :
    ProjectionUniverses.check (LeanDeclarations.Revised.records .empty (event large i)) = true := by
  cases i <;> try rfl
  cases large <;> rfl

theorem checked_schedule (large : Bool) (xs : List Command) :
    ProjectionUniverses.checked .empty (publications (actions large xs)) = true := by
  rw [posted,ProjectionUniverses.checked,List.all_eq_true]
  intro e mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact checked_item large i

theorem safe_item (large : Bool) (i : Item) {c : ConstInfo}
    (mem : c ∈ LeanDeclarations.Revised.records .empty (event large i)) :
    constAllowed .safe c.hideProof := by
  have flags : (LeanDeclarations.Revised.records .empty (event large i)).all
      (fun info => !(info.hideProof.isUnsafe || info.hideProof.isPartial)) = true := by
    cases i <;> try rfl
    cases large <;> rfl
  have flag := List.all_eq_true.mp flags c mem
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at flag
  exact ⟨fun h => (Bool.false_ne_true (flag.1.symm.trans h)).elim,
    fun h => (Bool.false_ne_true (flag.2.symm.trans h)).elim⟩

def exportedNames (xs : List Command) (n : _root_.Lean.Name) := n ∈ (published xs).flatMap exports

variable {xs : List Command} {large : Bool} (ready : ordered [] xs = true)
include ready

theorem active (large : Bool) (n : _root_.Lean.Name) :
    NameCoverage.Active (finalTheory large xs) n ↔ exportedNames xs n := by
  rw [finalTheory,NameCoverage.active_iff Revision.Theory.init (reference large ready).1,
    exportedNames,← records .empty large,IndependentFamilies.names,List.mem_map]
  constructor
  · rintro (⟨c,mem,eq,_⟩ | ⟨_,bad,_⟩)
    · exact ⟨c,mem,eq⟩
    cases bad
  · rintro ⟨c,mem,eq⟩
    refine .inl ⟨c,mem,eq,?_⟩
    rw [posted] at mem
    obtain ⟨e,used,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact safe_item large i here

theorem sources (large : Bool) :
    NameSources (exportedNames xs) (finalTheory large xs).visible (finalTheory large xs).equations .safe :=
  (NameCoverage.safe (reference large ready).2 rfl).mono fun n => (active ready large n).mp

theorem stable (large : Bool) : ProjectionUniverses.Stable (finalTheory large xs) :=
  ProjectionUniverses.stable_sequence (reference large ready).1 (checked_schedule large xs)

theorem types (large : Bool) : TypeFormation.Signature (finalTheory large xs) .safe :=
  TypeFormation.safe_projected (reference large ready).2 (stable ready large) rfl

theorem spines (large : Bool) : TypedSpine.Signature (finalTheory large xs) .safe :=
  TypedSpine.projected (reference large ready).2 (stable ready large)

variable {Γ : List LocalDecl} {U V : Nat} {P : _root_.Lean.Name → Prop} {x y T : Expr}

theorem occurrence (n : _root_.Lean.Name) (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ) :
    (∃ ls y T, Revision.Derives (finalTheory large xs) U .safe Γ (.const n ls) y T) ↔
      exportedNames xs n := by
  have run := (reference large ready).2
  exact (NameCoverage.occurrence run (.of_history rfl run) ctx).trans (active ready large n)

theorem names (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (proof : Revision.Derives (finalTheory large xs) U .safe Γ x y T) :
    x.NamesIn (exportedNames xs) ∧ y.NamesIn (exportedNames xs) ∧ T.NamesIn (exportedNames xs) := by
  have closed := (reference large ready).2.valid.hidden
  have bound := sources ready large
  exact (proof.forget (fun _ => closed)).namesIn bound
    (ReadbackContexts.names (fun _ => closed) bound (NameCoverage.retarget ctx))

theorem specialize {ls : List VLevel} {s : _root_.Lean.DefinitionSafety}
    (wf : ∀ l ∈ ls, l.WF V)
    (proof : Revision.Derives (finalTheory large xs) U s Γ x y T) :
    Revision.Derives (finalTheory large xs) V s (Γ.map (LocalDecl.instL ls))
      (x.instL ls) (y.instL ls) (T.instL ls) :=
  (stable ready large).specialize (reference large ready).2.valid.revision wf proof

theorem typing (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (proof : Revision.Derives (finalTheory large xs) U .safe Γ x y T) :
    RevisionProducts.Formed (finalTheory large xs) .safe U Γ T ∧
      Spine (finalTheory large xs) U .safe Γ x ∧ Spine (finalTheory large xs) U .safe Γ y := by
  have closed := (reference large ready).2.valid.hidden
  exact ⟨TypeFormation.regular closed (types ready large) ctx proof,
    TypedSpine.recover closed (spines ready large) ctx proof⟩

end
end CanonicalSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
