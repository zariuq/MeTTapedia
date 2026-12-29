module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentArticles
public import Mettapedia.Languages.Lean.Spec.FamilyRecords

/-!
# Composition with reconstructed field levels

The reference checker admits a family with its field sorts restored. Its exact changes to the library agree with the supplied records. This remains true under dependent continuation and independent union.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource


namespace CollectedFamilies

open Mettapedia.Languages.Lean.Spec
open Revision
open Core (Event result)
open LeanDeclarations.Revised
open IndependentFamilies (Sequence names)
open FamilySchedules (Holds Fact)
open FieldUniverses (Assignment)
open FamilyRecords (annotateRequest)
open _root_.Lean (Name)

variable {p : AxiomPolicy} {t u : Theory} {X Y : List (List Event)}
    {xs ys zs ws : List Event} {lib : Library} {e f : Event}

/-- The only change permitted here is supplying the inferred sorts
of a family's constructor fields. The records themselves stay fixed. -/
inductive Restores : Event → Event → Prop
  | same (e : Event) : Restores e e
  | fields (pick : Assignment) (r : Layout.Request) :
      Restores (.family r) (.family (annotateRequest pick r))

theorem Restores.action (h : Restores e f) (t : Theory) :
    f.commit t = e.commit t ∧ records t f = records t e ∧ f.rules t = e.rules t := by
  cases h with
  | same => exact ⟨rfl,rfl,rfl⟩
  | fields pick r =>
    refine ⟨FamilyRecords.published pick r t,rfl,?_⟩
    rw [Event.rules,Event.rules,Layout.Request.published,Layout.Request.published,
      Layout.Request.active,Layout.Request.active,FamilyRecords.extend,FamilyRecords.same_tags]

abbrev Related := List.Forall₂ Restores

theorem restore_all (related : Related xs ys) (t : Theory) (lib : Library) :
    result t ys = result t xs ∧ names t ys = names t xs ∧
    collect t lib ys = collect t lib xs := by
  induction related generalizing t lib with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons e f es fs h _ ih =>
    obtain ⟨eq,words,laws⟩ := h.action t
    rw [result,result,List.foldl_cons,List.foldl_cons,Event.next_eq,Event.next_eq,
      IndependentFamilies.cons,IndependentFamilies.cons,collect,collect,Event.next_eq,
      Event.next_eq,Library.publish,Library.publish,words,laws,eq]
    exact ⟨(ih (e.commit t) lib).1,congrArg (List.append _) (ih t lib).2.1,(ih _ _).2.2⟩

def Justified (p : AxiomPolicy) (t : Theory) (xs : List Event) :=
  ∃ checked, Related xs checked ∧ Sequence p t checked

theorem original (xs : List Event) : Related xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (.same x) ih

theorem append (a : Related xs ys) (b : Related zs ws) :
    Related (xs ++ zs) (ys ++ ws) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

theorem certified (h : Sequence p t xs) : Justified p t xs :=
  ⟨xs,original xs,h⟩

theorem Justified.builds (h : Justified p t xs) (prior : Builds p t lib) :
    Builds p (result t xs) (collect t lib xs) := by
  obtain ⟨checked,same,done⟩ := h
  have built := done.builds prior
  rwa [(restore_all same t lib).1,(restore_all same t lib).2.2] at built

theorem Justified.grows (h : Justified p t xs) (valid : t.Valid) :
    Grows t (result t xs) ∧ (result t xs).Valid := by
  obtain ⟨checked,same,done⟩ := h
  rw [← (restore_all same t Library.empty).1]
  exact done.grows valid

theorem combine (a : Justified p t xs) (b : Justified p (result t xs) ys) :
    Justified p t (xs ++ ys) := by
  obtain ⟨ps,raw,first⟩ := a
  obtain ⟨qs,words,second⟩ := b
  rw [← (restore_all raw t Library.empty).1] at second
  exact ⟨ps ++ qs,append raw words,Sequence.split.mpr ⟨first,second⟩⟩

theorem pair (ok : t.Valid) (a : Justified p t xs) (b : Justified p t ys)
    (apart : List.Disjoint (names t xs) (names t ys)) :
    Justified p t (xs ++ ys) ∧
    ∀ o, Holds (result t (xs ++ ys)) o ↔ Holds (result t xs) o ∨ Holds (result t ys) o := by
  obtain ⟨ps,hp,first⟩ := a
  obtain ⟨qs,hq,second⟩ := b
  have eq₁ := restore_all hp t Library.empty
  have eq₂ := restore_all hq t Library.empty
  have eq := restore_all (append hp hq) t Library.empty
  rw [← eq₁.2.1,← eq₂.2.1] at apart
  have combined := IndependentArticles.join ok first second apart
  refine ⟨⟨_,append hp hq,combined⟩,?_⟩
  intro o
  rw [← eq.1,← eq₁.1,← eq₂.1,IndependentArticles.concat]
  have next := first.grows ok
  exact IndependentArticles.together ok next.2 next.1 second (Sequence.split.mp combined).2 o


theorem Restores.free (h : Restores e f) (t : Theory) :
    PublicationOrder.Vacant t e ↔ PublicationOrder.Vacant t f := by
  cases h with
  | same => rfl
  | fields =>
    rw [PublicationOrder.Vacant,PublicationOrder.Vacant]
    refine and_congr_right (fun _ => ?_)
    exact ⟨fun _ => by nofun,fun _ => by nofun⟩

theorem pending (same : Related xs ys) (t : Theory) :
    (∀ e ∈ xs, PublicationOrder.Vacant t e) ↔ ∀ e ∈ ys, PublicationOrder.Vacant t e := by
  induction same with
  | nil => rfl
  | cons h _ ih => rw [List.forall_mem_cons,List.forall_mem_cons,h.free,ih]

theorem Justified.access (ok : t.Valid) (h : Justified p t xs) :
    (names t xs).Nodup ∧ ∀ e ∈ xs, PublicationOrder.Vacant t e := by
  obtain ⟨checked,same,done⟩ := h
  rw [← (restore_all same t Library.empty).2.1,pending same]
  exact done.distinct ok

theorem rebase (ok : t.Valid) (h : Justified p t xs) (more : Grows t u) (valid : u.Valid) :
    Justified p u xs ↔ ∀ e ∈ xs, PublicationOrder.Vacant u e := by
  refine ⟨fun used => (used.access valid).2,?_⟩
  intro free
  obtain ⟨checked,same,done⟩ := h
  exact ⟨_,same,(done.rebase ok more valid).mpr ((pending same u).mp free)⟩

def Together (p : AxiomPolicy) (t : Theory) (X : List (List Event)) :=
  (names t X.flatten).Nodup ∧ ∀ xs ∈ X, Justified p t xs

theorem Together.permute (ready : Together p t X) (perm : X.Perm Y) :
    Together p t Y :=
  ⟨((perm.flatten.flatMap_right (records t)).map ConstInfo.name).nodup_iff.mp ready.1,
    fun _ m => ready.2 _ (perm.mem_iff.mpr m)⟩

theorem merge (ok : t.Valid) (ready : Together p t X) :
    Justified p t X.flatten ∧
    ∀ a, Holds (result t X.flatten) a ↔ Holds t a ∨ ∃ xs ∈ X, Holds (result t xs) a := by
  induction X with
  | nil => exact ⟨certified .empty,by simp [result]⟩
  | cons xs X ih =>
    obtain ⟨unique,each⟩ := ready
    rw [List.flatten_cons,IndependentArticles.emissions,List.nodup_append] at unique
    obtain ⟨later,facts⟩ := ih ⟨unique.2.1,fun _ m => each _ (List.mem_cons_of_mem _ m)⟩
    obtain ⟨done,combined⟩ := pair ok (each xs List.mem_cons_self) later
      (fun _ left right => unique.2.2 _ left _ right rfl)
    rw [List.flatten_cons]
    refine ⟨done,fun a => ?_⟩
    rw [combined,facts,List.exists_mem_cons_iff,or_left_comm (a := Holds (result t xs) a) (b := Holds t a)]

theorem order_invariant (ok : t.Valid) (ready : Together p t X) (perm : X.Perm Y) :
    result t X.flatten = result t Y.flatten := by
  have a := merge ok ready
  have b := merge ok (ready.permute perm)
  have l := (a.1.grows ok).1
  have r := (b.1.grows ok).1
  refine FamilySchedules.determined ?_ (l.revision.symm.trans r.revision)
    (l.projection.symm.trans r.projection)
  intro x
  rw [a.2,b.2]
  simp only [perm.mem_iff]

end CollectedFamilies
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
