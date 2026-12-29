module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureHeaders

/-!
# Recovering constructor records from independent signatures

A permission names a checked public family in its own component.
The installed record of that family has all its public constructors
there as well. This recovers the projection boundary for an arbitrary
union of independent revision histories.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)

namespace IndependentSignatures

open FamilySchedules (Holds Fact)
open _root_.Lean (Name)

variable {a b t : Theory} {n k : Name} {f : Features}

theorem permission_name (valid : a.Valid) (hit : a.index n = some f) :
    ∃ ci, a.visible.lookup n = some ci := by
  obtain ⟨_,_,_,_,_,here⟩ := valid.index.stored hit
  rw [Theory.visible,valid.revision]
  exact ⟨_,Env.lookup_hideProofs here⟩

theorem permission_constructor {iu np ni nn : Nat} {T : Expr} {all : List Name}
    {recFlag reflFlag risk : Bool} (valid : a.Valid) (hit : a.index n = some f)
    (head : a.visible.lookup n = some (.inductInfo n iu T np ni nn all [k] recFlag reflFlag risk)) :
    ∃ ci, a.visible.lookup k = some ci := by
  obtain ⟨_,_,_,_,r,_,checked,localHit,later⟩ := valid.index hit
  obtain ⟨ty,prior,name,_,member⟩ := checked.lookup localHit
  have original := later.lookup (checked.present member)
  change a.env.lookup ty.name = some (Block.typeInfo r.d r.isUnsafe ty) at original
  rw [name] at original
  rw [Theory.visible,valid.revision] at head
  have installed := Option.some.inj ((Env.lookup_hideProofs original).symm.trans head)
  have listed : k ∈ ty.ctors.map Constructor.name := by
    change k ∈ (Block.typeInfo r.d r.isUnsafe ty).hideProof.ctorsOf
    rw [installed]
    exact List.mem_cons_self
  obtain ⟨c,known,rfl⟩ := List.mem_map.mp listed
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp prior
  rw [List.getElem?_take] at pos
  split at pos
  next inside =>
    have found : Block.ctorInfo r.d r.isUnsafe i c ∈ r.records := by
      refine List.mem_append_left _ ?_
      rw [checked.matchesProfile.1]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨(i,c),?_,rfl⟩)
      exact List.mem_filter.mpr ⟨InductDecl.mem_ctors.mpr ⟨ty,pos,known⟩,decide_eq_true inside⟩
    rw [Theory.visible,valid.revision]
    exact ⟨_,Env.lookup_hideProofs (later.lookup (checked.present found))⟩
  next => cases pos

theorem closed_of_permissions (left : a.Valid) (right : b.Valid) (whole : t.Valid)
    (more : Grows a t) (apart : ∀ ⦃n c d⦄, a.visible.lookup n = some c → b.visible.lookup n = some d → False)
    (permissions : ∀ n f, t.index n = some f → a.index n = some f ∨ b.index n = some f) :
    ClosedRows a t := by
  intro n _ _ _ _ _ _ _ _ _ _ head enabled
  obtain ⟨feature,seen,allowed⟩ := (Theory.revised_allow whole.revision _ _).mp enabled
  rcases permissions n feature seen with here | there
  · have present := (Theory.revised_allow left.revision _ _).mpr ⟨feature,here,allowed⟩
    obtain ⟨_,found⟩ := permission_constructor left here head
    refine ⟨present,?_⟩
    intro ci current
    cases Option.some.inj ((more.visible.lookup found).symm.trans current)
    exact found
  · obtain ⟨_,wrong⟩ := permission_name right there
    exact (apart head wrong).elim

theorem join_of_facts (left : a.Valid) (right : b.Valid) (whole : t.Valid)
    (l : Grows a t) (r : Grows b t)
    (apart : ∀ ⦃n c d⦄, a.visible.lookup n = some c → b.visible.lookup n = some d → False)
    (facts : ∀ f : Fact, Holds t f → Holds a f ∨ Holds b f) : Join a b t := by
  refine ⟨l,r,?_,?_,closed_of_permissions left right whole l apart (fun n f => facts (.features n f)),
    closed_of_permissions right left whole r (fun _ _ _ h g => apart g h)
      (fun n f h => (facts (.features n f) h).symm),?_⟩
  · intro n ci hit
    rw [Theory.visible,whole.revision] at hit
    change (t.env.lookup n).map ConstInfo.hideProof = some ci at hit
    obtain ⟨old,used,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [Theory.visible,Theory.visible,left.revision,right.revision]
    rcases facts (.record n old) used with first | second
    · exact .inl (Env.lookup_hideProofs first)
    · exact .inr (Env.lookup_hideProofs second)
  · intro n ci hit
    cases h : a.visible.lookup n with
    | none => rfl
    | some => exact (apart h hit).elim
  · rintro df ⟨o,seen,_⟩
    rcases facts (.equation o df) seen with first | second
    · exact .inl ⟨o,first,left.active first⟩
    · exact .inr ⟨o,second,right.active second⟩

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
