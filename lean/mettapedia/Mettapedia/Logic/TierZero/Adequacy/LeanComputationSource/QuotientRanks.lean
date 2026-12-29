module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyRanks

/-!
# Ranking the quotient declarations

The former is first. Its constructor can then be checked, followed
by both eliminators. Neither eliminator needs the quotient equation
for its type. The equality used in the lift's witness comes from
the preceding signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open ProjectionUniverses (Stable)

namespace IndependentSignatures

open Revision (addQuotient quotientSignature)
open TypeFormation (Protected)

variable {t : Theory}

private theorem previous_equality (valid : t.Valid) (ready : t.revision.Ready t.env) :
    EqInstalled t.visible := by
  obtain ⟨np,ni,nn,all,c,recFlag,reflFlag,risk,head,ci,ctor,width,ty⟩ := ready.2.1
  rw [Theory.visible,valid.revision]
  exact ⟨np,ni,nn,all,c,recFlag,reflFlag,risk,Env.lookup_hideProofs head,ci.hideProof,
    Env.lookup_hideProofs ctor,(by cases ci <;> exact width),(by cases ci <;> exact ty)⟩

theorem Ranked.quotient_signature (before : Ranked t) (valid : t.Valid) (ready : t.revision.Ready t.env)
    (protectedEq : Protected (quotientSignature t)) (stable : Stable (quotientSignature t)) :
    Ranked (quotientSignature t) := by
  let former := ConstInfo.quotInfo quotName 1 t.revision.quotientType .type
  let ctor := ConstInfo.quotInfo quotMkName 1 canonicalQuotMkType .ctor
  let lift := ConstInfo.quotInfo quotLiftName 2 canonicalQuotLiftType .lift
  let ind := ConstInfo.quotInfo quotIndName 1 canonicalQuotIndType .ind
  have split : t.revision.quotientConstants = [former,ctor] ++ [lift,ind] := rfl
  have fresh := ready.2.2
  have distinct := Revision.distinct t.revision
  have last : Grows (t.append t.revision.quotientConstants) (quotientSignature t) :=
    ⟨rfl,rfl,⟨fun h => h,fun _ => rfl⟩,fun _ _ h => h,fun _ _ h => h⟩
  have sub : [former,ctor].Sublist t.revision.quotientConstants := List.sublist_append_left _ _
  have sub' : [former].Sublist [former,ctor] := List.sublist_append_left _ [ctor]
  have first : Grows t (t.append [former]) :=
    Theory.grows_append (fun _ m => fresh _ ((sub'.trans sub).subset m))
      (distinct.sublist ((sub'.trans sub).map ConstInfo.name))
  have second : Grows (t.append [former]) (t.append [former,ctor]) :=
    ConstructorStage.subtheory sub' (fun _ m => fresh _ (sub.subset m))
      (distinct.sublist (sub.map ConstInfo.name))
  have third := ConstructorStage.subtheory (t := t) sub fresh distinct
  have later := third.trans last
  have stableBoth := stable.restrict later
  have stableFormer := stableBoth.restrict second
  have formerRank : Ranked (t.append [former]) := by
    refine before.batch valid.revision first (stableFormer.restrict first) ?_
    intro ci mem _
    obtain rfl := List.mem_singleton.mp mem
    exact TypeFormation.Quotient.former _
  have head : (t.append [former]).visible.lookup quotName = some former := by
    rw [Theory.visible,show (t.append [former]).revision = .v438 from valid.revision]
    exact Env.lookup_hideProofs (Env.lookup_extend_self _ _)
  have bothRank : Ranked (t.append [former,ctor]) := by
    refine formerRank.later valid.revision second stableFormer (ds := [ctor]) rfl ?_
    intro ci mem _
    obtain rfl := List.mem_singleton.mp mem
    exact TypeFormation.Quotient.constructor head
  have step : (t.append [former,ctor]).visible.lookup quotMkName = some ctor := by
    rw [Theory.visible,show (t.append [former,ctor]).revision = .v438 from valid.revision]
    exact Env.lookup_hideProofs (Env.lookup_extend_self _ _)
  have all : Ranked (t.append t.revision.quotientConstants) := by
    refine bothRank.later valid.revision third stableBoth split ?_
    intro ci mem _
    rcases List.mem_cons.mp mem with rfl | rest
    · exact TypeFormation.Quotient.lift (second.visible.lookup head)
        ((previous_equality valid ready).mono (first.trans second).visible)
        (fun _ hit => protectedEq ready.installed _ (later.visible.lookup hit))
    obtain rfl := List.mem_singleton.mp rest
    exact TypeFormation.Quotient.induction (second.visible.lookup head) step
  refine all.transfer valid.revision last ?_
  rw [Theory.visible,Theory.visible,show (t.append t.revision.quotientConstants).revision = .v438
    from valid.revision,show (quotientSignature t).revision = .v438 from valid.revision]
  rfl

theorem Ranked.quotient (before : Ranked t) (valid : t.Valid) (ready : t.revision.Ready t.env)
    (protectedEq : Protected (addQuotient t)) (stable : Stable (addQuotient t)) :
    Ranked (addQuotient t) :=
  (before.quotient_signature valid ready protectedEq stable).transfer valid.revision
    (Theory.grows_register ..) rfl

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
