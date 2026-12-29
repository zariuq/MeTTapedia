module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceJudgment

/-!
# Public dependencies of ordinary declarations

The type and the submitted value both count, even for an opaque
declaration or theorem. The revised unfolding relation can use only
the values still visible after publication. Thus checking the terms
before publication suffices for every later use of the declaration.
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
open Revision (Theory)
open FamilyControls (Directory)
open OrdinaryPrefix (printed)
open Articles (Policy)
open _root_.Lean (Name)

namespace PrintedNames

noncomputable section

def parts : ConstInfo → List Expr
  | .defnInfo _ _ A v _ | .thmInfo _ _ A v | .opaqueInfo _ _ A v _ => [A,v]
  | ci => [ci.type]

def mentions {N : Type} (d : Directory N) (ci : ConstInfo) := (parts ci).flatMap (occurrences d)

variable {N : Type} {d : Directory N} {past : List N} {t : Theory}
    {M : Places N} {refer : N → Name} {ci : ConstInfo} {S : Files.Says N} {α : AxiomPolicy}

theorem declaration (read : printed M d refer ci S) : used S = mentions d ci := by
  cases read with
  | definition ty val | proof ty val | opaqueValue ty val =>
    rw [published]
    exact congrArg₂ List.append (written (initial M d _) ty.word)
      ((List.append_nil _).trans (congrArg (· ++ []) (written (initial M d _) val.word)))
  | assumption ty =>
    rw [published]
    exact congrArg (· ++ []) (written (initial M d _) ty.word)

theorem safe (read : printed M d refer ci S) : ci.isUnsafe = false := by cases read <;> rfl

theorem Signature.single (sig : Signature d past t .safe)
    (legal : ci.isUnsafe = false) (step : Revision.Single α t ci) : mentions d ci ⊆ past := by
  cases step with
  | @assumption n U A risk u _ _ _ dom =>
    have off : risk = false := legal
    subst risk
    exact List.append_subset.mpr ⟨(sig.terms dom trivial).1,List.nil_subset _⟩
  | definition _ _ _ _ dom val | proof _ _ dom _ val | opaqueValue _ _ _ dom val =>
    exact List.append_subset.mpr ⟨(sig.terms dom trivial).1,
      List.append_subset.mpr ⟨(sig.terms val trivial).1,List.nil_subset _⟩⟩

theorem Signature.scopedAt [DecidableEq N] (sig : Signature d past t .safe)
    (read : printed M d refer ci S) (step : Revision.Single α t ci) (p : Policy) :
    LibraryRenaming.Scoped p past S := by
  apply in_scope _ p
  rw [declaration read]
  exact fun _ seen => sig.single (safe read) step seen

theorem Signature.initial (d : Directory N) : Signature d [] .empty .safe where
  head := by intro _ _ bad; cases bad
  delta := by intro _ _ _ bad; cases bad
  extra := by rintro _ ⟨_,bad,_⟩; cases bad
  numbers := by nofun
  texts := by nofun
  field := by intro _ _ _ _ _ _ _ _ _ _ _ bad; cases bad

theorem original {n : Name} {other : ConstInfo} (valid : t.Valid)
    (atName : (t.append [ci]).visible.lookup n = some other) :
    (n = ci.name ∧ other = ci.hideProof) ∨ t.visible.lookup n = some other := by
  rw [Theory.visible,show (t.append [ci]).revision = .v438 from valid.revision] at atName
  rw [Theory.visible,valid.revision]
  change ((t.env.extend ci).lookup n).map ConstInfo.hideProof = some other at atName
  by_cases hit : n = ci.name
  · rw [hit,Env.lookup_extend_self,Option.map_some] at atName
    exact .inl ⟨hit,(Option.some.inj atName).symm⟩
  · rw [Env.lookup_extend_ne _ _ hit] at atName
    exact .inr atName

theorem required (ci : ConstInfo) : ci.hideProof.type ∈ parts ci := by
  cases ci <;> exact List.mem_cons_self

theorem transparent {v : Expr} (seen : ci.hideProof.deltaValue? = some v) : v ∈ parts ci := by
  cases ci <;> cases seen
  exact .tail _ List.mem_cons_self

theorem Signature.advance (sig : Signature d past t .safe) (valid : t.Valid)
    (read : printed M d refer ci S) (step : Revision.Single α t ci) :
    Signature d (d.names ci.name :: past) (t.append [ci]) .safe := by
  have previous : past ⊆ d.names ci.name :: past := List.subset_cons_of_subset _ (List.Subset.refl _)
  have visible (e : Expr) (mem : e ∈ parts ci) : Within d (d.names ci.name :: past) e := by
    refine Within.more ?_ previous
    exact fun _ seen => sig.single (safe read) step (List.mem_flatMap.mpr ⟨e,mem,seen⟩)
  constructor
  · intro n info atName allowed
    rcases original valid atName with ⟨rfl,rfl⟩ | prior
    · exact ⟨List.mem_cons_self,visible _ (required ci)⟩
    obtain ⟨name,dom⟩ := sig.head prior allowed
    exact ⟨.tail _ name,dom.more previous⟩
  · intro n info v atName allowed body
    rcases original valid atName with ⟨_,rfl⟩ | prior
    · exact visible v (transparent body)
    exact (sig.delta prior allowed body).more previous
  · rintro law ⟨origin,registered,_⟩ allowed
    obtain ⟨x,y,T⟩ := sig.extra ⟨origin,registered,valid.active registered⟩ allowed
    exact ⟨x.more previous,y.more previous,T.more previous⟩
  · intro hit
    rcases original valid hit with ⟨_,eq⟩ | old
    · cases read <;> cases eq
    exact .tail _ (sig.numbers old)
  · intro earlier
    cases valid.revision.symm.trans earlier
  · intro n U A np ni nn all ctor recFlag reflFlag risk enabled hit
    rcases original valid hit with ⟨_,eq⟩ | old
    · cases read <;> cases eq
    exact .tail _ (sig.field enabled old)

end
end PrintedNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
