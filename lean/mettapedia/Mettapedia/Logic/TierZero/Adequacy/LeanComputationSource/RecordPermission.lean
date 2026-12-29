module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordParameters
import all Init.Data.Repr
import all Lean.Level

/-!
# Which declarations can authorize a projection
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RecordPermission

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open UnseenValues (head const headSays)
open Articles (name)
open InductiveAdmission (memberAt declaration)
open ConstructorLookup (seqTy eta after ctor stop marker flag Row)
open Elimination (block paramAt)
open AppliedFamily (appAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open ContainerInstance (applyArgs underHead substitute Consumes applied_last)
open CopiedConstructors (nameAt)
open RecordSources (rows named)
open RecordOpening (Opens)
open ProjectionInputs (earlier record selection)
open Ordinary (From)
open FieldIndices.Scope (position)
open CodedDerivations
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {h g : T B Γ head} {k i : T B Γ pos} {q p : T B (head :: Γ) expr}
  {init b d : T B Γ block} {cs ds : T B Γ seqTy} {xs ys us vs : List (T B Γ expr)}
  {c : T B Γ name} {s f a t v : T B Γ expr} {l : T B Γ level}


open RecordParameters (Base Clear familyAt builder view_iff earlier_iff)
open ProjectionTrace (Walk)
open UnseenValues (sameLevel)
open FieldLevels (sup)
open Elimination (oneAt)

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (X : Places V) (M : Places B.Names)
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    {j : Nat} {rs : List (Row B Γ)} {r : Row B Γ}
    {tail : T B Γ seqTy}
    (base : Base A hs h (position j) xs (RecordOpening.rowsBefore rs tail))
    (member : rs[j]? = some r)
    {x : T B Γ expr} {n : T B Γ pos}

include X M clean quiet base member

/-- All the parameters are applied to the constructor. An index can
only occur on the receiver. The earlier editions do not require the
receiver to be free of indices. -/
theorem conditional :
    From A ⟨Γ, hs, earlier (familyAt h (position j) (xs ++ us)) c i v t l⟩ ↔
      position j = i ∧ v = builder h (position j) xs ∧ l = base.levelOf ∧
      From A ⟨Γ, hs, named h c⟩ ∧ r.permission = none ∧ r.fields = [t] ∧
      From A ⟨Γ, hs, EliminationTags.ask .earlier base.mode⟩ := by
  rw [earlier_iff clean quiet base, RecordOpening.single X M (fun a z => (clean a z).lookup)
    (fun a z => (quiet a z).lookup) member]
  exact ⟨fun ⟨k,b,l,m,name,unmarked,fields⟩ => ⟨k,b,l,name,unmarked,fields,m⟩,
    fun ⟨k,b,l,name,unmarked,fields,m⟩ => ⟨k,b,l,m,name,unmarked,fields⟩⟩

/-- The permission to treat a type as a structure comes from its own
row or from the positive-level inference of the earlier editions. -/
theorem structure_iff (w : T B Γ eta) :
    From A ⟨Γ, hs, record (familyAt h (position j) (xs ++ us)) c i w v t⟩ ↔
      position j = i ∧ v = builder h (position j) xs ∧ From A ⟨Γ, hs, named h c⟩ ∧
      ((us = [] ∧ (∃ m, r.permission = some m ∧ w = flag m) ∧ r.fields.head? = some t) ∨
       (w = flag false ∧ From A ⟨Γ, hs, EliminationTags.ask .earlier base.mode⟩ ∧
        From A ⟨Γ, hs, sameLevel (sup (oneAt noSorts) base.levelOf) base.levelOf⟩ ∧
        r.permission = none ∧ r.fields = [t])) := by
  rw [view_iff clean quiet base,
    RecordOpening.marked X M (fun a z => (clean a z).lookup) (fun a z => (quiet a z).lookup) member,
    RecordOpening.single X M (fun a z => (clean a z).lookup) (fun a z => (quiet a z).lookup) member]

/-- After resolving the group name and position, precisely two forms
of authority remain. The first is a declaration with a structure
marker. The other requires the older mode and one constructor. A
guarded walk in the second case also works at a varying result level. -/
theorem select_iff :
    From A ⟨Γ, hs, selection (familyAt h (position j) (xs ++ us)) c i x n v a⟩ ↔
      position j = i ∧ v = builder h (position j) xs ∧ From A ⟨Γ, hs, named h c⟩ ∧
      ((us = [] ∧ r.permission.isSome = true ∧
        ∃ t, r.fields.head? = some t ∧ Walk (From A) hs none c i x n first t a) ∨
       (r.permission = none ∧ From A ⟨Γ, hs, EliminationTags.ask .earlier base.mode⟩ ∧
        ∃ t, r.fields = [t] ∧
          (Walk (From A) hs (some base.levelOf) c i x n first t a ∨
            (From A ⟨Γ, hs, sameLevel (sup (oneAt noSorts) base.levelOf) base.levelOf⟩ ∧
              Walk (From A) hs none c i x n first t a)))) := by
  rw [ProjectionTrace.selection_iff (fun a z => (clean a z).walk) (fun a z => (quiet a z).walk)]
  constructor
  · rintro (⟨w,t,src,walk⟩ | ⟨t,l,src,walk⟩)
    · obtain ⟨k,b,root,right⟩ := (structure_iff X M clean quiet base member w).mp src
      refine ⟨k,b,root,?_⟩
      rcases right with ⟨noIndex,⟨m,marked,_⟩,ty⟩ | ⟨_,early,large,unmarked,ty⟩
      · exact .inl ⟨noIndex,Option.isSome_iff_exists.mpr ⟨m,marked⟩,t,ty,walk⟩
      · exact .inr ⟨unmarked,early,t,ty,.inr ⟨large,walk⟩⟩
    · obtain ⟨k,b,rfl,root,unmarked,ty,early⟩ := (conditional X M clean quiet base member).mp src
      exact ⟨k,b,root,.inr ⟨unmarked,early,t,ty,.inl walk⟩⟩
  · rintro ⟨k,b,root,right⟩
    rcases right with ⟨noIndex,marked,t,ty,walk⟩ | ⟨unmarked,early,t,ty,walk | ⟨large,walk⟩⟩
    · obtain ⟨m,hint⟩ := Option.isSome_iff_exists.mp marked
      exact .inl ⟨flag m,t,(structure_iff X M clean quiet base member _).mpr
        ⟨k,b,root,.inl ⟨noIndex,⟨m,hint,rfl⟩,ty⟩⟩,walk⟩
    · exact .inr ⟨t,base.levelOf,(conditional X M clean quiet base member).mpr
        ⟨k,b,rfl,root,unmarked,ty,early⟩,walk⟩
    · exact .inl ⟨flag false,t,(structure_iff X M clean quiet base member _).mpr
        ⟨k,b,root,.inr ⟨rfl,early,large,unmarked,ty⟩⟩,walk⟩

end RecordPermission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
