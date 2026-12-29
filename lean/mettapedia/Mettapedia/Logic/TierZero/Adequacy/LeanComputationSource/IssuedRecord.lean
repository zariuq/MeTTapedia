module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordPermission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedContainer
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionRealization
import all Init.Data.Repr
import all Lean.Level

/-!
# Projecting from an issued block

The library supplies a named scheme. Instantiation of its level
parameters determines the group, the universe test and the constructors
at their parameters.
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

namespace IssuedRecord

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open UnseenValues (head const headSays sameLevel)
open Articles (name)
open InductiveAdmission (declaration)
open ConstructorLookup (seqTy eta Row)
open Elimination (block oneAt bindsAt)
open FieldLevels (sup)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open ContainerInstance (underHead Consumes)
open RecordOpening (Opens)
open ProjectionInputs (selection)
open Ordinary (From from_iff)
open FieldIndices.Scope (position)
open RecordParameters (Base Clear familyAt builder)
open ProjectionTrace (Walk)
open Lean4Lean (VLevel)
open Spec (Revision)
open NamedContainer (TermAt)
open RecursorTarget (describe)
open HeadLevels (instanceAt localContext origin)
open CodedDerivations
open Files (Names Issued)

variable {N : Type} (M : Places N) (Δ : List (Ty H Empty)) {U : Nat}
    {lib : List (N × Files.Says N)} {group : N} {ls : List VLevel}
    {hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)}
    {Γ : List (Ty H Empty)}

structure Local (a : J (Names N) Γ) : Prop where
  ordinary : NamedContainer.Local a
  disjoint : Clear a

theorem binding (x t : T (Names N) Γ expr) : Local (bindsAt noSorts x t) := by
  exact ⟨⟨by nofun, by nofun, show (1 : Nat) ≠ 2 by decide,
    by nofun, by nofun, by nofun, rfl⟩,
    ⟨by nofun, ⟨by nofun,by nofun⟩, by nofun, by nofun, rfl, ⟨by nofun,by nofun,by nofun⟩⟩⟩

theorem clean : ∀ a, Issued lib a → Clear a := by
  rintro _ ⟨_,_,rfl⟩
  exact ⟨by nofun, ⟨by nofun,by nofun⟩, by nofun, by nofun, rfl, ⟨by nofun,by nofun,by nofun⟩⟩

theorem quiet (safe : ∀ a ∈ hs, Local a) :
    ∀ a ∈ localContext M Δ hs, Clear a := by
  intro a hit
  rcases List.mem_append.mp hit with binder | hidden
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp binder
    exact ⟨by nofun, ⟨by nofun,by nofun⟩, by nofun, by nofun, rfl, ⟨by nofun,by nofun,by nofun⟩⟩
  exact (safe _ hidden).disjoint

variable {l : VLevel} {e : TermAt N Δ U elimination}
    {r : TermAt N Δ U recTy} {b t : TermAt N Δ U block} {j : Nat}
    {xs us : List (TermAt N Δ U expr)}
    {rs : List (Row (Names N) (LevelAgreement.context Δ U))}
    {tail : TermAt N Δ U seqTy}
    {row : Row (Names N) (LevelAgreement.context Δ U)}
    {a v x : TermAt N Δ U expr} {i n : TermAt N Δ U pos} {c : TermAt N Δ U name}
    (ordered : (lib.map (·.1)).Nodup) (safe : ∀ a ∈ hs, Local a) (wf : ∀ u ∈ ls, u.WF U)
    {S : Files.Says N} (prior : (group,S) ∈ lib)

include safe in
theorem large_iff (scope : l.WF U) :
    From (Issued lib) ⟨_, localContext M Δ hs,
      sameLevel (sup (oneAt noSorts) (origin M Δ U l)) (origin M Δ U l)⟩ ↔
      ∀ ρ, 0 < l.eval ρ := by
  have trusted : ∀ a, Issued lib a → LevelAgreement.separate a := by
    rintro _ ⟨_,_,rfl⟩
    exact show (5 : Nat) ≠ 2 by decide
  refine (LevelBoundary.at_levels (B := Names N) (A := Issued lib) (locals := hs)
    noParameters M trusted Δ (fun a h => (safe a h).ordinary.universeFact)
    (l := .max (.succ .zero) l) (m := l) ⟨by trivial,scope⟩ scope).trans ?_
  rw [VLevel.equiv_def]
  exact forall_congr' fun ρ => show max 1 (l.eval ρ) = l.eval ρ ↔ 1 ≤ l.eval ρ from max_eq_right_iff

include ordered safe wf prior

/-- The issued scheme determines the declaration even if there are
unrelated local assumptions and other keys in the file. -/
theorem obtain_base
    (opened : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) S) ls.reverse
      (declaration (origin M Δ U l) e r b))
    (supplied : Consumes b xs t)
    (table : Opens (instanceAt M Δ U group ls) (underHead xs) first t (RecordOpening.rowsBefore rs tail)) :
    ∃ base : Base (Issued lib) (localContext M Δ hs) (instanceAt M Δ U group ls)
      (position j) xs (RecordOpening.rowsBefore rs tail), base.levelOf = origin M Δ U l ∧ base.mode = e := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have info := NamedContainer.named M I Δ ordered (fun a h => (safe a h).ordinary) wf prior opened
  refine ⟨⟨_,_,_,_,_, (info _).mpr rfl, ?_, supplied, table⟩, rfl, rfl⟩
  intro u m recursor initial claim
  have eq := (info _).mp claim
  cases eq
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Selection in an issued inductive scheme. A marker supplies an
unconditional walk without indices. On the older page, a single
unmarked constructor is necessary. A varying receiver universe
then requires the field guard unless it is always positive. -/
theorem selection_iff {revision : Revision} {imp : Bool} {policy : Spec.Recursors.Policy}
    (opened : HeadInstantiation.Opens (origin M Δ U)
      (HeadInstantiation.inContext (LevelAgreement.context Δ U) S) ls.reverse
      (declaration (origin M Δ U l) (describe revision imp policy) r b))
    (scope : l.WF U) (supplied : Consumes b xs t)
    (table : Opens (instanceAt M Δ U group ls) (underHead xs) first t (RecordOpening.rowsBefore rs tail))
    (member : rs[j]? = some row) :
    let g := instanceAt M Δ U group ls
    let ctx := localContext M Δ hs
    let walk := fun condition ty =>
      Walk (From (Issued lib)) ctx condition c i x n first ty a
    From (Issued lib) ⟨_,ctx,selection (familyAt g (position j) (xs ++ us)) c i x n v a⟩ ↔
      position j = i ∧ v = builder g (position j) xs ∧ c = constant group ∧
       ((us = [] ∧ row.permission.isSome = true ∧
          ∃ ty, row.fields.head? = some ty ∧ walk none ty) ∨
        (row.permission = none ∧ revision = .v436 ∧
          ∃ ty, row.fields = [ty] ∧
            (walk (some (origin M Δ U l)) ty ∨ ((∀ ρ, 0 < l.eval ρ) ∧ walk none ty)))) := by
  intro g ctx walk
  obtain ⟨base,sortEq,modeEq⟩ :=
    obtain_base M Δ (j := j) ordered safe wf prior opened supplied table
  have noLocals := quiet M Δ safe
  have outside : ∀ a, Issued lib a → Isolation.apart EliminationTags.chosen a := by
    rintro _ ⟨_,_,rfl⟩
    rfl
  have safeMode := NamedContainer.levels M Δ (fun a h => (safe a h).ordinary)
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have past : From (Issued lib) ⟨_,ctx,
      EliminationTags.ask .earlier (describe revision imp policy)⟩ ↔ revision = .v436 :=
    (from_iff I _).trans (EliminationTags.derives_iff noParameters M I outside
      (fun a h => (safeMode a h).2.2.2) .earlier _ _ _)
  have owner : From (Issued lib) ⟨_,ctx,RecordSources.named g c⟩ ↔ c = constant group :=
    RecordOpening.name_iff (fun a h => (clean a h).opening)
      (fun a h => (noLocals a h).opening) _ _ _ _
  rw [RecordPermission.select_iff noParameters M clean noLocals base member, sortEq, modeEq,
    owner, past, large_iff M Δ safe scope]

end IssuedRecord
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
