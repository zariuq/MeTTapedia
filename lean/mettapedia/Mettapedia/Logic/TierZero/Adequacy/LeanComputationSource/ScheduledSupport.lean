module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedOccurrences
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleGeneration

/-!
# Every typed dependency names a scheduled publication

A constant's declared signature locates its source address, including
the address of a recursor. The record and literal observations use
the independently recovered projection and numeral owners.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open FamilyFormation.WrittenOut (T)
open Files (Names)
open Ordinary (params context)
open CodedDerivations (Places)
open UnseenValues (expr)
open Mettapedia.Languages.Lean.Spec

namespace BranchSchedule

noncomputable section

open DeclarationOrder (after)
open PrintedNames (used Supported)
open NameCoverage (Active)

variable {N : Type} [DecidableEq N] {xs : List Command} {f : Key → N}
    (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
    (large : Bool)

include one good

theorem supported (U : Nat) :
    Supported ((after [] (article f large xs)).map Prod.fst) (finalTheory large xs) U .safe
      ((directory f large xs D).book.scope M U) := by
  let R := account M D f large xs U
  have history := (library large good).2.1
  have entry := entries M D one good large U
  have present {e : Entry} (member : e ∈ published xs) :
      f (key e) ∈ (after [] (article f large xs)).map Prod.fst :=
    List.mem_map_of_mem (present_line [] f large member)
  refine ⟨by nofun,PrintedNames.level_names M U,?_,?_,?_,?_⟩
  · intro n ls ci hit
    obtain ⟨a,v,_,seen,_⟩ := MixedHeaders.announce (R := R)
      history.valid.hidden entry (hs := context N U) (.start (fun _ => rfl)) hit
    exact PrintedNames.signature_used _ M U n ls seen
  · intro n enabled
    obtain ⟨member,rfl⟩ := fields large good (.inl enabled)
    have whereAt := EquivalenceRecord.location (listed large D [] one good member).found M U
    rw [whereAt.field]
    exact ⟨List.cons_subset.mpr ⟨present member,List.nil_subset _⟩,rfl⟩
  · intro hit n
    have member := natural_entry large good hit
    have printed := (PrintedNames.initial M (directory f large xs D).book.names U).value (.natVal n)
    change used (((directory f large xs D).book.scope M U).literalAt (.natVal n)) =
      [(directory f large xs D).route.numbers] at printed
    rw [printed,directory,numbers f D large member]
    exact List.cons_subset.mpr ⟨present member,List.nil_subset _⟩
  · intro rev
    cases history.valid.revision.symm.trans rev

theorem typed_support {U : Nat} {x A : Expr} {w : T (Names N) (params U) expr}
    (typed : Revision.Derives (finalTheory large xs) U .safe [] x x A)
    (word : ((directory f large xs D).book.scope M U).write x = some w) :
    used w ⊆ (after [] (article f large xs)).map Prod.fst :=
  (supported M D one good large U).typed (generation large good) (P := Active (finalTheory large xs))
    .initial typed word

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
