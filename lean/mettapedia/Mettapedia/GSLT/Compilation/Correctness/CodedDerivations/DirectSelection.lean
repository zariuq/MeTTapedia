module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms

/-!
# Constructing a direct application in a chosen part of a program

A clause with no local premises may still take higher-order arguments.
Its use needs actual values of the specified sorts in the current
context. A successful construction supplies a judgment, even if the
goal was originally specified as a tree with no intrinsic typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DirectSelection

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Site readings)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects)

variable {H : Sorts} {d : Declarations H} {U : Type} {B : Frame (objects d U)}
    (F : FormerPlaces H) (X : Places U) (M : Places B.Names)
    {D : Query (table (declared d.judgments) (claims H)) B → Prop}
    {Γ : List (Ty H U)} {c : InferenceCode} {ps : List Nat} {cs : List InferenceCode}

theorem direct (read : (readings d).isOk = true)
    (codes : (found d).map (clauseOf F) = cs) (inside : ∀ i ∈ ps, i < d.rules.length)
    (member : c ∈ part cs ps) (plain : c.isPlain = true)
    (closed : (pageOf (withRules d (part d.rules ps))).Closed B D)
    (hs : Facts (table (declared d.judgments) (claims H)) B Γ) :
    let N := provedNumbers F d.constructors d.judgments
    ForValues N X M Γ (fun vs => (∀ p ∈ c.premises, Has N X M D hs (instanceOf [] vs 0 p.judgment)) →
      Has N X M D hs (instanceOf [] vs 0 c.conclusion)) (c.unknowns.map (fieldAt [])) := by
  let k := withRules d (part d.rules ps)
  have found := (codes_part read inside F codes).symm ▸ member
  have accepted := readings_found (accepted_part read inside)
  have kept : c.KeptBy (provedNumbers F d.constructors d.judgments) X M (Recorded D) :=
    ((closed_text_iff (d := k) (F := F) (X := X) (M := M) accepted).mp closed).2 c found
  obtain ⟨r,there,same⟩ := List.mem_map.mp found
  obtain ⟨s,rfl⟩ := (reading_mem accepted r).mp there
  exact InferenceCode.KeptBy.has (K := (pageOf k).proving) (s := s)
    (@kept) (same ▸ codeOfSite F s) plain hs

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DirectSelection
