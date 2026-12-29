module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleProducts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IffQuestions

/-!
# Projection questions after publication of equivalence

Use two syntactically different closed propositions, each witnessed
by an identity function. The forward and backward fields are different
constant maps. Either field and the rebuilt record are accepted after
any ordered schedule containing the publication. The next ordinal
cannot be a field of an equivalence record.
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
open SelectedSpine (Host)
open TypeGeneration (Proposition)
open EquivalenceRecord (carrier built implies)

namespace EquivalenceRecord

abbrev nothing := Expr.forallE (.sort .zero) (.bvar 0)
abbrev identity (A : Expr) := Expr.lam A (.bvar 0)
abbrev fixedMap (A v : Expr) := Expr.lam A v.lift
abbrev firstType := implies nothing nothing
abbrev secondType := implies firstType firstType
abbrev toSecond := fixedMap firstType (identity firstType)
abbrev toFirst := fixedMap secondType (identity nothing)
abbrev exampleRecord := built firstType secondType toSecond toFirst

variable {t : Theory} {U : Nat} {A B v : Expr}

theorem nothing_type : Proposition t U .safe [] nothing := by
  have sort : Revision.Derives t U .safe [] (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
    .sortDF trivial trivial rfl
  have domain : Revision.Derives t U .safe [.cdecl (.sort .zero)] (.bvar 0) (.bvar 0) (.sort .zero) :=
    .bvar .zeroC
  exact .defeqDF (.sortDF (by exact ⟨trivial,trivial⟩) trivial
    (Lean4Lean.VLevel.imax_eq_zero.mpr rfl)) (.forallEDF sort domain)

theorem identity_type (typed : Proposition t U .safe [] A) :
    Revision.Derives t U .safe [] (identity A) (identity A) (implies A A) :=
  .lamDF typed (.bvar .zeroC)

theorem fixed_map (closed : EnvClosed t.visible t.equations) (typed : Proposition t U .safe [] A)
    (value : Revision.Derives t U .safe [] v v B) :
    Revision.Derives t U .safe [] (fixedMap A v) (fixedMap A v) (implies A B) :=
  .lamDF typed (value.weak closed _)

theorem given_maps (closed : EnvClosed t.visible t.equations) :
    Proposition t U .safe [] firstType ∧ Proposition t U .safe [] secondType ∧
    Revision.Derives t U .safe [] toSecond toSecond (implies firstType secondType) ∧
    Revision.Derives t U .safe [] toFirst toFirst (implies secondType firstType) := by
  have a : Proposition t U .safe [] firstType := implication_type closed nothing_type nothing_type
  have b := implication_type closed a a
  exact ⟨a,b,fixed_map closed a (identity_type a),fixed_map closed b (identity_type nothing_type)⟩

end EquivalenceRecord

namespace BranchSchedule

noncomputable section

open EquivalenceRecord (firstType secondType toSecond toFirst exampleRecord)
open Ordinary (params context)
open NameCoverage (Active)

variable {N : Type} [DecidableEq N] {xs : List Command} {f : Key → N}
    (M : Places N) (D : Index N) (assigned : Labels D f xs)
    (large : Bool) (good : ordered [] xs = true) {U : Nat} {x y A : Expr}
include assigned good

theorem question_of_comparison (F : Host N)
    (typed : Revision.Derives (finalTheory large xs) U .safe [] x y A) :
    Question M D f large xs U x y A F := by
  rw [Question,exported_names large good]
  obtain ⟨a,b,w,wa,wb,ww,all⟩ := canonical_words M D assigned good large
    (P := Active (finalTheory large xs)) (.start (fun _ => rfl)) .initial typed
  exact ⟨a,b,w,wa,wb,ww,all F⟩

theorem written_fields (used : Entry.standard .equivalence ∈ published xs)
    (U : Nat) (F : Host N) :
    let query := fun x y A => Question M D f large xs U x y A F
    query (.proj iffName 0 exampleRecord) toSecond (implies firstType secondType) ∧
    query (.proj iffName 1 exampleRecord) toFirst (implies secondType firstType) ∧
    query exampleRecord (RecordEta.expansion iffName iffIntroName [] [firstType,secondType] exampleRecord 2)
      (carrier firstType secondType) := by
  have history := (library large good).2.1
  have current := history.valid.revision
  have closed := history.valid.hidden
  have installed := iff_installed large good used
  obtain ⟨grant,eta⟩ := grants large good used
  obtain ⟨a,b,left,right⟩ := EquivalenceRecord.given_maps (U := U) closed
  obtain ⟨obj,one,two⟩ := EquivalenceRecord.projections current closed installed grant a b left right
  exact ⟨question_of_comparison M D assigned large good F one,
    question_of_comparison M D assigned large good F two,question_of_comparison M D assigned large good F
      (EquivalenceRecord.reconstruct current closed installed grant a b eta obj)⟩

theorem no_extra_field (coherent : SpineConditions large xs U) (F : Host N) (x y A : Expr)
    {i : Nat} (outside : 2 ≤ i) :
    ¬ Question M D f large xs U (.proj iffName i x) y A F :=
  fun seen => invalid_field large good (P := Active (finalTheory large xs)) .initial (.inr outside)
    ((question M D assigned large good coherent _ _ _ F).mp seen)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
