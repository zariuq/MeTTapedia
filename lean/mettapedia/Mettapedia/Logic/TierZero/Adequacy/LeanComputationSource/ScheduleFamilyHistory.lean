module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleContinuation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSeed
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicConsequences

/-!
# A public extension after interleaved questions

Every assignment passing the reference constructor tests gives
an admissible request with the original source line. All generated
equations are typed. The published library has exactly the records
and active rules of the submitted group even when the supplied
field labels differ from the inferred ones.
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
open Revision.Layout (Request)
open SelectedSpine (Host)
open Execution (Checks)
open OriginalArticle (Steps)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits Builds)
open FamilyRecords (annotateRequest)
open FamilyReading (Format Assigned)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N}
    {xs : List Command} {large : Bool} {ss : Steps N .open} {attempts : List Trial}
    {S : Files.Says N} {j : N}
    {r : Request} {a : Features} {flags : List Features} {F : Host N}

open TypeGeneration (ShapeLaws SortsApart)
open FamilyReading (Seed)
open PublicPage (Page)

theorem Trials.outputs (input : Trials M D f large xs ss attempts) :
    after [] ss = after [] (article f large xs) := by
  induction input with
  | start => rfl
  | extend _ _ ih =>
    rw [article_append,NameTransport.after_append,
      NameTransport.after_append,ih]
  | ask _ _ ih =>
    rw [NameTransport.after_append,ih]
    rfl

omit [DecidableEq N] in
theorem assignment_consequences {R : CoreReadback.Book N r.d.uvars}
    {reader : ReadbackScope.Reader N r.d.uvars R.names} {P : _root_.Lean.Name → Prop}
    (fmt : Format r a flags) (written : FamilyReading.Printed r R a S)
    (book : MixedReadback.Correspondence R reader) (safe : R.safety = .safe)
    (prior : FamilyReading.Prefix R.theory) (free : PublicationOrder.Vacant R.theory (.family r))
    (seed : 1 < r.d.norig → Seed r.d.uvars r.d.params.reverse r.d.resultLevel)
    (ok : TypeGeneration.Generation R.theory .safe)
    (laws : ShapeLaws R.theory r.d.uvars .safe P) (apart : SortsApart R.theory r.d.uvars)
    (held : ∃ pick, Assigned R.theory r.d a pick)
    (clear : j ∉ R.old.map Prod.fst) (used : Execution.Uses F .open R.old S) :
    ∀ pick, Assigned R.theory r.d a pick →
      Admits .standard R.theory (.family (annotateRequest pick r)) ∧
      (∀ df ∈ (annotateRequest pick r).computations,
        Theory.RuleTyped (Revision.signature R.theory (annotateRequest pick r)) df) ∧
      ∃ page : Page R.places (FamilyReading.stage R.theory (annotateRequest pick r)) .v438 (annotateRequest pick r),
        page.src = R.root ∧ page.line = S ∧ page.flags = a ∧
          PublicExtension.Consequences page j R.old := by
  have supply := fun h => (seed h).supplies prior.valid
  have index := FamilyReading.assigned_indices safe fmt written book prior free supply
    ok (.of_laws laws) apart held
  intro pick fits
  have admitted := FamilyReading.as_assigned safe fmt written book prior free supply index fits .standard
  exact ⟨admitted,(LeanDeclarations.Revised.family_iff.mp admitted).2,
    FamilyReading.page (written.relabel pick fmt.records.marked) book safe clear used
      prior.valid prior.names fmt.records.safe fmt.records.marked admitted⟩

variable (input : Trials M D f large xs ss attempts) (assigned : Labels D f xs)
    (ready : ∀ a ∈ attempts, Trial.ready large a)
    (written : FamilyReading.Printed r (opening M D f large xs r.d.uvars) a S)
    (fmt : Format r a flags) (name : D.refer j = r.d.typeName 0)
    (unused : ∀ ci ∈ r.records, ¬ exportedNames xs ci.name)
    (seed : 1 < r.d.norig → Seed r.d.uvars r.d.params.reverse r.d.resultLevel)
    (laws : ordered [] xs = true →
      ShapeLaws (finalTheory large xs) r.d.uvars .safe (exportedNames xs))
    (apart : ordered [] xs = true → SortsApart (finalTheory large xs) r.d.uvars)
    (run : Checks F .open [] (ss ++ [.publish j S]))
include input assigned ready written fmt name unused seed laws apart run

theorem Trials.every_assignment :
    let t := finalTheory large xs
    (∃ pick, Assigned t r.d a pick) ∧
    ∀ pick, Assigned t r.d a pick →
      Admits .standard t (.family (annotateRequest pick r)) ∧
      (∀ df ∈ (annotateRequest pick r).computations,
        Theory.RuleTyped (Revision.signature t (annotateRequest pick r)) df) ∧
      ∃ page : Page M (FamilyReading.stage t (annotateRequest pick r)) .v438 (annotateRequest pick r),
        page.src = (directory f large xs D).book.scope M r.d.uvars ∧ page.line = S ∧ page.flags = a ∧
          PublicExtension.Consequences page j (after [] ss) := by
  have coherent (good : ordered [] xs = true) := SpineConditions.of_shape_laws good (laws good)
  obtain ⟨priorRun,_,held⟩ :=
    (input.group assigned ready written fmt name unused coherent F).mp run
  have good := (reference large).mp priorRun
  have prior := prior large good
  have free := (unused_family large good).mp unused
  have book := correspondence M D assigned good large (coherent good) 0
  rw [opening_eq large good] at written
  have lastRun := ((split_checks M _ _).mp run).2
  rw [input.outputs] at lastRun ⊢
  cases lastRun with
  | publish clear _ used _ _ =>
    exact ⟨held,assignment_consequences fmt written book rfl prior free seed
      (generation large good) (laws good) (apart good) held clear used⟩

theorem Trials.group_history :
    Builds .standard (Revision.addFamily (finalTheory large xs) r)
      ((collected large xs).publish (finalTheory large xs) (.family r)) := by
  obtain ⟨⟨pick,fits⟩,all⟩ :=
    input.every_assignment assigned ready written fmt name unused seed laws apart run
  have earlier := (RelativeSelection.split M (old := []) List.nodup_nil run).1
  have good := (reference large).mp ((input.agreement assigned ready F).mp earlier).1
  exact FamilyAdmission.extend (library large good).1
    ((FamilyAdmission.admissible (prior large good).valid).mp (all pick fits).1)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
