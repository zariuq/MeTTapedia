module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldAnswers
public import Mettapedia.Languages.Lean.Spec.BatchNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Parallel selection with the earlier projection disciplines

The full client library is preserved through the argument. Each worker
can use the prefix and all the earlier declarations of its own article.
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

namespace HistoricalContributions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OriginalArticle (Steps)
open DeclarationOrder (after)
open Articles (Policy publishing)
open ConstructorArticle (Input)
open EarlierPublication (Records)
open FormationSpine (Header)
open Files (Names)
open Ordinary (params)
open DeclaredFeatures (recTy)
open _root_.Lean (Name)
open Spec (Revision AxiomPolicy ConstInfo Env ProjGuardPolicy TypedEnvExt)
open Spec.Revision.Layout (Request)
open Spec.ConstructorFormation (Pattern)
open Spec.FamilyDomains (InhabitedSort)
open Spec.LibraryMerge (collect)
open FirstPublication (Evidence)
open ComputedArticles (Prefix)
open RelativeArticle (Host)
open UnseenValues (AlikeLists)
open Execution (Checks)

variable {N : Type} [DecidableEq N] {α : AxiomPolicy} {pg : ProjGuardPolicy}
    {x : Spec.LibraryMerge.State} {F : Host N}
    (src : Prefix N α)

structure Part where
  steps : Steps N src.policy
  entries : List ConstInfo
  laws : List Spec.Equation

def prior (x : Spec.LibraryMerge.State) : Spec.LibraryMerge.State :=
  (src.constants.foldl Env.extend x.1,x.2)

variable {src}

def target (base : Spec.LibraryMerge.State) (job : Part src) : Spec.LibraryMerge.State :=
  (job.entries.foldl Env.extend base.1,fun e => base.2 e ∨ e ∈ job.laws)

variable (src)

/-- The earlier editions select field levels in the actual context
of their binders. A public family contributes its exported records
and all of its equations. Ordinary work contributes no equations. -/
inductive Contribution (pg : ProjGuardPolicy) (x : Spec.LibraryMerge.State) : Part src → Prop
  | ordinary {ss : Steps N src.policy} {cs : List ConstInfo}
      {G : Host N} {short : DeclarationOrder.Library N}
      (same : AlikeLists (after [] src.statements) short)
      (file : ArticleEncoding.File src.env src.external src.refer src.policy ss cs)
      (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
      (run : Checks G src.policy short ss) :
      Contribution pg x ⟨ss,cs,[]⟩
  | family {ss : Steps N src.policy} {cs : List ConstInfo}
      {G : Host N} {short : DeclarationOrder.Library N}
      (same : AlikeLists (after [] src.statements) short)
      (file : ArticleEncoding.File src.env src.external src.refer src.policy ss cs)
      (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
      (r : Request) {Δ : List (Ty H Empty)}
      {h : Header (Names N) (params r.d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
      {l : T (Names N) (params r.d.uvars) level} {recursion : T (Names N) (params r.d.uvars) recTy}
      {e : T (Names N) (params r.d.uvars) EquationPermission.elimination} {first : N}
      (input : Input src.env src.external src.refer r.d h members)
      (direct : ∀ q ∈ r.d.ctors, Pattern r.d q.2)
      (seed : 1 < r.d.norig →
        InhabitedSort ((Revision.Theory.legacy pg x.1 x.2).append (src.constants ++ cs))
          .safe r.d.uvars r.d.params.reverse r.d.resultLevel)
      (records : Records ((src.constants ++ cs).foldl Env.extend x.1) r)
      (run : Checks G src.policy short
        (ss ++ [.publish first (HeaderArticle.block l e recursion h members)]))
      (extra : Evidence src.M G src.env src.policy (src.statements ++ ss) r.d h)
      (asked : FieldAnswers.Asked src.M G (after [] (src.statements ++ ss)) src.env r.d h) :
      Contribution pg x ⟨ss ++ [.publish first (HeaderArticle.block l e recursion h members)],
        cs ++ r.records,Spec.Block.blockEqns r.d false⟩

variable {src} {part : Part src}

theorem sound (ready : Spec.OrdinaryProducts.Ready (.legacy pg x.1 x.2))
    (free : ∀ c, x.1.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements) (worker : Contribution src pg x part) :
    Checks F src.policy (after [] src.statements) part.steps ∧
    Spec.BatchNames.Fresh (prior src x).1 part.entries ∧
    TypedEnvExt true pg α (prior src x) (target (prior src x) part) := by
  have ordered := RelativeSelection.ordered_after (old := []) List.nodup_nil head
  cases worker with
  | @ordinary ss cs G short same file permitted run =>
    have data := (RelativeArticle.follow src (t := .legacy pg x.1 x.2)
      free head same file permitted run).2.2.1
    refine ⟨RelativeSelection.move src.M ordered same run,⟨Spec.OrdinaryHistory.fresh data,
      Spec.OrdinaryHistory.distinct data⟩,?_⟩
    have eq : (fun e => x.2 e ∨ e ∈ ([] : List Spec.Equation)) = x.2 := by funext e; simp
    rw [target,prior,eq]
    exact Spec.OrdinaryHistory.earlier data
  | @family ss cs G short same file permitted r Δ h members l recursion e first
      input direct seed records run extra asked =>
    have work := RelativeSelection.move src.M (G := F) ordered same run
    have old : Checks G src.policy [] src.statements :=
      RelativeSelection.move src.M (old := []) List.nodup_nil (RelativeSelection.same []) head
    have all := (RelativeSelection.depends src.M (old := []) List.nodup_nil old same).mpr run
    rw [← List.append_assoc] at all
    have done := (FieldAnswers.earlier ready src.faithful src.distinct free src.compatible
      (List.forall_mem_append.mpr ⟨src.permitted,permitted⟩)
      (MixedPublication.concat src.file file) input direct seed records all extra asked).1
    have seq := (RelativeArticle.follow src (t := .legacy pg x.1 x.2) free head
      (RelativeSelection.same _) file permitted (RelativeSelection.split src.M ordered work).1).2.2.1
    rw [List.foldl_append] at records done
    refine ⟨work,(Spec.BatchNames.append _ _).mpr
      ⟨⟨Spec.OrdinaryHistory.fresh seq,Spec.OrdinaryHistory.distinct seq⟩,records.fresh,records.distinct⟩,?_⟩
    have step := done.legacy
    rw [records.safe] at step
    rw [target,List.foldl_append]
    exact .step (Spec.OrdinaryHistory.earlier seq) step


variable {X Y : List (Part src)}

abbrev source (workers : List (Part src)) : Steps N src.policy :=
  (workers.map Part.steps).flatten

def Compatible (workers : List (Part src)) :=
  ((workers.map Part.steps).flatMap Independent.writes).Nodup ∧
  (workers.flatMap fun i => i.entries.map ConstInfo.name).Nodup

theorem prepared (ready : Spec.OrdinaryProducts.Ready (.legacy pg x.1 x.2))
    (free : ∀ c, x.1.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src pg x item) :
    (∀ work ∈ X.map Part.steps, Checks F src.policy (after [] src.statements) work) ∧
    (Spec.LibraryMerge.Independent true pg α (prior src x) (X.map (target (prior src x))) ↔
      (X.flatMap fun i => i.entries.map ConstInfo.name).Nodup) := by
  have each := fun i m => sound ready free head (workers i m)
  constructor
  · intro _ m
    obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp m
    exact (each entry hit).1
  · exact Spec.BatchNames.criterion Part.entries (target (src := src) (prior src x))
      (fun _ _ => rfl) (fun i m => (each i m).2.1) (fun i m => (each i m).2.2)

theorem criterion (ready : Spec.OrdinaryProducts.Ready (.legacy pg x.1 x.2))
    (free : ∀ c, x.1.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src pg x item) :
    (Checks F src.policy [] (src.statements ++ source X) ∧
      Spec.LibraryMerge.Independent true pg α (prior src x) (X.map (target (prior src x)))) ↔
        Compatible X := by
  obtain ⟨localJobs,accepted⟩ := prepared ready free head workers
  refine and_congr ?_ accepted
  exact (RelativeSelection.depends src.M (G := F) (old := []) List.nodup_nil head
    (RelativeSelection.same _)).trans (Independent.together localJobs)

/-- For either earlier projection guard the actual publications are
admitted from the original base. The final equations and constant
records are accounted for in both directions. -/
theorem schedule (ready : Spec.OrdinaryProducts.Ready (.legacy pg x.1 x.2))
    (free : ∀ c, x.1.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src pg x item)
    (unique : Compatible X) (order : X.Perm Y)
    (C : GuardedPremises.Interpretation (Names N)) :
    let base := prior src x
    let final := collect base (X.map (target base))
    Checks F src.policy [] (src.statements ++ source Y) ∧
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked src.policy.term
        ((publishing N src.policy).articleOf (src.statements ++ source Y))⟩ ∧
    final = collect base (Y.map (target base)) ∧
    TypedEnvExt true pg α x final ∧
    (∀ n ci, final.1.lookup n = some ci ↔ base.1.lookup n = some ci ∨
      ∃ item ∈ X, (target base item).1.lookup n = some ci) ∧
    ∀ df, final.2 df ↔ x.2 df ∨ ∃ item ∈ X, df ∈ item.laws := by
  obtain ⟨localJobs,accepted⟩ := prepared ready free head workers
  have prior_ok := (ArticleEncoding.sequence (t := .legacy pg x.1 x.2)
    src.faithful src.distinct free src.compatible src.permitted src.file head).1
  have all := (Independent.any_order localJobs (order.map Part.steps)).mp
    ((Independent.together localJobs).mpr unique.1)
  have joined := RelativeSelection.splice src.M (old := []) List.nodup_nil head all
  have batch := accepted.mpr unique.2
  refine ⟨joined,(Execution.article F src.M C joined).2,
    Spec.LibraryMerge.schedule batch (order.map _),
    (Spec.OrdinaryHistory.earlier prior_ok).trans (Spec.LibraryMerge.publish batch),?_,?_⟩
  · intro n ci
    rw [Spec.LibraryMerge.read batch]
    refine or_congr_right ?_
    constructor
    · rintro ⟨_,mem,fact⟩
      obtain ⟨item,hit,rfl⟩ := List.mem_map.mp mem
      exact ⟨item,hit,fact⟩
    · rintro ⟨item,hit,fact⟩
      exact ⟨_,List.mem_map_of_mem hit,fact⟩
  · intro df
    rw [Spec.LibraryMerge.equation]
    constructor
    · rintro (original | ⟨_,mem,fact⟩)
      · exact .inl original
      obtain ⟨item,hit,rfl⟩ := List.mem_map.mp mem
      exact fact.imp_right fun law => ⟨item,hit,law⟩
    · rintro (original | ⟨item,hit,fact⟩)
      · exact .inl original
      exact .inr ⟨_,List.mem_map_of_mem hit,.inr fact⟩

end HistoricalContributions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
