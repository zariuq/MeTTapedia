module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelativeArticle
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Collaborative publication in two name spaces

Each worker contributes an ordered sequence over a shared earlier
library. A family is one source publication but can reserve many
reference names, including those of its constructors and recursors.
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

namespace MixedPublication

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OriginalArticle (Steps)
open DeclarationOrder (after)
open Articles (Policy publishing)
open ArticleEncoding (Vocabulary Faithful)
open ConstructorArticle (Input)
open FamilyAdmission (Records)
open FormationSpine (Header)
open Files (Names)
open Ordinary (params)
open DeclaredFeatures (recTy)
open LeanDeclarations.Revised (Admits Builds Library collect)
open _root_.Lean (Name)
open Spec (Revision AxiomPolicy InductDecl Features ConstInfo)
open Spec.Revision (History addFamily)
open Spec.Revision.Layout (Request)
open Spec.FieldUniverses (Assignment group)
open Spec.FamilyRecords (annotateRequest)
open Spec.ConstructorFormation (Pattern)
open Spec.FamilyDomains (InhabitedSort)
open Spec.Revision.Core (Event result)
open IndependentFamilies (Sequence)
open CollectedFamilies (Justified Together)
open FirstPublication (mode Evidence)
open ComputedArticles (Prefix)
open RelativeArticle (Host)
open UnseenValues (AlikeLists)
open Execution (Checks)

variable {N : Type} [DecidableEq N] {α : AxiomPolicy} {t : Revision.Theory} {lib : Library}
    {p : Policy} {env : Vocabulary N} {external : Name → N} {refer : N → Name}
    {ss us : Steps N p} {cs ds : List ConstInfo}

theorem concat (left : ArticleEncoding.File env external refer p ss cs)
    (right : ArticleEncoding.File env external refer p us ds) :
    ArticleEncoding.File env external refer p (ss ++ us) (cs ++ ds) := by
  induction left with
  | empty => exact right
  | require claim _ ih => exact .require claim ih
  | publish name claim _ ih => exact .publish name claim ih

variable (src : Prefix N α)

/-- The two projections are the operations in the source language and
the records they should contribute to the reference library. -/
abbrev Part := Steps N src.policy × List Event

/-- A worker sees a possibly shortened copy of the common prefix.
The worker's ordinary declarations may depend on one another and the
prefix. A final public inductive family may use all those declarations.
No reference-side admission judgment is an input. -/
inductive Contribution (t : Revision.Theory) : Part src → Prop
  | ordinary {ss : Steps N src.policy} {cs : List ConstInfo}
      {G : Host N} {short : DeclarationOrder.Library N}
      (same : AlikeLists (after [] src.statements) short)
      (file : ArticleEncoding.File src.env src.external src.refer src.policy ss cs)
      (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
      (run : Checks G src.policy short ss) :
      Contribution t (ss,cs.map Event.constant)
  | family {ss : Steps N src.policy} {cs : List ConstInfo}
      {G : Host N} {short : DeclarationOrder.Library N}
      (same : AlikeLists (after [] src.statements) short)
      (file : ArticleEncoding.File src.env src.external src.refer src.policy ss cs)
      (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
      (r : Request) {Δ : List (Ty H Empty)}
      {h : Header (Names N) (params r.d.uvars) Δ} {members : List (InductiveFiles.Family (Names N) Δ)}
      {l : T (Names N) (params r.d.uvars) level} {recursion : T (Names N) (params r.d.uvars) recTy}
      {a : Features} {flags : List Features} {first : N}
      (input : Input src.env src.external src.refer r.d h members)
      (direct : ∀ q ∈ r.d.ctors, Pattern r.d q.2)
      (seed : 1 < r.d.norig → InhabitedSort (t.append (src.constants ++ cs)) .safe
        r.d.uvars r.d.params.reverse r.d.resultLevel)
      (records : Records (t.append (src.constants ++ cs)) r a flags)
      (shapes : Spec.FeatureShape.Header r.d a r.d.types (a::flags))
      (run : Checks G src.policy short
        (ss ++ [.publish first (HeaderArticle.block l (mode N r.d.uvars a) recursion h members)]))
      (extra : Evidence src.M G src.env src.policy (src.statements ++ ss) r.d h) :
      Contribution t (ss ++ [.publish first (HeaderArticle.block l (mode N r.d.uvars a) recursion h members)],
        cs.map Event.constant ++ [.family r])

variable {src} {F : Host N} {part : Part src}

/-- Both readings start at the common prefix. In particular the
reference sequence uses the exported records, even for an indexed
family whose internal field levels had to be reconstructed. -/
theorem sound (initial : Builds α t lib) (ready : Spec.OrdinaryProducts.Ready t)
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements) (worker : Contribution src t part) :
    Checks F src.policy (after [] src.statements) part.1 ∧
    Justified α (t.append src.constants) part.2 := by
  have distinct := RelativeSelection.ordered_after (old := []) List.nodup_nil head
  cases worker with
  | ordinary same file permitted run =>
    have data := RelativeArticle.revised src initial free head same file permitted run
    exact ⟨RelativeSelection.move src.M distinct same run,data.2.1⟩
  | @family ss cs G short same file permitted r Δ h members l recursion a flags first
      input direct seed records shapes run extra =>
    refine ⟨RelativeSelection.move src.M distinct same run,?_⟩
    have old : Checks G src.policy [] src.statements :=
      RelativeSelection.move src.M (old := []) List.nodup_nil (RelativeSelection.same []) head
    have all := (RelativeSelection.depends src.M (old := []) List.nodup_nil old same).mpr run
    rw [← List.append_assoc] at all
    obtain ⟨prior,⟨pick,_,admit⟩,_⟩ := FirstPublication.article initial ready
      src.faithful src.distinct free src.compatible
      (List.forall_mem_append.mpr ⟨src.permitted,permitted⟩)
      (concat src.file file) input direct seed records shapes all extra
    have ok : Sequence α t (((src.constants ++ cs).map Event.constant) ++
        [.family (annotateRequest pick r)]) := by
      refine Sequence.split.mpr ⟨ComputedArticles.start prior,?_⟩
      rw [ComputedArticles.prefix_result]
      exact .next admit .empty
    rw [List.map_append,List.append_assoc] at ok
    have tail := (Sequence.split.mp ok).2
    rw [ComputedArticles.prefix_result] at tail
    exact ⟨_,CollectedFamilies.append (CollectedFamilies.original _)
      (.cons (.fields pick r) .nil),tail⟩


variable {X Y : List (Part src)}

abbrev source (workers : List (Part src)) : Steps N src.policy :=
  (workers.map Prod.fst).flatten

abbrev events (workers : List (Part src)) : List Event :=
  (workers.map Prod.snd).flatten

/-- Within each namespace include all the names, counting occurrences.
Two publications of the same declaration conflict even if the proofs agree. -/
def Compatible (t : Revision.Theory) (workers : List (Part src)) :=
  ((workers.map Prod.fst).flatMap Independent.writes).Nodup ∧
  (IndependentFamilies.names (t.append src.constants) (events workers)).Nodup

theorem prepared (initial : Builds α t lib) (ready : Spec.OrdinaryProducts.Ready t)
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src t item) :
    (∀ work ∈ X.map Prod.fst, Checks F src.policy (after [] src.statements) work) ∧
    ∀ work ∈ X.map Prod.snd, Justified α (t.append src.constants) work := by
  constructor
  · intro _ m
    obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp m
    exact (sound initial ready free head (workers entry hit)).1
  · intro _ m
    obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp m
    exact (sound initial ready free head (workers entry hit)).2

theorem base (initial : Builds α t lib) (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements) :
    Builds α (t.append src.constants) (ArticleReplay.install lib src.constants) :=
  ArticleReplay.generated (ArticleEncoding.sequence src.faithful src.distinct
    free src.compatible src.permitted src.file head).1 initial

/-- No positive branch test needs to be repeated at a sibling.
Precisely the two name checks decide whether both readings compose. -/
theorem criterion (initial : Builds α t lib) (ready : Spec.OrdinaryProducts.Ready t)
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src t item) :
    (Checks F src.policy [] (src.statements ++ source X) ∧
      Justified α (t.append src.constants) (events X)) ↔ Compatible t X := by
  have valid := (base initial free head).exact_library.1.valid
  obtain ⟨left,right⟩ := prepared initial ready free head workers
  constructor
  · rintro ⟨all,done⟩
    exact ⟨(Independent.together left).mp
      (RelativeSelection.split src.M (old := []) List.nodup_nil all).2,
      (done.access valid).1⟩
  · rintro ⟨localNames,globalNames⟩
    exact ⟨RelativeSelection.splice src.M (old := []) List.nodup_nil head
        ((Independent.together left).mpr localNames),
      (CollectedFamilies.merge valid ⟨globalNames,right⟩).1⟩

/-- Any arrival order yields a derivation of the corresponding source
article and the same reference theory. The storage list is free to follow
the arrival order. The exact set of observations includes features and
equation origins as well as declarations. -/
theorem schedule (initial : Builds α t lib) (ready : Spec.OrdinaryProducts.Ready t)
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src t item)
    (unique : Compatible t X) (order : X.Perm Y)
    (C : GuardedPremises.Interpretation (Names N)) :
    let prior := t.append src.constants
    let final := result prior (events X)
    Checks F src.policy [] (src.statements ++ source Y) ∧
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[],[],Articles.checked src.policy.term
        ((publishing N src.policy).articleOf (src.statements ++ source Y))⟩ ∧
    final = result prior (events Y) ∧
    Builds α final (collect prior (ArticleReplay.install lib src.constants) (events Y)) ∧
    ∀ q, FamilySchedules.Holds final q ↔ FamilySchedules.Holds prior q ∨
      ∃ item ∈ X, FamilySchedules.Holds (result prior item.2) q := by
  have before := base initial free head
  have ok := before.exact_library.1.valid
  obtain ⟨left,right⟩ := prepared initial ready free head workers
  have all := (Independent.any_order left (order.map Prod.fst)).mp
    ((Independent.together left).mpr unique.1)
  have joined := RelativeSelection.splice src.M (old := []) List.nodup_nil head all
  have together : Together α (t.append src.constants) (X.map Prod.snd) := ⟨unique.2,right⟩
  have same := CollectedFamilies.order_invariant ok together (order.map Prod.snd)
  have built := (CollectedFamilies.merge ok (together.permute (order.map Prod.snd))).1.builds before
  refine ⟨joined,(Execution.article F src.M C joined).2,same,same.symm ▸ built,?_⟩
  intro q
  rw [(CollectedFamilies.merge ok together).2]
  refine or_congr_right ?_
  constructor
  · rintro ⟨_,mem,fact⟩
    obtain ⟨item,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨item,hit,fact⟩
  · rintro ⟨item,hit,fact⟩
    exact ⟨_,List.mem_map_of_mem hit,fact⟩


/-- Installation on a library which grew while the workers were busy.
Source names and reference entries are distinct observations. Publication
can fail on either side. The original jobs need not be run again. -/
theorem reuse {now : DeclarationOrder.Library N} {u : Revision.Theory} {later : Library}
    (initial : Builds α t lib) (ready : Spec.OrdinaryProducts.Ready t)
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Checks F src.policy [] src.statements)
    (workers : ∀ item ∈ X, Contribution src t item) (unique : Compatible t X)
    (keep : after [] src.statements ⊆ now) (more : Revision.Grows (t.append src.constants) u)
    (current : Builds α u later) :
    (Checks F src.policy now (source X) ∧ Justified α u (events X)) ↔
      (Independent.writes (source X)).Disjoint (now.map Prod.fst) ∧
      ∀ e ∈ events X, PublicationOrder.Vacant u e := by
  obtain ⟨all,done⟩ := (criterion initial ready free head workers).mpr unique
  have work := (RelativeSelection.split src.M (old := []) List.nodup_nil all).2
  have valid := (base initial free head).exact_library.1.valid
  exact and_congr (Independent.rebase work keep)
    (CollectedFamilies.rebase valid done more current.exact_library.1.valid)

/-- Even two different source labels can describe jobs which reserve
a common constructor or recursor in the reference namespace. -/
theorem collision {left right : Part src} {c : Name}
    (first : c ∈ IndependentFamilies.names t left.2)
    (second : c ∈ IndependentFamilies.names t right.2) (ok : t.Valid) :
    ¬ Justified α t (events [left,right]) := by
  intro combined
  have unique := (combined.access ok).1
  change (IndependentFamilies.names t (left.2 ++ (right.2 ++ []))).Nodup at unique
  rw [List.append_nil,IndependentArticles.emissions] at unique
  exact (List.nodup_append.mp unique).2.2 _ first _ second rfl

theorem repeated {old : DeclarationOrder.Library N} {c : N}
    (issued : c ∈ Independent.writes part.1) :
    ¬ Checks F src.policy old (source [part,part]) := by
  intro run
  have unique := Independent.unique run
  change (Independent.writes (part.1 ++ (part.1 ++ []))).Nodup at unique
  rw [List.append_nil,Independent.writes_append] at unique
  exact (List.nodup_append.mp unique).2.2 _ issued _ issued rfl

end MixedPublication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
