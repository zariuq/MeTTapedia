module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedChecks
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedFamily

/-!
# Reading the current library in its actual order

Permutation leaves both source scope and availability of every
selected premise unchanged. A comparison or ordinary declaration
can therefore be read at any cut, with precisely the constants
and definitions published before it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open CodedDerivations (Places)
open Articles (Judged)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open SelectedSpine (Host)
open FieldIndices (Scope)
open Files (Names Issued)
open DeclarationOrder (Library)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed PolicyFor)
open LeanDeclarations.Revised (Admits)
open Execution (Checks)
open OriginalArticle (Steps)
open PublicationOrder (Vacant)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old now : Library N} {t : Theory} {i : N}
    {S : Files.Says N} {ci : ConstInfo} {e : Entry} {c : Command} {ss : Steps N .open}
    {F : Host N}

open Revision.Layout (Request)
open FamilyReading (Assigned Format)

variable {r : Request} {a : Features} {flags : List Features}

theorem rearrange (perm : old.Perm now) (checked : Checks F .open old ss) :
    Checks F .open now ss := by
  induction checked generalizing now with
  | empty => exact .empty
  | require inside used _ ih =>
    exact .require (fun c missing => inside c (fun h => missing ((perm.map Prod.fst).mem_iff.mp h)))
      (used.reuse F (fun _ h => perm.mem_iff.mp h)) (ih perm)
  | publish clear inside used shorter _ ih =>
    exact .publish (fun h => clear ((perm.map Prod.fst).mem_iff.mpr h))
      (fun c missing => inside c (fun h => missing ((perm.map Prod.fst).mem_iff.mp h)))
      (used.reuse F (fun _ h => perm.mem_iff.mp h)) shorter (ih (.cons _ perm))

theorem same_checks (perm : old.Perm now) (F : Host N) (ss : Steps N .open) :
    Checks F .open old ss ↔ Checks F .open now ss :=
  ⟨rearrange perm,rearrange perm.symm⟩

omit [DecidableEq N] in
theorem issued (perm : old.Perm now) : Issued old = Issued now := by
  funext j
  apply propext
  exact ⟨fun ⟨e,hit,h⟩ => ⟨e,perm.mem_iff.mp hit,h⟩,fun ⟨e,hit,h⟩ => ⟨e,perm.mem_iff.mpr hit,h⟩⟩

omit [DecidableEq N] in
theorem printed_family (written : FamilyReading.Printed r (snapshot M D old t r.d.uvars) a S) :
    FamilyReading.Printed r (snapshot M D now t r.d.uvars) a S := by
  obtain ⟨_,h,ms,display,rfl⟩ := written
  exact ⟨_,h,ms,⟨display.plain,display.parameters,display.formers,display.constructors,
    display.level,display.header,display.members⟩,rfl⟩

namespace State

variable (site : State M D f large all xs old t)
include site

theorem publication (ready : SpineConditions large xs U t)
    (raw : Printed (Active t) (D.book.scope M U) ci S)
    (policy : PolicyFor .standard .open ci) (place : Direct D i ci.name) (F : Host N) :
    Checks F .open old [.publish i S] ↔ Admits .standard t (.constant ci) := by
  obtain ⟨_,swap,run⟩ := site.sorted
  rw [same_checks swap]
  have line := run.publication (ss := []) (S := S) (ci := ci) (U := U)
    (by rw [site.prepared.fixed _ site.cut]; exact raw) policy ready
    (by rw [site.prepared.fixed _ site.cut]; exact place) F
  exact line.trans (and_iff_left .empty)

theorem assertion (ready : SpineConditions large xs U t)
    (raw : Printed (Active t) (D.book.scope M U) ci S)
    (policy : PolicyFor .standard .open ci) (F : Host N) :
    Checks F .open old [.require S] ↔ Revision.Single .standard t ci := by
  obtain ⟨_,swap,run⟩ := site.sorted
  rw [same_checks swap]
  have line := run.assertion (ss := []) (S := S) (ci := ci) (U := U)
    (by rw [site.prepared.fixed _ site.cut]; exact raw) policy ready F
  exact line.trans (and_iff_left .empty)

theorem family (ready : SpineConditions large xs r.d.uvars t)
    (written : FamilyReading.Printed r (snapshot M D old t r.d.uvars) a S)
    (fmt : Format r a flags) (free : Vacant t (.family r)) (label : Option N)
    (name : ∀ j, label = some j → D.refer j = r.d.typeName 0)
    (F : Host N) :
    Checks F .open old (FinalGroup.last .open label S) ↔ ∃ pick, Assigned t r.d a pick := by
  obtain ⟨_,swap,run⟩ := site.sorted
  rw [same_checks swap]
  exact run.family ready (by rw [site.prepared.fixed _ site.cut]; exact printed_family written)
    fmt free label (by rw [site.prepared.fixed _ site.cut]; exact name) F

open OpenContributions (Extension)
open ReadbackTerms (Entered)

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {P : Name → Prop}

theorem comparison (ready : SpineConditions large xs U t)
    (path : Extension (D.book.scope M U) env hs Γ) (ctx : Entered .introduced U P t .safe Γ)
    (F : Host N) :
    Comparison F old t U env hs x y T ↔ Revision.Derives t U .safe Γ x y T := by
  obtain ⟨_,swap,run⟩ := site.sorted
  rw [Comparison,issued swap]
  exact run.comparison ready (by rw [site.prepared.fixed _ site.cut]; exact path) ctx F

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
