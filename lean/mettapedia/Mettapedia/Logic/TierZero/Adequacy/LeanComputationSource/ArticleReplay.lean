module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleIdentity
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Resolution
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Earlier
import all Init.Data.Repr
import all Lean.Level

/-!
# Replaying an article through the declaration presentation

An ordinary sequence gives a finite library by adding exactly the
original entries. Queries at earlier editions may instead use the
individual declaration owner with its own proof reconstruction.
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

namespace ArticleReplay

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OrdinaryLine (Spelling)
open OriginalArticle (Copies Steps)
open Spec (ConstInfo AxiomPolicy Revision Env Equation ProjGuardPolicy EnvClosed)
open Spec.OrdinaryHistory (Sequence)
open _root_.Lean (Name)
open Articles (Policy)
open LeanDeclarations.Revised (Builds Library)
variable {N : Type} [DecidableEq N] {M : Places N} {refer : N → Name} {p : Policy}
    {D X : ConstantTable.Table} {ss : Steps N p}
variable {t : Revision.Theory} {α : AxiomPolicy} {ci : ConstInfo} {cs : List ConstInfo}
    {lib : Library}

def install (old : Library) (cs : List ConstInfo) : Library :=
  ⟨cs.reverse ++ old.entries,old.laws⟩

/-- Each publication supplies precisely the premises of the constant
branch of the declaration presentation. The list of prior registered
equations is unchanged. -/
theorem generated (seq : Sequence α t cs) (prior : Builds α t lib) :
    Builds α (t.append cs) (install lib cs) := by
  induction seq generalizing lib with
  | empty => exact prior
  | @next t ci cs fresh valid check _ ih =>
    have accept : LeanDeclarations.Revised.Admits α t (.constant ci) :=
      LeanDeclarations.Revised.constant_iff.mpr ⟨fresh,valid,check⟩
    have result := ih (prior.add accept)
    rw [install,List.reverse_cons,List.append_assoc]
    exact result

theorem at_declaration {before after : List ConstInfo}
    (seq : Sequence α t (before ++ ci :: after)) :
    LeanDeclarations.Revised.Admits α (t.append before) (.constant ci) := by
  induction before generalizing t with
  | nil =>
    cases seq with
    | next fresh permitted check _ =>
      exact LeanDeclarations.Revised.constant_iff.mpr ⟨fresh,permitted,check⟩
  | cons _ _ ih => cases seq with | next _ _ _ rest => exact ih rest

/-- Every safe entry from the ordinary article is visible to an
independent library reader. A theorem contributes its type alone. -/
theorem public_line {n : Name} {b : Tree} (read : Spelling D n b ci) :
    Spec.constAllowed .safe ci.hideProof ∧ ci.hideProof.type.LevelWF ci.hideProof.uvars := by
  cases read <;> refine ⟨⟨(fun h => nomatch h), (fun h => nomatch h)⟩,?_⟩ <;>
    exact ExportOrder.bounded _ _

theorem public_entries (read : Copies M refer α p D t ss cs X) (inside : ci ∈ cs) :
    Spec.constAllowed .safe ci.hideProof ∧ ci.hideProof.type.LevelWF ci.hideProof.uvars := by
  induction read with
  | empty => cases inside
  | require _ _ ih => exact ih inside
  | publish line _ _ _ _ ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact public_line line
    · exact ih later

theorem resolves (read : Copies M refer α p D t ss cs X)
    (prior : Builds α t lib) (inside : ci ∈ cs) :
    (install lib cs).resolve .safe ci.name = some ci.hideProof := by
  apply (Library.resolve_iff (generated read.sequence prior)).mpr
  refine ⟨List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ci,?_,rfl⟩,
    decide_eq_true (public_entries read inside)⟩,?_⟩
  · exact List.mem_append_left _ (List.mem_reverse.mpr inside)
  · cases ci <;> rfl

theorem equal_type (read : Copies M refer α p D t ss cs X)
    (prior : Builds α t lib) (inside : ci ∈ cs) :
    LeanDeclarations.Revised.Schema.declared ci.name ci.uvars ci.type ∈
      (install lib cs).schemas .safe := by
  exact (Library.declared_by_name (generated read.sequence prior)).mpr
    ⟨_,resolves read prior inside,by cases ci <;> rfl,by cases ci <;> rfl⟩


open LeanExt.Owner (LeanDecl)
open Spec.Revision (Single Derives)
open Lean4Lean (VLevel)

variable {E : Env} {eqs : Spec.Equation → Prop} {pg : ProjGuardPolicy}

/-- Only the universe of the type is absent from the source record.
The earlier declaration retains its name, body and safety annotation. -/
inductive Records : ConstInfo → LeanDecl → Prop
  | definition {n u A e s l} : Records (.defnInfo n u A e s) (.defD n u A e s l)
  | proof {n u A e l} : Records (.thmInfo n u A e) (.thmD n u A e l)
  | opaqueValue {n u A e risk l} : Records (.opaqueInfo n u A e risk) (.opaqueD n u A e risk l)
  | assumption {n u A risk l} : Records (.axiomInfo n u A risk) (.axiomD n u A risk l)

theorem Records.install {d : LeanDecl} (kept : Records ci d) (E : Env) (eqs : Spec.Equation → Prop) :
    d.install E eqs = (E.extend ci,eqs) := by
  cases kept <;> rfl

variable (fr : Mettapedia.Logic.TierZero.LogicalFramework.Frame)

/-- Satisfying the historical declaration interface with the original
declaration. Each typing claim is reconstructed at its own judgment. -/
theorem historical (closed : EnvClosed E eqs)
    (fresh : E.lookup ci.name = none) (allowed : Spec.isQuotFamily ci.name = false)
    (ok : Single α (.legacy pg E eqs) ci) :
    ∃ d, Records ci d ∧ LeanDeclarations.Answers
      (LeanDeclarations.Earlier.premise true pg α fr E eqs) d := by
  have check : ∀ {d : LeanDecl}, d.Checks true pg α fr E eqs →
      (∀ c ∈ d.claims, Spec.TypedDefEq true pg E eqs c.U c.safety c.Γ c.e c.e' c.A) →
      d.typeClaims = [] →
      LeanDeclarations.Answers (LeanDeclarations.Earlier.premise true pg α fr E eqs) d := by
    intro d guard claims none
    apply (LeanDeclarations.Earlier.agrees ..).mpr
    exact ⟨guard,fun c h => (LeanExt.Owner.accepted_iff closed c).mpr (claims _ h),
      fun _ h => (List.not_mem_nil (none ▸ h)).elim⟩
  cases ok with
  | @assumption n u A risk v pol std scope type =>
    refine ⟨.axiomD n u A risk v,.assumption,check
      ⟨fresh,pol,fun h => (Revision.canonical_earlier ..).mp (std h),scope⟩ ?_ rfl⟩
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact Derives.legacy_iff.mp type
  | @definition n u A e safety v safe partialOk scope value type body =>
    refine ⟨.defD n u A e safety v,.definition,check ⟨fresh,allowed,safe,partialOk,scope,value⟩ ?_ rfl⟩
    simp only [LeanDecl.claims,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Derives.legacy_iff.mp type,Derives.legacy_iff.mp body⟩
  | @proof n u A e v scope value type prop body =>
    refine ⟨.thmD n u A e v,.proof,check ⟨fresh,allowed,scope,value,prop⟩ ?_ rfl⟩
    simp only [LeanDecl.claims,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Derives.legacy_iff.mp type,Derives.legacy_iff.mp body⟩
  | @opaqueValue n u A e risk v safe scope _ type body =>
    refine ⟨.opaqueD n u A e risk v,.opaqueValue,check ⟨fresh,allowed,safe,scope⟩ ?_ rfl⟩
    simp only [LeanDecl.claims,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Derives.legacy_iff.mp type,Derives.legacy_iff.mp body⟩

theorem historical_at {before after : List ConstInfo} (closed : EnvClosed E eqs)
    (seq : Sequence α (.legacy pg E eqs) (before ++ ci :: after)) :
    ∃ d, Records ci d ∧ LeanDeclarations.Answers
      (LeanDeclarations.Earlier.premise true pg α fr (before.foldl Env.extend E) eqs) d := by
  induction before generalizing E with
  | nil => cases seq with | next free permitted ok _ => exact historical fr closed free permitted ok
  | cons c before ih =>
    cases seq with
    | next free permitted ok rest =>
      have step := Spec.OrdinaryHistory.legacy_step (E := E) free permitted ok
      exact ih (step.envClosed closed) rest


/-- The declarations carried by the article work in the revised
finite library and in each earlier projection discipline. The
historical declaration checker is supplied the actual declaration
and a universe witness, including for opaque bodies. -/
theorem portable {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Files.Names N))}
    (unique : Function.Injective refer)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ OriginalArticle.published ss, Spec.isQuotFamily (refer c) = false)
    (ordinary : OriginalArticle.Ordinary M ss) (run : Execution.Checks F p [] ss) :
    ∃ cs D', Copies M refer α p ConstantTable.start Revision.Theory.empty ss cs D' ∧
      Builds α (Revision.Theory.empty.append cs) (install .empty cs) ∧
      (∀ ci ∈ cs, (install .empty cs).resolve .safe ci.name = some ci.hideProof) ∧
      (∀ pg : ProjGuardPolicy, ∀ before ci after, cs = before ++ ci :: after →
        ∃ d, Records ci d ∧ LeanDeclarations.Answers
          (LeanDeclarations.Earlier.premise true pg α fr
            (before.foldl Env.extend .empty) (fun _ => False)) d) := by
  obtain ⟨cs,D',result,_⟩ :=
    OriginalArticle.from_program (base := .empty) unique (fun _ => rfl) compatible permitted ordinary run
  refine ⟨cs,D',result,generated result.sequence .empty,fun _ => resolves result .empty,?_⟩
  intro pg before ci after atSite
  obtain ⟨ds,Y,old,_⟩ := OriginalArticle.from_program
    (base := .legacy pg .empty (fun _ => False)) unique (fun _ => rfl) compatible permitted ordinary run
  have same := (ArticleIdentity.determined result old).1
  have sequence := old.sequence
  rw [← same,atSite] at sequence
  exact historical_at fr Spec.envClosed_empty sequence

end ArticleReplay
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
