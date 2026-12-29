module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorArticle
public import Mettapedia.Languages.Lean.Spec.FamilyReconstruction
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The authored family is independent of inferred field annotations

The higher-order header and the full sequence of scoped constructor
telescopes are unchanged by reconstruction. The operation retains
all field positions, binder scopes and recursive member numbers.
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

namespace FamilyEncoding

open Spec.FieldUniverses
open Spec (InductDecl InductiveType)
open Lean4Lean (VLevel)
open ScopedConstructors (Owners readFields)
open MemberRendering (ctor row rows)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} (pick : Assignment)

theorem formers (scope : Scope B Γ) (ts : List InductiveType) :
    PublicHeader.formers scope (ts.map (member pick)) = PublicHeader.formers scope ts := by
  induction ts generalizing Γ with
  | nil => rfl
  | cons ty ts ih =>
    rw [List.map_cons,PublicHeader.formers,PublicHeader.formers,ih]
    rfl

theorem parameters (scope : Scope B Γ) (ps : List Spec.Expr) (ts : List InductiveType) :
    PublicHeader.write scope ps (ts.map (member pick)) = PublicHeader.write scope ps ts := by
  induction ps generalizing Γ with
  | nil => exact formers pick scope ts
  | cons a ps ih => rw [PublicHeader.write,PublicHeader.write,ih]

theorem header (scope : Scope B Γ) (d : InductDecl) :
    PublicHeader.render scope (group pick d) = PublicHeader.render scope d := by
  rw [PublicHeader.render,PublicHeader.render,originals]
  simpa only [group,List.map_take] using parameters pick scope d.params (d.types.take d.norig)

theorem telescope (scope : Scope B Γ) (owners : Owners Γ) (args : List Spec.Expr)
    (fs : List Spec.Field) (us : List VLevel) :
    readFields args scope owners (put fs us) = readFields args scope owners fs := by
  induction fs generalizing Γ us with
  | nil => rfl
  | cons f fs ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      rw [put,readFields,readFields,ih]
      rfl

theorem constructors (scope : Scope B Γ) (owners : Owners Γ) (cs : List Spec.Constructor) :
    (cs.map (annotate pick)).mapM (ctor scope owners) = cs.mapM (ctor scope owners) := by
  rw [List.mapM_map]
  apply congrArg (fun f => cs.mapM f)
  funext c
  exact telescope scope owners c.ret c.fields (pick c)

theorem families (scope : Scope B Γ) (owners : Owners Γ) (mark : Nat → Option Bool)
    (d : InductDecl) :
    rows scope owners mark (group pick d) = rows scope owners mark d := by
  simp only [rows,group,List.zipIdx_map,List.mapM_map]
  apply congrArg (fun f => d.types.zipIdx.mapM f)
  funext ⟨ty,i⟩
  simp only [Function.comp_def,Prod.map,id_eq,row,member,constructors]


theorem each {d : InductDecl} (p : Nat × Spec.Constructor)
    (position : p ∈ (group pick d).ctors) :
    ∃ q ∈ d.ctors, p = (q.1,annotate pick q.2) := by
  rw [Spec.FieldUniverses.constructors] at position
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp position
  exact ⟨q,h,rfl⟩

open ArticleEncoding (Vocabulary Faithful)
open FormationSpine (Header)
open Files (Names)
open Ordinary (params)
open ConstructorArticle (Input External)
open _root_.Lean (Name)

variable {N : Type} {external : Name → N} {refer : N → Name} {env : Vocabulary N}
    {d : InductDecl} {Δ : List (Ty H Empty)}
    {h : Header (Names N) (params d.uvars) Δ}
    {members : List (InductiveFiles.Family (Names N) Δ)}

theorem all_fields (fs : List Spec.Field) (us : List VLevel)
    (good : ∀ f ∈ fs, External external refer d f) :
    ∀ f ∈ put fs us, External external refer (group pick d) f := by
  induction fs generalizing us with
  | nil => exact fun _ mem => nomatch mem
  | cons f fs ih =>
    cases us with
    | nil =>
      rw [Spec.FamilyReconstruction.unchanged]
      exact good
    | cons u us =>
      rw [put]
      intro x mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact good f List.mem_cons_self
      · exact ih us (fun y m => good y (List.mem_cons_of_mem _ m)) x rest

theorem input (given : Input env external refer d h members) :
    Input env external refer (group pick d) h members := by
  refine ⟨⟨by rw [originals]; exact given.names.positive,given.names.parameters,?_,?_⟩,?_,
    (originals pick d).trans (given.publicOnly.trans (arity pick d).symm),?_,?_,?_⟩
  · intro ty mem
    rw [Spec.FamilyReconstruction.publicTypes] at mem
    obtain ⟨x,prior,rfl⟩ := List.mem_map.mp mem
    exact given.names.indices x prior
  · rw [header]; exact given.names.written
  · intro ty mem
    rw [Spec.FamilyReconstruction.publicTypes] at mem
    obtain ⟨x,prior,rfl⟩ := List.mem_map.mp mem
    exact given.stated x prior
  · obtain ⟨mark,table⟩ := given.records
    exact ⟨mark,(families pick _ _ _ _).trans table⟩
  · intro p position
    obtain ⟨q,mem,rfl⟩ := each pick p position
    exact all_fields pick _ _ (given.fields q mem)
  · intro p position
    obtain ⟨q,mem,rfl⟩ := each pick p position
    exact given.indices q mem


open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OriginalArticle (Steps)
open Articles (Policy)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open Spec (Revision ConstInfo)
open Spec.ConstructorFormation (Pattern Unindexed)
open Spec.FamilyDomains (InhabitedSort)

variable {M : Places N} {t : Revision.Theory} {α : Spec.AxiomPolicy}
    {constants : List ConstInfo}
    {l : T (Names N) (params d.uvars) level} {e : T (Names N) (params d.uvars) elimination}
    {r : T (Names N) (params d.uvars) recTy}

/-- A checked article supplies both the ordinary prefix and a
reference block over it, with the original scope and addresses.
There are no typing hypotheses for parameters, fields or constructors. -/
theorem first_block [DecidableEq N] {first : N} {p : Policy} {before rest : Steps N p}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p before constants)
    (given : Input env external refer d h members)
    (direct : ∀ q ∈ d.ctors, Pattern d q.2)
    (no : Unindexed d)
    (seed : 1 < d.norig →
      InhabitedSort (t.append constants) .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, (t.append constants).env.lookup ci.name = none)
    (separate : ((Spec.Block.typeInfos d false).map ConstInfo.name).Nodup)
    (run : Execution.Checks F p []
      (before ++ .publish first (HeaderArticle.block l e r h members) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
    ∃ choice : Assignment,
      (Input env external refer (group choice d) h members ∧ ConstructorArticle.Limits d e choice) ∧
      Spec.Block.typeInfos (group choice d) false = Spec.Block.typeInfos d false ∧
      (∀ j c, Spec.Block.ctorInfo (group choice d) false j (annotate choice c) =
        Spec.Block.ctorInfo d false j c) ∧
      ∀ old : InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) old
          (Revision.familyJ (Spec.FamilyAssignment.headers (t.append constants) d) .safe)
          (group choice d) ∧ Spec.Block.LaidOut old (group choice d) := by
  obtain ⟨prior,src,rows,_⟩ := ConstructorArticle.first_group ready aligned unique free
    compatible permitted original given seed fresh separate run
  obtain ⟨choice,bounds,formed⟩ := Spec.FamilyReconstruction.ordinary src given.names.positive rows direct no
  rw [Spec.FamilyReconstruction.same] at formed
  exact ⟨prior,choice,⟨input choice given,bounds⟩,headers ..,fun _ _ => record ..,formed t.revision⟩

end FamilyEncoding
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
