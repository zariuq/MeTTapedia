module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorTyping
import all Init.Data.Repr
import all Lean.Level

/-!
# Deriving the constructor types of the first ordinary inductive block

The only environment extended before checking a constructor contains
the block's type formers. Its constructors, recursors and equations
are unavailable at this stage.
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

namespace ConstructorArticle

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ArticleEncoding (Vocabulary Faithful)
open HeaderContexts (Supports atTerm)
open FormationSpine (Header enter)
open Files (Names)
open Ordinary (params)
open Articles (Policy publishing)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open OriginalArticle (Steps)
open DeclarationOrder (after)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Spec (Revision InductDecl ConstInfo)
open Spec.ProductFormation (signature)
open Spec.FamilyDomains (staged Uniform InhabitedSort)
open Spec.PublicFormation (publicTypes)

variable {N : Type} {M : Places N} {external : Name → N} {refer : N → Name}
    {env : Vocabulary N} {d : InductDecl} {Δ : List (Ty H Empty)}


open PublicFormationSource (slots)
open Spec.FamilyAssignment (Source headers)
open Spec.ConstructorEvidence (Row)
open Spec.Revision.ConstructorTelescopes (displayed)
open HeaderScope (owners)
open Lean4Lean (VLevel)

variable {header : Header (Names N) (params d.uvars) Δ}
    {l : T (Names N) (params d.uvars) level} {e : T (Names N) (params d.uvars) elimination}
    {r : T (Names N) (params d.uvars) recTy}
    {members : List (InductiveFiles.Family (Names N) Δ)}
    {t : Revision.Theory} {α : Spec.AxiomPolicy} {constants : List ConstInfo}
    {D : ConstantTable.Table} {old : DeclarationOrder.Library N}

def Written (external : Name → N) (refer : N → Name) (d : InductDecl) (x : Spec.Expr) :=
  x.LevelWF d.uvars ∧ x.NamesIn (fun c => refer (external c) = c)

def External (external : Name → N) (refer : N → Name) (d : InductDecl) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => Written external refer d f.type
  | .recursive xs _ is =>
    (∀ a ∈ xs, Written external refer d a) ∧ (∀ arg ∈ is, Written external refer d arg)

/-- Syntax and name checks. The domain tests concern only source
expressions that precede the header. The recursive head itself
is a reference into the new group. -/
structure Input (env : Vocabulary N) (external : Name → N) (refer : N → Name)
    (d : InductDecl) (header : Header (Names N) (params d.uvars) Δ)
    (members : List (InductiveFiles.Family (Names N) Δ)) : Prop where
  names : PublicFormationSource.Input env external refer d header
  stated : Spec.PublicFormation.Stated d
  publicOnly : d.norig = d.ntypes
  records : ∃ mark, MemberRendering.rows (HeaderScope.push header (env d.uvars))
    (owners header) mark d = some members
  fields : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, External external refer d f
  indices : ∀ p ∈ d.ctors, ∀ arg ∈ p.2.ret, Written external refer d arg

theorem Input.levels (input : Input env external refer d header members)
    {ty : Spec.InductiveType} (atType : ty ∈ d.types) : ty.type.LevelWF d.uvars := by
  have present : ty ∈ publicTypes d := by
    rwa [publicTypes,input.publicOnly,InductDecl.ntypes,List.take_length]
  rw [input.stated ty present,Spec.Expr.forallTel_append]
  have result := (input.names.indices ty present).1
  have params := input.names.parameters
  suffices ∀ ps, (∀ a ∈ ps, Spec.Expr.LevelWF d.uvars a) →
      (Spec.Expr.forallTel ps (signature ty)).LevelWF d.uvars from
    this _ (fun a m => (params a m).1)
  intro ps
  induction ps with
  | nil => exact fun _ => result
  | cons a ps ih =>
    intro typed
    exact ⟨typed _ List.mem_cons_self,ih (fun _ m => typed _ (List.mem_cons_of_mem _ m))⟩

theorem external_field (world : Publication.Prefix M refer old D t)
    {f : Spec.Field} (raw : External external refer d f) :
    RecursiveDomain.External M D external d.uvars f := by
  have supplied (x : Spec.Expr) (w : Written external refer d x) :
      OrdinaryTerms.Bound M D external d.uvars x := OrdinaryTerms.supported M world w.1 w.2
  unfold External at raw
  unfold RecursiveDomain.External
  cases h : f.kind with
  | nonrecursive => rw [h] at raw; exact supplied _ raw
  | recursive =>
    rw [h] at raw
    exact ⟨fun _ m => supplied _ (raw.1 _ m),fun _ m => supplied _ (raw.2 _ m)⟩

theorem depth (input : Input env external refer d header members) : (slots d).reverse.length = ConstructorPositions.depth d 0 := by
  have all (types : List Spec.InductiveType) (n : Nat) :
      (staged n types).length = types.length := by
    induction types generalizing n with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ (ih (n+1))
  rw [List.length_reverse,slots,List.length_append,all,publicTypes,List.length_take]
  rw [input.publicOnly,InductDecl.ntypes,Nat.min_self]
  rfl

variable {i : Nat} {c : Spec.Constructor}

theorem source (aligned : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (input : Input env external refer d header members)
    (ready : Spec.OrdinaryProducts.Ready t)
    (checked : InductiveFiles.Checks old l e r header members)
    (seed : 1 < d.norig → InhabitedSort t .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, t.env.lookup ci.name = none)
    (separate : ((Spec.Block.typeInfos d false).map ConstInfo.name).Nodup) :
    Source t d :=
  ⟨ready,PublicFormationSource.formed aligned world input.names ready checked input.stated seed,
    input.publicOnly,input.stated,fun _ => input.levels,fresh,separate⟩

/-- The bound imposed on the inferred field sorts by the actual
elimination mode of the declaration. -/
def Limit (d : InductDecl) (e : T (Names N) (params d.uvars) elimination) (us : List VLevel) :=
  ConstructorSorts.Restricted e → ∀ u ∈ us, u ≤ d.resultLevel

def Limits (d : InductDecl) (e : T (Names N) (params d.uvars) elimination)
    (pick : Spec.Constructor → List VLevel) :=
  ∀ c ∈ d.ctors, (pick c.2).length = c.2.fields.length ∧ Limit d e (pick c.2)

/-- The constructor as a scoped telescope, with a reading for each
field binder and index. Further dependent questions can be asked in
these same local contexts. -/
def Printed (M : Places N) (D : ConstantTable.Table) (env : Vocabulary N) (d : InductDecl)
    (header : Header (Names N) (params d.uvars) Δ) (c : Spec.Constructor) :=
  ∃ τ v cells ys,
    ScopedConstructors.readFields c.ret (HeaderScope.push header (env d.uvars))
      (owners header) c.fields = some τ ∧
    ConstructorTelescope.Spelling M D d.uvars v (ConstructorPositions.depth d 0) τ cells ys

theorem at_constructor (aligned : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (input : Input env external refer d header members)
    (src : Source t d)
    (checked : InductiveFiles.Checks old l e r header members)
    (member : (i,c) ∈ d.ctors) :
    (∃ levels, Row (headers t d) d i c levels ∧ Limit d e levels) ∧ Printed M D env d header c := by
  obtain ⟨v,wf,lev,uniform,_,ctx,spelled⟩ :=
    PublicFormationSource.aligned aligned world input.names src.current checked
  obtain ⟨resultWF,common⟩ := Spec.PublicFormation.same_level input.names.positive uniform
  obtain ⟨mark,table⟩ := input.records
  obtain ⟨ty,atType,inRow⟩ := Spec.InductDecl.mem_ctors.mp member
  obtain ⟨j,atCtor⟩ := List.getElem?_of_mem inRow
  obtain ⟨family,τ,found,read⟩ := MemberRendering.at_constructor table atType atCtor
  obtain ⟨owner,_,encoded⟩ := MemberRendering.aligned table atType found atCtor read
  obtain ⟨cells,is,words,formed,upper,last⟩ := ConstructorTelescope.at_row M world.supply checked lev spelled ctx
    (List.mem_of_getElem? found) (List.mem_of_getElem? read)
  have layout := ConstructorPositions.initial (aligned d.uvars)
    input.publicOnly input.names.written
  obtain ⟨inside,position⟩ := layout.owner owner
  rw [Nat.zero_add] at position
  rw [position] at last
  rw [depth input] at words
  refine ⟨?_,τ,v,cells,is,encoded,words⟩
  refine ⟨_,ConstructorTyping.row world.reference src wf resultWF common layout inside
    ?_ ?_ encoded words formed last,?_⟩
  · exact fun f m => external_field world (input.fields _ member f m)
  · intro arg m
    have visible := input.indices _ member arg m
    exact OrdinaryTerms.supported M world visible.1 visible.2
  · intro restrict u mem ρ
    exact (upper restrict u mem ρ).trans (Nat.le_of_eq (VLevel.equiv_def.mp common ρ).symm)

/-- The selected article supplies the sort bounds, the types of every
canonical field, the absence of the new names from external positions
and a typed result at the declared member. -/
theorem first_group [DecidableEq N] {first : N} {p : Policy} {before rest : Steps N p}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p before constants)
    (input : Input env external refer d header members)
    (seed : 1 < d.norig →
      InhabitedSort (t.append constants) .safe d.uvars d.params.reverse d.resultLevel)
    (fresh : ∀ ci ∈ Spec.Block.typeInfos d false, (t.append constants).env.lookup ci.name = none)
    (separate : ((Spec.Block.typeInfos d false).map ConstInfo.name).Nodup)
    (run : Execution.Checks F p []
      (before ++ .publish first (HeaderArticle.block l e r header members) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧ Source (t.append constants) d ∧
      (∀ p ∈ d.ctors, ∃ levels, Row (headers (t.append constants) d) d p.1 p.2 levels ∧ Limit d e levels) ∧
      ∃ D, Publication.Prefix M refer (after [] before) D (t.append constants) ∧
        Supports M D d.uvars (slots d).reverse (enter header (Ordinary.context N d.uvars)) ∧
        ∀ p ∈ d.ctors, Printed M D env d header p.2 := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨seq,D,world⟩ := ArticleEncoding.sequence aligned unique free compatible permitted original
    (HeaderArticle.first_part run)
  have permission := DeclarationOrder.before_publish C M (xs := before) (ys := rest) run
  have checked := (InductiveFiles.checks_iff C l e r header members).mp
    ((TelescopePublication.allows C _).mp permission)
  have src := source aligned world input (ready.sequence seq) checked seed fresh separate
  obtain ⟨_,_,_,_,_,ctx,_⟩ := PublicFormationSource.aligned aligned world input.names src.current checked
  exact ⟨seq,src,fun _ m => (at_constructor aligned world input src checked m).1,D,world,ctx,
    fun _ m => (at_constructor aligned world input src checked m).2⟩

theorem formed_types (src : Source t d)
    (rows : ∀ p ∈ d.ctors, ∃ levels, Row (headers t d) d p.1 p.2 levels) :
    ∀ p ∈ d.ctors, (Revision.familyJ (headers t d) .safe).IsType d.uvars []
      (Spec.Expr.forallTel d.params (displayed d p.1 p.2)) := by
  intro p mem
  obtain ⟨_,checked⟩ := rows p mem
  exact checked.signature src

theorem original_types (src : Source t d)
    (rows : ∀ p ∈ d.ctors, ∃ levels, Row (headers t d) d p.1 p.2 levels)
    (spelled : ∀ p ∈ d.ctors, Spec.ConstructorEvidence.Literal d p.2) :
    ∀ p ∈ d.ctors, (Revision.familyJ (headers t d) .safe).IsType d.uvars []
      (d.ctorType p.1 p.2) := by
  intro p mem
  obtain ⟨_,checked⟩ := rows p mem
  exact checked.written src (spelled _ mem)

end ConstructorArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
