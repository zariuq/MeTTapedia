module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackApplications
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Relating authorized source records to typed constructor data

Typing a projection uses the declared or inferred header, the type
of the receiver, and the domain checks at the positions visited.
For computation, either the whole constructor is typed or the
selected argument is a proof at the projected domain. Its value
and ordinal come from the actual source judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Spec.ProjectionWalk (Parameters Select fields)
open Spec.Check (StructRec)
open ProjectionInputs (project)
open FieldIndices.Scope (position)
open ConstructorLookup (pos)
open RecordEta (typeOf)
open ProjectionTrace (Walk)

open Spec.ProjectionWalk (Through Guard)
open RecordEta (expansion)
open FieldArguments (argumentAt)
open RecordRebuild (rebuilt)
open ConstructorLookup (first)

open Spec (Features)
open ProjectionInputs (selection record earlier)
open ReadbackTerms (Pair)
open TypedProjection (Row Typed Equivalent)
open ReadbackWalk (Tests)
open Elimination (expandAt)

namespace ReadbackRecords

noncomputable section

variable {N : Type} {U i j : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {R : Book N U} {owner : Name} {r : StructRec} {ls : List VLevel}
    {x y A B C S : Expr} {ps is ds xs ys : List Expr}
    {a b w v z e f : TermAt N Ω} {c : T (Names N) Ω Articles.name} {k n : T (Names N) Ω pos}
    {g : Option (T (Names N) Ω level)}

theorem at_argument {G : Guard} (walk : Through G j C xs A) (inside : i < xs.length) :
    ∃ B T, Parameters C (xs.take i) (.forallE B T) := by
  induction walk generalizing i with
  | stop => cases inside
  | enter _ _ ih =>
    cases i with
    | zero => exact ⟨_,_,.start⟩
    | succ i =>
      obtain ⟨_,_,p⟩ := ih (Nat.lt_of_succ_lt_succ inside)
      exact ⟨_,_,.apply p⟩

/-- Instantiating a field at actual arguments and at projections of
the constructed value may give convertible, syntactically different
types. This condition is only required on the constructor branch. -/
def Arguments (R : Book N U) (Γ : List LocalDecl) (owner : Name) (r : StructRec)
    (ls : List VLevel) (ps : List Expr) (x : Expr) :=
  ∀ ⦃xs : List Expr⦄, x = (typeOf r.ctorNm ls ps).appN xs →
    xs.length = r.nF ∧
    (∃ z, Through (Typed R.theory U R.safety Γ) 0 (r.ctorTy.instL ls) (ps ++ xs) z) ∧
    ∀ ⦃i A B T⦄, i < r.nF →
      Spec.ProjectionWalk.Reads (TypedProjection.Allowed R.theory U R.safety Γ (r.lT.inst ls))
        owner x ps i (r.ctorTy.instL ls) A →
      Parameters (r.ctorTy.instL ls) ((ps ++ xs).take (r.nP + i)) (.forallE B T) →
      Equivalent R.theory U R.safety Γ B A

/-- For a proof field the supplied value and its type suffice.
Its position must exist, even if the remaining arguments have
not yet been supplied. -/
def ProofArguments (R : Book N U) (Γ : List LocalDecl) (owner : Name) (r : StructRec)
    (ls : List VLevel) (ps : List Expr) (x : Expr) :=
  ∀ ⦃xs : List Expr⦄, x = (typeOf r.ctorNm ls ps).appN xs →
    ∀ ⦃i v A⦄, i < r.nF → xs[i]? = some v →
      Spec.ProjectionWalk.Reads (TypedProjection.Allowed R.theory U R.safety Γ (r.lT.inst ls))
        owner x ps i (r.ctorTy.instL ls) A →
      Revision.Derives R.theory U R.safety Γ A A (.sort .zero) ∧
      Revision.Derives R.theory U R.safety Γ v v A

/-- Both forms of selection authorization. -/
inductive Head (old : Library N) (hs : Facts Judged (Names N) Ω)
    (w : TermAt N Ω) (c : T (Names N) Ω Articles.name) (k : T (Names N) Ω pos)
    (b v : TermAt N Ω) : Option (T (Names N) Ω level) → Prop where
  | declared {flag} : From (Issued old) ⟨Ω,hs,record w c k flag b v⟩ → Head old hs w c k b v none
  | inferred {l} : From (Issued old) ⟨Ω,hs,earlier w c k b v l⟩ → Head old hs w c k b v (some l)

theorem selection_data {old : Library N} (locals : Locals hs)
    (chosen : From (Issued old) ⟨Ω,hs,selection w c k e n b a⟩) :
    ∃ v g, Head old hs w c k b v g ∧ Walk (From (Issued old)) hs g c k e n first v a := by
  have clean : ∀ j, Issued old j → ProjectionTrace.Clear j := by
    rintro _ ⟨_,_,rfl⟩
    exact ⟨by nofun,by nofun,by nofun⟩
  have quiet : ∀ j ∈ hs, ProjectionTrace.Clear j := by
    intro j h
    cases locals _ h <;> exact ⟨by nofun,by nofun,by nofun⟩
  rcases (ProjectionTrace.selection_iff clean quiet).mp chosen with
      ⟨_,_,info,path⟩ | ⟨_,_,info,path⟩
  · exact ⟨_,_,.declared info,path⟩
  · exact ⟨_,_,.inferred info,path⟩

structure Common (R : Book N U) (env : Scope (Names N) Ω) (Γ : List LocalDecl)
    (owner : Name) (r : StructRec) (ls : List VLevel) (ps is : List Expr) (C : Expr)
    (w b v : TermAt N Ω) (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) : Prop where
  active : R.names owner
  row : Row R.theory U R.safety Γ owner r ls ps is
  subject : D.term env w (typeOf owner ls (ps ++ is))
  builder : D.term env b (typeOf r.ctorNm ls ps)
  telescope : D.term env v C
  parameters : Parameters (r.ctorTy.instL ls) ps C

/-- A public record is identified by its owner and row. The
permission to select a field and the permission to rebuild a
record are separate facts about that row. -/
structure Directory (R : Book N U)
    (D : ReadbackScope.Reader N U R.names := ReadbackScope.printed N U R.names) : Prop where
  selection : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ w c k e b v g x S⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D →
    Head R.old hs w c k b v g →
    D.term env e x → D.term env w S → Revision.Derives R.theory U R.safety Γ x x S →
    ∃ owner r ls ps is C, env.recordAt owner = (c,k) ∧
      Common R env Γ owner r ls ps is C w b v D ∧
      R.theory.allow Features.projections owner ∧ (∃ us args, r.BC = typeOf owner us args) ∧
      Tests R env hs Γ g owner x C (r.lT.inst ls) D ∧
      (Arguments R Γ owner r ls ps x ∨ ProofArguments R Γ owner r ls ps x)
  eta : ∀ ⦃Ω⦄ ⦃env : Scope (Names N) Ω⦄ ⦃hs Γ w c k e b v x S⦄,
    D.path R.root env hs Γ → R.Context env hs Γ D →
    From (Issued R.old) ⟨Ω,hs,record w c k (expandAt noSorts) b v⟩ →
    D.term env e x → D.term env w S → Revision.Derives R.theory U R.safety Γ x x S →
    ∃ owner r ls ps C, env.recordAt owner = (c,k) ∧
      Common R env Γ owner r ls ps [] C w b v D ∧
      R.theory.allow Features.eta owner ∧ r.isRec = false ∧
      Through (Typed R.theory U R.safety Γ) 0 (r.ctorTy.instL ls)
        (ps ++ fields owner x 0 r.nF) (typeOf owner ls ps)

open ReadbackScope (Structural)
variable {D : ReadbackScope.Reader N U R.names} [Structural D]
    (reg : Directory R D) (path : D.path R.root env hs Γ) (ctx : R.Context env hs Γ D)

include reg path ctx

theorem project (pair : Pair (D := D) U R.names R.theory R.safety env Γ e f w)
    (chosen : From (Issued R.old) ⟨Ω,hs,selection w c k e n b a⟩) :
    Pair (D := D) U R.names R.theory R.safety env Γ (ProjectionInputs.project c k n e)
      (ProjectionInputs.project c k n f) a := by
  obtain ⟨x,y,S,left,right,ty,d⟩ := pair
  obtain ⟨v,g,base,walk⟩ := selection_data ctx.locals chosen
  obtain ⟨owner,r,ls,ps,is,C,key,common,grant,result,test,_⟩ :=
    reg.selection path ctx base left ty (.trans d (.symm d))
  obtain rfl := D.unique ty common.subject ctx.distinct
  have name : (env.recordAt owner).1 = c := congrArg Prod.fst key
  have slot : (env.recordAt owner).2 = k := congrArg Prod.snd key
  subst c k
  obtain ⟨i,A,rfl,small,out,selected⟩ := ReadbackWalk.selected ctx.distinct.left common.active left
    common.row result test common.parameters common.telescope walk
  exact ⟨_,_,_,Structural.projectWord (D := D) common.active left i,
    Structural.projectWord (D := D) common.active right i,out,common.row.project grant small d selected⟩

theorem compute (pair : Pair (D := D) U R.names R.theory R.safety env Γ e e w)
    (chosen : From (Issued R.old) ⟨Ω,hs,selection w c k e n b a⟩)
    (argument : From (Issued R.old) ⟨Ω,hs,argumentAt noSorts b e n z⟩) :
    Pair (D := D) U R.names R.theory R.safety env Γ (ProjectionInputs.project c k n e) z a := by
  obtain ⟨x,S,obj,ty,d⟩ := ReadbackTerms.diagonal ctx.toState pair
  obtain ⟨v,g,base,walk⟩ := selection_data ctx.locals chosen
  obtain ⟨owner,r,ls,ps,is,C,key,common,grant,result,test,arguments⟩ :=
    reg.selection path ctx base obj ty d
  obtain rfl := D.unique ty common.subject ctx.distinct
  have name : (env.recordAt owner).1 = c := congrArg Prod.fst key
  have slot : (env.recordAt owner).2 = k := congrArg Prod.snd key
  subst c k
  obtain ⟨i,A,rfl,small,out,selected⟩ := ReadbackWalk.selected ctx.distinct.left common.active obj
    common.row result test common.parameters common.telescope walk
  obtain ⟨args,val,equality,atField,read⟩ :=
    ReadbackApplications.pick ctx.locals ctx.distinct common.builder obj argument
  refine ⟨_,_,_,Structural.projectWord (D := D) common.active obj i,read,out,?_⟩
  rcases arguments with arguments | proofs
  case inr =>
    obtain ⟨prop,value⟩ := proofs equality small atField selected
    exact .proofIrrel prop (common.row.project grant small d selected) value
  obtain ⟨length,⟨endTy,typed⟩,comparison⟩ := arguments equality
  have size : (ps ++ args).length = r.nP + r.nF := by rw [List.length_append,common.row.params,length]
  have atSlot : (ps ++ args)[r.nP+i]? = some val := by
    rw [List.getElem?_append_right (by rw [common.row.params]; omega),common.row.params,Nat.add_sub_cancel_left]
    exact atField
  obtain ⟨B,T,observed⟩ := at_argument (i := r.nP+i) typed (by rw [size]; omega)
  have change := comparison small selected observed
  rw [typeOf,← Expr.appN_append] at equality
  subst x
  exact common.row.compute grant small d selected size typed atSlot observed change

theorem expand (pair : Pair (D := D) U R.names R.theory R.safety env Γ e e w)
    (permission : From (Issued R.old) ⟨Ω,hs,record w c k (expandAt noSorts) b v⟩)
    (rebuilt : From (Issued R.old) ⟨Ω,hs,RecordRebuild.rebuilt w c k e first v b z⟩) :
    Pair (D := D) U R.names R.theory R.safety env Γ z e w := by
  obtain ⟨x,S,obj,ty,d⟩ := ReadbackTerms.diagonal ctx.toState pair
  obtain ⟨owner,r,ls,ps,C,key,common,grant,plain,walk⟩ := reg.eta path ctx permission obj ty d
  have name : (env.recordAt owner).1 = c := congrArg Prod.fst key
  have slot : (env.recordAt owner).2 = k := congrArg Prod.snd key
  subst c k
  have stated := common.subject
  rw [List.append_nil] at stated
  obtain rfl := D.unique ty stated ctx.distinct
  have ends := ReadbackApplications.rest walk common.parameters
  have written := ReadbackApplications.rebuild common.active obj ctx.locals ctx.distinct stated common.builder
    common.telescope ends rebuilt
  rw [fields,← List.range_eq_range'] at walk
  exact ⟨_,_,_,written,obj,stated,.symm (common.row.eta grant plain d walk)⟩

omit reg path ctx in
theorem read : readings (withRules logicText (part logicText.rules CoreReadback.records)) =
    .ok [FieldArguments.fieldOf.within _,FieldArguments.fieldResult.within _,
      RecordRebuild.extensionality.within _] := by kernel_reflexivity

omit path ctx in
theorem Directory.steps (C : GuardedPremises.Interpretation (Names N)) :
    R.Steps C CoreReadback.records D := by
  unfold Book.Steps
  rw [Introductions.selected read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨?_,?_,?_⟩ <;> intro Ω σ θ hs
  · refine (FieldArguments.fieldOf_use hs σ θ).mpr fun ⟨obj,part⟩ =>
      R.keep (FieldArguments.congruence obj.1 part.1) ?_
    intro env Γ path ctx
    exact project reg path ctx (R.use obj path ctx) part.1
  · refine (FieldArguments.fieldResult_use hs σ θ).mpr fun ⟨obj,part,val⟩ =>
      R.keep (FieldArguments.compute obj.1 part.1 val.1) ?_
    intro env Γ path ctx
    exact compute reg path ctx (R.use obj path ctx) part.1 val.1
  · refine (RecordRebuild.extensionality_use hs σ θ).mpr fun ⟨obj,permit,built⟩ =>
      R.keep (RecordRebuild.expand obj.1 permit.1 built.1) ?_
    intro env Γ path ctx
    exact expand reg path ctx (R.use obj path ctx) permit.1 built.1

end
end ReadbackRecords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
