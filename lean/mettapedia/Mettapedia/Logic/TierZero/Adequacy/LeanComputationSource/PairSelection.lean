module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordVocabulary
public import Mettapedia.Languages.Lean.Spec.ProjectionPair
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A change of one projection permission

A dependent pair at two universe parameters admits both release
policies. Only the declaration with projection permission allows
the second component to be selected at its dependent type.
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

namespace PairSelection

open Lean4Lean (VLevel)
open Spec (Revision)
open Spec.Revision
open Spec.ProjectionPair
open FamilyControls (Directory environment current)
open PublicPage (Page)
open Files (Names Issued)
open Ordinary (From)
open FieldIndices.Scope (position)
open Elimination (bindsAt)
open HeadLevels (origin instanceAt)
open UnseenValues (head sortAt)
open NamedContainer (TermAt)
open CodedDerivations
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)

def request (enable : Bool) : Layout.Request :=
  let f := { features with projections := enable }
  Layout.Request.mk decl false (some [f]) (Layout.data decl false) [(Spec.Recursors.declared f).record decl false 0]

set_option maxHeartbeats 2600000 in
theorem accepted (enable : Bool) :
    HistoryControls.initial (request enable) = true := by
  cases enable <;> decide +kernel

set_option smartUnfolding true in
theorem external (enable : Bool) :
    DisplayBlock.External (BlockNames.names (request enable).d) (request enable).d := by
  constructor <;> simp [request,decl,ty,ctor,cod,dep,Spec.InductDecl.ctors,List.zipIdx,
    FieldViews.External,Spec.ProductFormation.signature,Spec.Expr.forallTel,Spec.Expr.mentions]

variable {N : Type} (M : Places N) (lib : Directory N) (group : N)

noncomputable def directory : Directory N :=
  { lib with fields := fun n => if n = ty.name then (group,0) else lib.fields n }

abbrev PairPage (M : Places N) (enable : Bool) := Page M (current (request enable)) .v438 (request enable)

theorem pages (enable : Bool) :
    ∃ p : PairPage M enable, p.src = environment M (directory lib group) 2 :=
  FamilyControls.pages M _ (FamilyControls.from_initial (accepted enable) (external enable)) rfl

noncomputable section

abbrev vars : List (Ty H Empty) := [expr,expr,expr,expr]
abbrev here := LevelAgreement.context vars 2
abbrev A : T (Names N) here expr := .var (.succ (.succ (.succ .zero)))
abbrev B : T (Names N) here expr := .var (.succ (.succ .zero))
abbrev a : T (Names N) here expr := .var (.succ .zero)
abbrev b : T (Names N) here expr := .var .zero

def localAt : Nat → Option (T (Names N) here expr)
  | 0 => some b
  | 1 => some a
  | 2 => some B
  | 3 => some A
  | _ => none

def recursor (i : Nat) (ls : List VLevel) : T (Names N) here head :=
  InductiveAdmission.recursorAt noSorts
    (InductiveAdmission.memberAt noSorts (instanceAt M vars 2 group ls) (position i))
    (origin M vars 2 .zero)

def scope : Scope (Names N) here :=
  RecordVocabulary.target M vars (directory lib group) group decl localAt (recursor M group)

def locals : Facts Judged (Names N) here :=
  [bindsAt noSorts b (AppliedFamily.appAt noSorts B a),
   bindsAt noSorts a A,bindsAt noSorts B (AppliedFamily.field A (under (sortAt noSorts (origin M vars 2 v)))),
   bindsAt noSorts A (sortAt noSorts (origin M vars 2 u))]

def supplied : List (T (Names N) here expr) := [A,B]

def intended : T (Names N) here expr :=
  RecordParameters.builder (instanceAt M vars 2 group levels) first supplied

def receiver : T (Names N) here expr :=
  ContainerInstance.applyArgs (intended M group) [a,b]

def target : T (Names N) here expr :=
  AppliedFamily.appAt noSorts B (Scope.project (constant group,first) 0 (receiver M group))

end

theorem clean : ∀ q ∈ locals M, IssuedRecord.Local q := by
  intro q h
  simp only [locals,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact IssuedRecord.binding _ _

theorem typedArgs :
    ScopedConstructors.arguments (scope M lib group) args = some supplied := rfl

open IssuedProjection (Compare Receiver)
open Spec.FieldGuard (Instances)
open Spec.ProjectionWalk (Parameters Reads)

theorem directory_at : (scope M lib group).recordAt ty.name = (constant group,position 0) := by
  simp [scope,RecordVocabulary.target,directory]

theorem valid_levels : ∀ l ∈ levels, l.WF 2 := by simp [levels,u,v,VLevel.WF]

noncomputable def subject : Receiver theory laws .safe ctx ty.name header levels args [] obj obj afterParams
    (RecordFields.levels ctor) where
  closed := closed
  record := record
  np := rfl
  ni := rfl
  ti := rfl
  ci := rfl
  levelScope := by decide
  typed := typed
  same := built
  parameters := widths
  formed := domains
  args := Spec.ProjectionPair.supplied
  count := rfl
  size := rfl

variable {enable : Bool} (p : PairPage M enable)
  (source : p.src = environment M (directory lib group) 2)

noncomputable def library := [(group,p.line)]

noncomputable def select (z : TermAt N vars 2 expr) :=
  Compare M vars (library M group p) group levels (locals M) (scope M lib group) ty.name 0
    supplied [] (receiver M group) 1 (intended M group) z

theorem distinct : ((library M group p).map (·.1)).Nodup := by simp [library]

theorem member : (group,p.line) ∈ library M group p := List.mem_cons_self

include source in
theorem vocabulary : RenderedProjection.Vocabulary M vars p (scope M lib group) levels :=
  RecordVocabulary.shared M vars (directory lib group) group localAt (recursor M group) source rfl

include p in
theorem names_at : RecordAssignment.Named (request enable).d (scope M lib group)
    (instanceAt M vars 2 group levels) levels :=
  RecordVocabulary.named M vars (directory lib group) group localAt (recursor M group) p levels

theorem shape : Parameters (header.ctorTy.instL levels) args
    (ArgumentSupply.specialize levels args.reverse 0
      (ConstructorTelescopes.displayed decl 0 ctor)) :=
  RenderedProjection.declared (d := decl) (ps := args) (c := ctor) (j := 0) (ls := levels) rfl rfl rfl

theorem slot (enable : Bool) : RowPermissions.marker (request enable) 0 =
    if enable then some false else none := by cases enable <;> rfl

theorem object :
    (scope M lib group).write obj = some (receiver M group) := by
  obtain ⟨page,_⟩ := pages M lib group true
  have slot : (⟨0,0,ctor⟩ : Spec.ConstructorOrder.Slot) ∈ Spec.ConstructorOrder.table decl :=
    Spec.ConstructorOrder.member.mpr ⟨ty,rfl,rfl⟩
  have name := RecordVocabulary.constructor M vars (directory lib group) group localAt
    (recursor M group) page levels (j := 0) (i := 0) (c := ctor) rfl slot
  have head : (scope M lib group).write (.const ctor.name levels) =
      some (UnseenValues.const (CopiedConstructors.nameAt noSorts
        (instanceAt M vars 2 group levels) first first)) :=
    congrArg (fun h => some (UnseenValues.const h)) name
  exact FamilyViews.write_spine (is := args ++ Spec.ProjectionPair.values)
    (args := [A,B,a,b]) head rfl

theorem fiber_read :
    (scope M lib group).write (fiber fst) = some (target M group) := by
  change (scope M lib group).write (.app (.bvar 2) (.proj ty.name 0 obj)) = _
  rw [Scope.write,Scope.write,Scope.write,object,directory_at]
  rfl

theorem enabled (page : PairPage M true) (originPage : page.src = environment M (directory lib group) 2)
    (z : TermAt N vars 2 expr) :
    select M lib group page z ↔ z = target M group := by
  have known := RenderedProjection.fields M vars page (ps := args) (distinct M group page) (clean M)
    valid_levels (member M group page) rfl rfl (typedArgs M lib group)
    (j := 0) (ty := ty) (c := ctor) (by decide) rfl rfl (directory_at M lib group)
    (vocabulary M lib group page originPage) (names_at M lib group page)
    (n := 1) (us := []) (v := intended M group) (ans := z)
    record (by decide) rfl (object M lib group) shape
  refine known.trans ?_
  constructor
  · rintro ⟨_,_,_,e,read,chosen⟩
    have forced := chosen.unique second_read
    subst e
    exact Option.some.inj (read.symm.trans (fiber_read M lib group))
  · rintro rfl
    refine ⟨rfl,false,.declared rfl rfl,_,fiber_read M lib group,?_⟩
    refine ⟨_,Spec.ProjectionFormation.parameters Spec.ProjectionPair.supplied,.later
      (fun _ => ?_) (.here ?_)⟩
    · exact show ((scope M lib group).write (.bvar 3)).isSome = true from rfl
    · exact show ((scope M lib group).write (fiber fst)).isSome = true from
        Option.isSome_iff_exists.mpr ⟨_,fiber_read M lib group⟩

theorem disabled (page : PairPage M false) (z : TermAt N vars 2 expr) :
    ¬ select M lib group page z :=
  PublicProjection.refused M vars page (j := 0) (ty := ty) (c := ctor)
    rfl rfl (distinct M group page) (clean M) valid_levels (member M group page)
    rfl rfl (by decide) (directory_at M lib group) rfl (.inl rfl)

/-- The selected answer computes at the very type named by the page.
The conversion from the field's supplied type is internal to the
general computation theorem. -/
theorem computation (page : PairPage M true) (fromPage : page.src = environment M (directory lib group) 2)
    (answer : select M lib group page (target M group)) :
    Instances theory laws .safe ctx snd snd (fiber fst) ∧
    Instances theory laws .safe ctx snd (.bvar 0) (fiber fst) := by
  obtain ⟨_,_,sel,proj,result⟩ :=
    RenderedProjection.at_constructor M vars page (ps := args) (distinct M group page) (clean M)
      valid_levels (member M group page) rfl rfl (typedArgs M lib group)
      (j := 0) (ty := ty) (c := ctor) (by decide) rfl rfl (directory_at M lib group)
      (vocabulary M lib group page fromPage) (names_at M lib group page)
      subject rfl rfl (by rfl) (object M lib group) (fun never => nomatch never)
      (values := Spec.ProjectionPair.values) (value := .bvar 0) (n := 1) (us := [])
      (ans := target M group) (v := intended M group) answer permit rfl rfl arguments rfl
  rw [sel.unique second_read] at proj result
  exact ⟨proj,result⟩

/-- Both policies come from admitted declarations. The displayed
second type is unique. Disabling the permission removes every answer
while leaving the constructor and the supplied arguments unchanged. -/
theorem contrast :
    ∃ onPage : PairPage M true, ∃ offPage : PairPage M false,
      (∀ z, select M lib group onPage z ↔ z = target M group) ∧
      (¬ select M lib group onPage A) ∧
      (∀ z, ¬ select M lib group offPage z) ∧
      Instances theory laws .safe ctx snd (.bvar 0) (fiber fst) := by
  obtain ⟨pos,yes⟩ := pages M lib group true
  obtain ⟨neg,_⟩ := pages M lib group false
  have unique := enabled M lib group pos yes
  exact ⟨pos,neg,unique,(fun h => nomatch (unique A).mp h),disabled M lib group neg,
    (computation M lib group pos yes ((unique _).mpr rfl)).2⟩

end PairSelection
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
