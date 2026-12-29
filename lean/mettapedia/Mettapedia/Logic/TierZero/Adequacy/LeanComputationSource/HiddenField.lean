module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AlignedProjection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordVocabulary
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A record in Prop with an unused data field

The first component is a proposition and lives in Type. The second
is a proof of the parameter and lives in Prop. Its domain in the
original constructor is a beta redex.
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

namespace HiddenField

open Lean4Lean (VLevel)
open Spec (Revision)
open Spec.Revision
open Spec.ProjectionWalk (Through Select)
open Spec.FieldGuard (Instances Pointwise)
open Spec.FieldVisibility (Covers)
open FamilyControls (Directory environment)
open PublicPage (Page)
open Files (Names)
open Ordinary (From)
open FieldIndices.Scope (position)
open Elimination (bindsAt)
open HeadLevels (origin instanceAt)
open UnseenValues (head sortAt)
open NamedContainer (TermAt)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Facts)
open CodedDerivations

def prop := Spec.Expr.sort .zero
def expansion (e : Spec.Expr) := Spec.Expr.app (.lam prop (.bvar 0)) e
def former := Spec.Expr.forallE prop prop
def ctor : Spec.Constructor :=
  ⟨`Guard.Box.make,[prop],
    [⟨prop,prop,.succ .zero,.nonrecursive⟩,
     ⟨expansion (.bvar 1),.bvar 1,.zero,.nonrecursive⟩],[]⟩
def ty : Spec.InductiveType where
  name := `Guard.Box
  type := former
  indices := []
  level := .zero
  ctors := [ctor]
def decl : Spec.InductDecl := { uvars := 0, params := [prop], types := [ty] }
def request : Layout.Request :=
  ⟨decl,false,none,Layout.data decl false,[Spec.Block.recInfo decl false 0]⟩
def laws (_ : Spec.Equation) := False
def E := request.after Spec.Env.empty
def headers := Revision.Theory.legacy .strictNeverZero
  ((Spec.Block.typeInfos decl false).foldl Spec.Env.extend Spec.Env.empty) laws

set_option maxHeartbeats 2400000 in
theorem accepted :
    Layout.Verified .v436 .strictNeverZero {} Spec.Env.empty laws request :=
  Layout.verify_sound (fuel := 60) (eqL := []) (fun _ m => nomatch m) (by decide +kernel)

theorem hidden : RowPermissions.marker request 0 = none := by decide +kernel
theorem low : ty.level ≈ VLevel.zero := by rfl
theorem separated : ctor.fields.map Spec.Field.dom ≠ ConstructorTelescopes.domains decl 0 ctor.fields :=
  by nofun

set_option smartUnfolding true in
theorem external : DisplayBlock.External (BlockNames.names decl) decl := by
  constructor <;> simp [decl,ty,ctor,former,expansion,prop,Spec.InductDecl.ctors,List.zipIdx,
    FieldViews.External,Spec.ProductFormation.signature,Spec.Expr.forallTel,Spec.Expr.mentions]

theorem closed : Spec.EnvClosed E laws := accepted.closed Spec.envClosed_empty
theorem input : PublicRecursion.Public headers .v436 request :=
  PublicRecursion.earlier accepted Spec.envClosed_empty external

def boxed (p : Spec.Expr) := Spec.Expr.app (.const ty.name []) p
def info : Spec.Check.StructRec :=
  ⟨0,1,0,false,ctor.name,0,2,[prop],.zero,[prop,prop,expansion (.bvar 1)],boxed (.bvar 2)⟩

theorem family : E.lookup ty.name = some (.inductInfo ty.name 0 former 1 0 0
    [ty.name] [ctor.name] false false false) :=
  accepted.present List.mem_cons_self

theorem maker : E.lookup ctor.name = some (.ctorInfo ctor.name 0 info.ctorTy ty.name 0 1 2 false) :=
  accepted.present (List.mem_cons_of_mem _ List.mem_cons_self)

theorem record : Spec.Check.structRec? E ty.name = some info := by
  unfold Spec.Check.structRec?
  rw [family]
  dsimp only
  rw [maker]
  rfl


def ctx : List Spec.LocalDecl := [.cdecl (.bvar 1),.cdecl prop,.cdecl prop]
def params : List Spec.Expr := [.bvar 2]
def vals : List Spec.Expr := [.bvar 1,.bvar 0]
def obj := (Spec.Expr.const ctor.name []).appN (params ++ vals)
def tail := Spec.Expr.forallE prop (.forallE (expansion (.bvar 3)) (boxed (.bvar 4)))

theorem variableType {i : Nat} {t : Spec.Expr} (hit : Spec.LocalTyLookup ctx i t) :
    Instances E laws .safe ctx (.bvar i) (.bvar i) t :=
  fun _ us _ => .bvar (Spec.LocalTyLookup.instL us hit)

theorem parameter : Instances E laws .safe ctx (.bvar 2) (.bvar 2) prop :=
  variableType (.succ (.succ .zeroC))

theorem proof : Instances E laws .safe ctx (.bvar 0) (.bvar 0) (expansion (.bvar 2)) := by
  have plain : Instances E laws .safe ctx (.bvar 0) (.bvar 0) (.bvar 2) := variableType .zeroC
  have beta : Instances E laws .safe ctx (expansion (.bvar 2)) (.bvar 2) prop := by
    intro U ls wf
    exact .beta (A := prop) (e := .bvar 0) (B := prop) (.bvar .zeroC) (parameter U ls wf)
  exact fun U ls wf => .defeqDF (.symm (beta U ls wf)) (plain U ls wf)

theorem args : Through (Spec.ProjectionBeta.arguments E laws .safe ctx) 0
    (info.ctorTy.instL []) params tail := .enter parameter .stop

theorem path : Through (Spec.ProjectionBeta.arguments E laws .safe ctx) 0
    (info.ctorTy.instL []) (params ++ vals) (boxed (.bvar 2)) :=
  .enter parameter (.enter (variableType (.succ .zeroC)) (.enter proof .stop))

theorem subject : AlignedProjection.Subject request ty 0 ctor E laws ctx info [] params []
    obj obj tail where
  closed := closed
  record := record
  ctor := rfl
  level := by rfl
  np := rfl
  ni := rfl
  ti := rfl
  ci := rfl
  nf := rfl
  levelScope := by decide
  typed := by
    have app : Through (Spec.ProjectionBeta.arguments E laws .safe ctx) 0
        (former.instL []) params prop := .enter parameter .stop
    exact Spec.ProjectionBeta.applied app
      (Spec.ProjectionBeta.constant family (by decide) (by decide) rfl)
  same := Spec.ProjectionBeta.applied path
    (Spec.ProjectionBeta.constant maker (by decide) (by decide) rfl)
  args := args


open Spec.ProjectionObligations (required)

def shown := AlignedProjection.opened decl 0 ctor [] params
def grades := (RecordFields.levels ctor).map (VLevel.inst [])

theorem needed :
    required ty.name obj 0 1 tail = [(1,expansion (.bvar 2))] ∧
    required ty.name obj 0 1 shown = [(1,.bvar 2)] :=
  ⟨rfl,rfl⟩

theorem second {body f : Spec.Expr} (only : required ty.name obj 0 1 body = [(1,f)]) :
    Covers ty.name obj 0 1 (info.lT.inst []) grades body := by
  intro q h u hit
  rw [Nat.sub_zero,only,List.mem_singleton] at h
  subst q
  change some VLevel.zero = some u at hit
  cases hit
  exact fun _ _ => rfl

theorem visible : AlignedProjection.VisibleAt ty info ctor [] obj 1 tail shown :=
  ⟨second needed.1,second needed.2⟩

theorem blocked :
    ¬ Covers ty.name obj 0 0 (info.lT.inst []) grades tail ∧
    ¬ Covers ty.name obj 0 0 (info.lT.inst []) grades shown ∧
    ¬ ∀ u ∈ grades, Pointwise (info.lT.inst []) u := by
  have no : ¬ Pointwise (info.lT.inst []) (.succ .zero) :=
    fun h => Nat.succ_ne_zero 0 (h [] rfl)
  exact ⟨fun h => no (h (0,prop) List.mem_cons_self _ rfl),
         fun h => no (h (0,prop) List.mem_cons_self _ rfl),
         fun h => no (h _ List.mem_cons_self)⟩

set_option maxHeartbeats 2400000 in
theorem reference (pg : Spec.ProjGuardPolicy) :
    Spec.Check.check true pg E [] [] 0 .safe 64 ctx
      (.proj ty.name 1 obj) (.bvar 0) (.bvar 2) = true ∧
    Spec.Check.check true pg E [] [] 0 .safe 64 ctx
      (.proj ty.name 0 obj) (.bvar 1) prop = false := by
  cases pg <;> rw [E,Layout.Request.after,Spec.Env.foldl_extend_empty] <;> decide +kernel


variable {N : Type} (M : Places N) (lib : Directory N) (group : N)

noncomputable section

def directory : Directory N :=
  { lib with fields := fun n => if n = ty.name then (group,0) else lib.fields n }

abbrev vars : List (Ty H Empty) := [expr,expr,expr]
abbrev here := LevelAgreement.context vars 0
abbrev P : T (Names N) here expr := .var (.succ (.succ .zero))
abbrev Q : T (Names N) here expr := .var (.succ .zero)
abbrev b : T (Names N) here expr := .var .zero

def localAt : Nat → Option (T (Names N) here expr)
  | 0 => some b
  | 1 => some Q
  | 2 => some P
  | _ => none

def recursor (i : Nat) (ls : List VLevel) : T (Names N) here head :=
  InductiveAdmission.recursorAt noSorts
    (InductiveAdmission.memberAt noSorts (instanceAt M vars 0 group ls) (position i))
    (origin M vars 0 .zero)

def scope : Scope (Names N) here :=
  RecordVocabulary.target M vars (directory lib group) group decl localAt (recursor M group)

def locals : Facts Judged (Names N) here :=
  [bindsAt noSorts b P,bindsAt noSorts Q (sortAt noSorts (origin M vars 0 .zero)),
    bindsAt noSorts P (sortAt noSorts (origin M vars 0 .zero))]

def intended : T (Names N) here expr :=
  RecordParameters.builder (instanceAt M vars 0 group []) first [P]

def receiver : T (Names N) here expr := ContainerInstance.applyArgs (intended M group) [Q,b]

abbrev BoxPage (M : Places N) := Page M headers .v436 request

def query (page : BoxPage M) (z : TermAt N vars 0 expr) :=
  IssuedProjection.Compare M vars [(group,page.line)] group [] (locals M) (scope M lib group)
    ty.name 0 [P] [] (receiver M group) 1 (intended M group) z

end

theorem pages : ∃ p : BoxPage M, p.src = environment M (directory lib group) 0 :=
  FamilyControls.pages M _ input rfl

theorem clean : ∀ q ∈ locals M, IssuedRecord.Local q := by
  intro q h
  simp only [locals,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> exact IssuedRecord.binding _ _

theorem location : (scope M lib group).recordAt ty.name = (constant group,position 0) := by
  simp [scope,RecordVocabulary.target,directory]

theorem object : (scope M lib group).write obj = some (receiver M group) := by
  obtain ⟨page,_⟩ := pages M lib group
  have slot : (⟨0,0,ctor⟩ : Spec.ConstructorOrder.Slot) ∈ Spec.ConstructorOrder.table decl :=
    Spec.ConstructorOrder.member.mpr ⟨ty,rfl,rfl⟩
  have name := RecordVocabulary.constructor M vars (directory lib group) group localAt
    (recursor M group) page [] (j := 0) (i := 0) (c := ctor) rfl slot
  have written : (scope M lib group).write (.const ctor.name []) =
      some (UnseenValues.const (CopiedConstructors.nameAt noSorts
        (instanceAt M vars 0 group []) first first)) :=
    congrArg (fun h => some (UnseenValues.const h)) name
  exact FamilyViews.write_spine (is := params ++ vals) (args := [P,Q,b]) written rfl

variable (page : BoxPage M) (source : page.src = environment M (directory lib group) 0)

include source in
theorem vocabulary : RenderedProjection.Vocabulary M vars page (scope M lib group) [] :=
  RecordVocabulary.shared M vars (directory lib group) group localAt (recursor M group) source rfl

include page in
theorem names : RecordAssignment.Named decl (scope M lib group) (instanceAt M vars 0 group []) [] :=
  RecordVocabulary.named M vars (directory lib group) group localAt (recursor M group) page []

theorem read :
    Select (IssuedProjection.test M vars [(group,page.line)] (scope M lib group) (locals M)
      (decl.resultLevel.inst []) true) ty.name obj 0 1 shown (.bvar 2) := by
  refine .later (fun never => nomatch never) (.here ?_)
  refine ⟨VLevel.zero,by decide,by decide +kernel,P,rfl,?_⟩
  exact LocalBinding.lookup (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))


theorem fit : ScopedConstructors.arguments (scope M lib group) params = some [P] := rfl

include source in
theorem answer (z : TermAt N vars 0 expr) : query M lib group page z ↔ z = P := by
  have eq := AlignedProjection.selection M vars page (ps := params) (lib := [(group,page.line)])
    (by simp) (clean M) (ls := []) (fun _ m => nomatch m) List.mem_cons_self rfl rfl
    (fit M lib group) (j := 0) (ty := ty) (c := ctor) (by decide)
    rfl rfl (location M lib group) (vocabulary M lib group page source)
    (names M lib group page) (object M lib group) (n := 1) (us := [])
    (v := intended M group) (ans := z) (by decide)
  refine eq.trans ?_
  constructor
  · rintro ⟨_,_,_,a,repr,sel⟩
    rw [sel.unique (read M lib group page)] at repr
    exact (Option.some.inj repr).symm
  · rintro rfl
    exact ⟨rfl,true,.guarded hidden rfl,_,rfl,read M lib group page⟩

theorem permit : ∀ ci, E.lookup info.ctorNm = some ci → Spec.constAllowed .safe ci := by
  intro ci hit
  change E.lookup ctor.name = _ at hit
  rw [maker] at hit
  cases hit
  decide

theorem computation :
    ∃ p : BoxPage M,
      (∀ z, query M lib group p z ↔ z = P) ∧
      Instances E laws .safe ctx (.proj ty.name 1 obj) (.bvar 0) (.bvar 2) := by
  obtain ⟨p,h⟩ := pages M lib group
  have yes := answer M lib group p h
  obtain ⟨_,_,⟨_,_,sel⟩,_,result⟩ :=
    AlignedProjection.checked M vars p (ps := params) (lib := [(group,p.line)])
      (by simp) (clean M) (ls := []) (fun _ m => nomatch m) List.mem_cons_self rfl rfl
      (fit M lib group) (j := 0) (ty := ty) (c := ctor) (by decide) rfl rfl
      (location M lib group) (vocabulary M lib group p h) (names M lib group p)
      (object M lib group) subject
      (n := 1) (us := []) (v := intended M group) (ans := P)
      ((yes _).mpr rfl) permit (values := vals) (value := .bvar 0)
      rfl rfl path rfl ⟨{},Spec.Env.empty,laws,_,accepted,.refl _,fun _ x => x⟩
      (fun _ _ _ => visible)
  rw [sel.unique (read M lib group p)] at result
  exact ⟨p,yes,result⟩

end HiddenField
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
