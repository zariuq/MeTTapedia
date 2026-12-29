module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AlignedProjection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PairSelection
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A dependent pair with two different domain expressions

The signature uses B a. The displayed field uses (fun x => B x) a.
The declaration, permission and both universe parameters are real.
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

namespace DisplayedPair

open Lean4Lean (VLevel)
open Spec (Revision)
open Spec.Revision
open Spec.ProjectionPair
open FamilyControls (Directory environment current)
open PublicPage (Page)
open Files (Names)
open Ordinary (From)
open FieldIndices.Scope (position)
open HeadLevels (instanceAt)
open NamedContainer (TermAt)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open Spec.FieldGuard (Instances)
open Spec.ProjectionWalk (Through Select)
open PairSelection (directory scope vars a A b B receiver intended locals recursor localAt)

def expanded : Spec.Expr :=
  .app (.lam (.bvar 2) (.app (.bvar 2) (.bvar 0))) (.bvar 0)

def maker : Spec.Constructor :=
  { ctor with fields := [⟨.bvar 1,.bvar 1,u,.nonrecursive⟩,⟨cod,expanded,v,.nonrecursive⟩] }

def owner := { ty with ctors := [maker] }
def groupDecl := { decl with types := [owner] }

def request : Layout.Request :=
  ⟨groupDecl,false,some [features],Layout.data groupDecl false,
    [(Spec.Recursors.declared features).record groupDecl false 0]⟩

set_option maxHeartbeats 2600000 in
theorem accepted : HistoryControls.initial request = true := by decide +kernel

theorem different :
    maker.fields.map Spec.Field.dom ≠ ConstructorTelescopes.domains groupDecl 0 maker.fields :=
  by nofun

set_option smartUnfolding true in
theorem external : DisplayBlock.External (BlockNames.names request.d) request.d := by
  constructor <;> simp [request,groupDecl,decl,owner,ty,maker,ctor,cod,expanded,dep,Spec.InductDecl.ctors,
    List.zipIdx,FieldViews.External,Spec.ProductFormation.signature,Spec.Expr.forallTel,Spec.Expr.mentions]

abbrev published := HistoryControls.admitted request
abbrev E := published.visible
abbrev eqs := published.equations

theorem closed : Spec.EnvClosed E eqs := (HistoryControls.first accepted).valid.hidden

theorem present {ci : Spec.ConstInfo} (mem : ci ∈ request.records) :
    E.lookup ci.name = some ci.hideProof := by
  have checked := accepted
  rw [HistoryControls.initial,Revision.Core.checkBlock,Bool.and_eq_true] at checked
  have ok := Revision.Core.family_sound (eqL := []) (fun _ m => nomatch m)
    checked.1
  exact Spec.Env.lookup_hideProofs ((ok.verified Revision.Theory.init).present mem)

theorem former : E.lookup `Guard.Pack = some (.inductInfo `Guard.Pack 2 family 2 0 0
    [`Guard.Pack] [`Guard.Pack.mk] false false false) :=
  present (ci := .inductInfo `Guard.Pack 2 family 2 0 0
    [`Guard.Pack] [`Guard.Pack.mk] false false false) List.mem_cons_self

theorem made : E.lookup `Guard.Pack.mk = some (.ctorInfo `Guard.Pack.mk 2
    header.ctorTy `Guard.Pack 0 2 2 false) :=
  present (ci := .ctorInfo `Guard.Pack.mk 2 header.ctorTy `Guard.Pack 0 2 2 false)
    (List.mem_cons_of_mem _ List.mem_cons_self)

theorem record : Spec.Check.structRec? E owner.name = some header := by
  change Spec.Check.structRec? E `Guard.Pack = _
  unfold Spec.Check.structRec?
  rw [former]
  dsimp only
  rw [made]
  rfl


theorem localType {i : Nat} {t : Spec.Expr} (hit : Spec.LocalTyLookup ctx i t) :
    Instances E eqs .safe ctx (.bvar i) (.bvar i) t :=
  fun _ us _ => .bvar (Spec.LocalTyLookup.instL us hit)

theorem supplied : Through (Spec.ProjectionBeta.arguments E eqs .safe ctx) 0
    (header.ctorTy.instL levels) args afterParams :=
  .enter (localType (.succ (.succ (.succ .zeroC)))) (.enter (localType (.succ (.succ .zeroC))) .stop)

theorem arguments : Through (Spec.ProjectionBeta.arguments E eqs .safe ctx) 0
    (header.ctorTy.instL levels) (args ++ Spec.ProjectionPair.values) result :=
  .enter (localType (.succ (.succ (.succ .zeroC)))) (.enter (localType (.succ (.succ .zeroC)))
    (.enter (localType (.succ .zeroC)) (.enter (localType .zeroC) .stop)))

theorem typed : Instances E eqs .safe ctx result result (.sort top) := by
  have head : Instances E eqs .safe ctx (.const owner.name levels)
      (.const owner.name levels) (family.instL levels) :=
    Spec.ProjectionBeta.constant former (by decide) (by decide) rfl
  have inputs : Through (Spec.ProjectionBeta.arguments E eqs .safe ctx) 0 (family.instL levels)
      args (.sort top) :=
    .enter (localType (.succ (.succ (.succ .zeroC)))) (.enter (localType (.succ (.succ .zeroC))) .stop)
  exact Spec.ProjectionBeta.applied inputs head

theorem subject : AlignedProjection.Subject request owner 0 maker E eqs ctx header levels args []
    obj obj afterParams where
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
  typed := typed
  same := Spec.ProjectionBeta.applied arguments
    (Spec.ProjectionBeta.constant made (by decide) (by decide) rfl)
  args := supplied


def endpoint : Spec.Expr :=
  .app (.lam (.bvar 3) (.app (.bvar 3) (.bvar 0))) fst

theorem distinct : endpoint ≠ fiber fst := by nofun

variable {N : Type} (M : Places N) (lib : Directory N) (group : N)

noncomputable def target : T (Names N) PairSelection.here expr :=
  AppliedFamily.appAt noSorts
    (Scope.lam A (AppliedFamily.appAt noSorts (under B) (.var .zero)))
    (Scope.project (constant group,first) 0 (receiver M group))

theorem written : (scope M lib group).write endpoint = some (target M group) := by
  have firstAt : (scope M lib group).write fst =
      some (Scope.project (constant group,first) 0 (receiver M group)) := by
    change (scope M lib group).write (.proj ty.name 0 obj) = _
    rw [Scope.write,PairSelection.object,PairSelection.directory_at]
    rfl
  rw [endpoint,Scope.write,firstAt]
  rfl

theorem read :
    Select (fun e => ((scope M lib group).write e).isSome = true) owner.name obj 0 1
      (AlignedProjection.opened groupDecl 0 maker levels args) endpoint := by
  refine .later (fun _ => ?_) (.here ?_)
  · exact show ((scope M lib group).write (.bvar 3)).isSome = true from rfl
  · exact show ((scope M lib group).write endpoint).isSome = true from
      Option.isSome_iff_exists.mpr ⟨_,written M lib group⟩


abbrev DisplayPage (M : Places N) := Page M (current request) .v438 request

theorem pages :
    ∃ p : DisplayPage M, p.src = environment M (directory lib group) 2 :=
  FamilyControls.pages M _ (FamilyControls.from_initial accepted external) rfl

noncomputable def query (page : DisplayPage M) (ans : TermAt N vars 2 expr) :=
  IssuedProjection.Compare M vars [(group,page.line)] group levels (locals M) (scope M lib group)
    owner.name 0 PairSelection.supplied [] (receiver M group) 1 (intended M group) ans

variable (page : DisplayPage M)
    (source : page.src = environment M (directory lib group) 2)

include source in
theorem vocabulary : RenderedProjection.Vocabulary M vars page (scope M lib group) levels :=
  RecordVocabulary.shared M vars (directory lib group) group localAt (recursor M group) source rfl

include page in
theorem names : RecordAssignment.Named groupDecl (scope M lib group)
    (instanceAt M vars 2 group levels) levels :=
  RecordVocabulary.named M vars (directory lib group) group localAt (recursor M group) page levels

include source in
theorem unique (z : TermAt N vars 2 expr) : query M lib group page z ↔ z = target M group := by
  have eq := AlignedProjection.selection M vars page (ps := args) (lib := [(group,page.line)])
    (by simp) (PairSelection.clean M) PairSelection.valid_levels List.mem_cons_self rfl rfl
    (PairSelection.typedArgs M lib group) (j := 0) (ty := owner) (c := maker) (by decide)
    rfl rfl (PairSelection.directory_at M lib group) (vocabulary M lib group page source)
    (names M lib group page) (PairSelection.object M lib group) (n := 1) (us := [])
    (v := intended M group) (ans := z) (by decide)
  refine eq.trans ?_
  constructor
  · rintro ⟨_,_,_,a,repr,sel⟩
    rw [sel.unique (read M lib group)] at repr
    exact Option.some.inj (repr.symm.trans (written M lib group))
  · rintro rfl
    exact ⟨rfl,false,.declared rfl rfl,_,written M lib group,read M lib group⟩


theorem permit : ∀ ci, E.lookup header.ctorNm = some ci → Spec.constAllowed .safe ci := by
  intro ci hit
  change E.lookup `Guard.Pack.mk = _ at hit
  rw [made] at hit
  cases hit
  decide

/-- An accepted answer and the computation at the displayed type,
without assuming formation at the point where it is used. -/
theorem computation :
    ∃ p : DisplayPage M,
      (∀ z, query M lib group p z ↔ z = target M group) ∧
      Instances E eqs .safe ctx snd snd endpoint ∧
      Instances E eqs .safe ctx snd (.bvar 0) endpoint := by
  obtain ⟨p,h⟩ := pages M lib group
  have yes := unique M lib group p h
  obtain ⟨_,_,⟨_,_,sel⟩,congr,compute⟩ :=
    AlignedProjection.checked M vars p (ps := args) (lib := [(group,p.line)])
      (by simp) (PairSelection.clean M) PairSelection.valid_levels List.mem_cons_self rfl rfl
      (PairSelection.typedArgs M lib group) (j := 0) (ty := owner) (c := maker) (by decide)
      rfl rfl (PairSelection.directory_at M lib group) (vocabulary M lib group p h)
      (names M lib group p) (PairSelection.object M lib group) subject
      (n := 1) (us := []) (v := intended M group) (ans := target M group)
      ((yes _).mpr rfl) permit (values := Spec.ProjectionPair.values) (value := .bvar 0)
      rfl rfl arguments rfl
      ⟨.standard,Revision.Theory.empty,[],60,[],Revision.Theory.init,
        (fun _ m => nomatch m),accepted,.refl _,(fun _ x => x)⟩
      (fun impossible => nomatch impossible)
  rw [sel.unique (read M lib group)] at congr compute
  exact ⟨p,yes,congr,compute⟩

end DisplayedPair
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
