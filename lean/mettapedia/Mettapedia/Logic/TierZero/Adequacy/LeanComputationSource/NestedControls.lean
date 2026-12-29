module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyControls
public import Mettapedia.Languages.Lean.Spec.Versions.BlockLayoutControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Two containers in the same nested declaration

A and B were declared together. T has a field of type A T, so
both A T and B T participate. The names of their constructors stay
in the earlier group. The new group publishes three recursors.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace NestedControls

open Elimination (block)
open FieldIndices (Scope)
open Ordinary (context params)
open Files (Names Issued)
open DeclarationOrder (Library)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.Core
open Spec.Revision.BlockLayoutControls
open Spec.Revision.CanonicalRecursion (display)
open PublicPage (Page)
open FamilyControls (Directory environment)

variable {N : Type} {M : Places N}

def outerBlock := family whole
  (BlockLayoutControls.head :: whole.types.tail.map fun _ => Features.auxiliary BlockLayoutControls.head twin)

def stage := before.append (Block.typeInfos whole false)

theorem initial :
    replay AxiomPolicy.standard 60 Theory.empty [] [.family pairNew] = true ∧
    checkBlock AxiomPolicy.standard before (rulesAfter [] [.family pairNew]) 60 outerBlock [pairNew] = true := by
  have two := whole_admitted
  change replay AxiomPolicy.standard 60 Theory.empty [] [.family pairNew,.family outerBlock] = true at two
  rw [replay,replayFrom,replayFrom,replayFrom,Bool.and_eq_true,Bool.and_true] at two
  rw [replay,replayFrom,replayFrom,Bool.and_true]
  exact two

theorem checked : Revision.Family AxiomPolicy.standard before outerBlock := by
  have known := (from_empty initial.1).2
  have second := initial.2
  rw [checkBlock,Bool.and_eq_true] at second
  exact family_sound known.laws second.1

theorem input : NestedOwners.Input stage .v438 outerBlock :=
  NestedOwners.revised checked (from_empty initial.1).1.valid

theorem fields : DisplayBlock.External (PublishedNames.names whole) whole := by
  constructor <;> simp [whole,outer,innerA,innerB,BlockLayoutControls.field,
    InductDecl.ctors,List.zipIdx,FieldViews.External,ProductFormation.signature,
    Spec.Expr.forallTel,Spec.Expr.mentions]

theorem uniform : ContainerParameters.Available whole := by
  have good : ContainerParameters.Allowed whole 0 tree := by
    unfold ContainerParameters.Allowed
    decide +kernel
  intro j C hit
  obtain ⟨ty,seen,kind⟩ := Option.bind_eq_some_iff.mp hit
  have lt : j < 3 := (List.getElem?_eq_some_iff.mp seen).1
  have casesAt : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesAt with rfl | rfl | rfl <;>
    simp [whole,outer,innerA,innerB] at seen <;> subst ty <;>
    simp at kind
  · subst C; simpa [copy] using good
  · subst C; simpa [copy] using good

theorem available (M : Places N) (lib : Directory N) :
    ∃ page : Page M stage .v438 outerBlock, page.src = environment M lib 0 :=
  PublicPage.uniform input fields uniform _ rfl

theorem addresses :
    whole.norig = 1 ∧ whole.ntypes = 3 ∧ PublishedNames.names whole =
      [`T,`T.leaf,`T.node,`T.rec,`T.rec_1,`T.rec_2] := by
  exact ⟨rfl,rfl,rfl⟩

theorem copied :
    `A.mk ∉ PublishedNames.names whole ∧ `B.mk ∉ PublishedNames.names whole ∧
      `T.ofA ∉ PublishedNames.names whole ∧ `T.ofB ∉ PublishedNames.names whole := by
  rw [addresses.2.2]
  simp only [List.mem_cons,List.not_mem_nil,← nameEqB_iff]
  decide +kernel

theorem changed_arity :
    ¬ ContainerParameters.Allowed whole 0 (.const `T [.zero]) ∧
    ¬ ContainerParameters.Allowed whole 0 (.const `T.node []) ∧
    ¬ ContainerParameters.Allowed whole 0 (.const `T.rec_1 []) := by
  unfold ContainerParameters.Allowed
  decide +kernel


open Elimination (under)
open UnseenValues (head declared headSays)
open MotiveTable (member)
open InductiveAdmission (declaration)
open ContainerAccess (Supplies)
open Articles (scheme)
open HeadInstantiation (inContext)

abbrev earlier := FamilyControls.current pairNew

theorem pair_input : PublicRecursion.Public earlier .v438 pairNew := by
  apply FamilyControls.from_initial
  · have yes := initial.1
    rw [replay,replayFrom,replayFrom,Bool.and_true] at yes
    exact yes
  · change DisplayBlock.External (BlockNames.names pair) pair
    constructor <;> simp [pair,former,BlockLayoutControls.field,BlockLayoutControls.type,
      InductDecl.ctors,List.zipIdx,FieldViews.External,ProductFormation.signature,
      Spec.Expr.forallTel,Spec.Expr.mentions]

theorem earlier_page (M : Places N) (lib : Directory N) :
    ∃ page : Page M earlier .v438 pairNew, page.src = environment M lib 0 :=
  FamilyControls.pages M lib pair_input rfl

theorem plain_mode (page : Page M earlier .v438 pairNew) :
    page.mode = EquationPermission.large := by
  have same : page.flags = twin :=
    Option.some.inj (page.read.symm.trans (show RowPermissions.choices pairNew 0 = some twin from rfl))
  rw [PublicPage.Page.mode,same]
  rfl

theorem publish (t : T (Names N) (params 0) scheme) : LevelTransport.publish t = t := by
  have same : LevelTransport.reverse (N := N) 0 = fun _ x => x := by
    funext s x
    nomatch x
  rw [LevelTransport.publish,same,rename_id]
  rfl

theorem shifted (t : T (Names N) [] scheme) : inContext [expr] t = under t := by
  unfold inContext under weaken
  exact congrArg (fun r => rename r t) (by funext s x; nomatch x)

variable (pairPage : Page M earlier .v438 pairNew) {old : Library N} {a : N}

theorem mounted (present : (a,pairPage.line) ∈ old) (i : Nat) :
    Supplies (Issued old) (FamilyFormation.below expr (context N 0))
      (under (member (declared (constant a)) i)) 1 := by
  have headAt :
      From (Issued old) ⟨[expr],[],headSays (declared (constant a)) (under pairPage.header)⟩ := by
    rw [HeadInstantiation.lookup (facts := []) (fun _ x => nomatch x) (fun _ x => nomatch x)]
    have same : pairPage.line = pairPage.header := publish _
    exact ⟨_,present,by rw [same]; exact (shifted _).symm⟩
  have args : ContainerAccess.Parameters 1 pairPage.text :=
    ContainerAccess.written pairPage.written
  have depth : ContainerAccess.Parameters 1 (under pairPage.text) := by
    have result := args.map (Δ := expr :: params pairNew.d.uvars) (fun _ x => .var (.succ x))
    rw [RecursorSubstitution.apply,bind_var_eq_rename (rho := fun _ x => .succ x)] at result
    exact result
  have permit : From (Issued old) ⟨[expr],[],EquationPermission.ask (under pairPage.mode)⟩ := by
    rw [plain_mode]
    exact (EquationPermission.available noParameters M (D := From (Issued old))
      (pageOf logicText).derivesBy_closed []).1
  refine ⟨declared (constant a),FieldIndices.Scope.position i,
    under pairPage.result,under pairPage.mode,under (RecursorAdmission.marking pair),
    under pairPage.text,?_,depth,headAt,permit⟩
  rw [MotiveTable.after_member]
  rfl


/-- The declarations of A and B have already been published under
a single library name. Their member slots identify the two heads. -/
noncomputable def installed (parent : N) : Scope (Names N) (params 0) :=
  MotiveInstance.actual pairPage.src (declared (constant parent)) .zero pair

theorem installed_name (parent : N) {i : Nat} (early : i < pair.norig) :
    (installed pairPage parent).constantAt (pair.typeName i) [] =
      member (declared (constant parent)) i := by
  have distinct : (PublishedNames.names pair).Nodup := by
    change (PublishedNames.names pairNew.d).Nodup
    rw [PublishedNames.records pairPage.input.shape]
    exact pairPage.input.distinct
  have found := (PublishedNames.member_iff distinct).mpr ⟨early,rfl⟩
  have result := MotiveInstance.at_name pairPage.src (declared (constant parent)) .zero found
  exact result

theorem linked (parent : N) :
    ∃ page : Page M stage .v438 outerBlock, page.src = installed pairPage parent := by
  apply PublicPage.uniform input fields uniform
  exact pairPage.levels

theorem access (visible : (a,pairPage.line) ∈ old) (i : Nat) :
    NestedMajor.Access (r := outerBlock) old (installed pairPage a) i := by
  intro C origin
  change whole.containerOf _ = some C at origin
  obtain ⟨ty,seen,kind⟩ := Option.bind_eq_some_iff.mp origin
  have lt : i < 3 := (List.getElem?_eq_some_iff.mp seen).1
  have casesAt : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases casesAt with rfl | rfl | rfl <;>
    simp [whole,outer,innerA,innerB] at seen <;> subst ty <;> simp at kind
  · subst C
    change Supplies (Issued old) (FamilyFormation.below expr (context N 0))
      (under ((installed pairPage a).constantAt (pair.typeName 0) [])) 1
    rw [installed_name _ _ (by decide +kernel)]
    exact mounted pairPage visible 0
  · subst C
    change Supplies (Issued old) (FamilyFormation.below expr (context N 0))
      (under ((installed pairPage a).constantAt (pair.typeName 1) [])) 1
    rw [installed_name _ _ (by decide +kernel)]
    exact mounted pairPage visible 1

theorem missing_parent (i : Nat) :
    ¬ Supplies (Issued ([] : Library N)) (FamilyFormation.below expr (context N 0))
      (under (member (declared (constant a)) i)) 1 := by
  rintro ⟨g,k,l,e,r,b,matchHead,_,proofOfOwner,_⟩
  rw [MotiveTable.after_member] at matchHead
  change InductiveAdmission.memberAt noSorts (declared (constant a)) (FieldIndices.Scope.position i) =
    InductiveAdmission.memberAt noSorts g k at matchHead
  cases matchHead
  obtain ⟨s,impossible,_⟩ := (HeadInstantiation.lookup (facts := []) (fun _ x => nomatch x)
    (fun _ x => nomatch x)).mp proofOfOwner
  exact List.not_mem_nil impossible


open PublicAnswers (equationScope)
open EquationRendering (Writes)
open UnseenValues (convert)
open FieldIndices.Scope (position)
open ConstructorOrder (Slot)

theorem no_access (parent : N) :
    ¬ NestedMajor.Access (r := outerBlock) [] (installed pairPage parent) 1 := by
  intro allowed
  have authorized := allowed (copy `A) (show outerBlock.d.containerOf 1 = some (copy `A) from rfl)
  change Supplies (Issued ([] : Library N)) (FamilyFormation.below expr (context N 0))
    (under ((installed pairPage parent).constantAt (pair.typeName 0) [])) 1 at authorized
  rw [installed_name _ _ (by decide +kernel)] at authorized
  exact missing_parent 0 authorized

theorem majors (parent : N) (page : Page M stage .v438 outerBlock)
    (connected : page.src = installed pairPage parent) {j : Nat} (within : j < 3) :
    From (Issued [(parent,pairPage.line)]) ⟨params 0,context N 0,
      MajorInputs.ask page.text (position j)⟩ :=
  NestedMajor.permitted page.input _ page.written within
    (by rw [connected]; exact access pairPage List.mem_cons_self _)

theorem table_size : (ConstructorOrder.table (display whole)).length = 4 := by rfl

theorem computes (C : GuardedPremises.Interpretation (Names N))
    (parent child : N) (page : Page M stage .v438 outerBlock)
    (connected : page.src = installed pairPage parent)
    {i : Nat} {s : Slot} (atSlot : (ConstructorOrder.table (display whole))[i]? = some s) :
    ∃! out, Writes (equationScope page child .zero)
      (page.policy.equation (display whole) i s.family s.ctor) out ∧
      From (Issued [(child,page.line),(parent,pairPage.line)]) ⟨params 0,context N 0,
        convert out.left out.right out.type⟩ := by
  have enabled : page.policy.computes = true := by
    rw [FamilyControls.explicit page
      (show RowPermissions.choices outerBlock 0 = some BlockLayoutControls.head from rfl)]
    rfl
  have allowed : NestedMajor.Access (r := outerBlock)
      [(child,page.line),(parent,pairPage.line)] page.src s.family := by
    rw [connected]
    exact access pairPage (List.mem_cons_of_mem _ List.mem_cons_self) _
  exact IssuedRecursor.at_rule page C (a := child) (old :=
    [(child,page.line),(parent,pairPage.line)]) List.mem_cons_self
      (m := .zero) (show VLevel.zero.WF 0 from trivial) atSlot enabled allowed

theorem both (M : Places N) (lib : Directory N) (parent : N) :
    ∃ (previous : Page M earlier .v438 pairNew) (page : Page M stage .v438 outerBlock),
      page.src = installed previous parent ∧
      (∀ j, j < 3 → From (Issued [(parent,previous.line)]) ⟨params 0,context N 0,
        MajorInputs.ask page.text (position j)⟩) ∧
      ¬ NestedMajor.Access (r := outerBlock) [] page.src 1 := by
  obtain ⟨previous,_⟩ := earlier_page M lib
  obtain ⟨page,connected⟩ := linked previous parent
  exact ⟨previous,page,connected,fun _ h => majors previous parent page connected h,
    connected.symm ▸ no_access previous parent⟩


/-- Removing the earlier line removes even the semantic license,
independently of the number and contents of the supplied arguments. -/
theorem no_licence (parent : N) (k : Nat)
    (xs : List (T (Names N) [expr] expr)) :
    ¬ MajorSteps.Licensed (Issued ([] : Library N)) ([] : Facts Judged (Names N) [expr])
        (ContainerInstance.applyArgs (UnseenValues.const
          (member (declared (constant parent)) k)) xs) := by
  intro allowed
  obtain ⟨_,_,_,_,known,_⟩ := ContainerAccess.requires (ContainerAccess.clean [])
    (hs := []) (fun _ x => nomatch x) xs allowed
  obtain ⟨_,absent,_⟩ := (HeadInstantiation.lookup (facts := []) (fun _ x => nomatch x)
    (fun _ x => nomatch x)).mp known
  exact List.not_mem_nil absent

end NestedControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
