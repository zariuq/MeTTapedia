module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalConversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleJoining
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An indexed family after a generated recursor and a definition

The constructor takes a natural number `m` and returns
`Box (Nat.add m m)`. Its result index uses the published definition
under a fresh binder. The type former is available temporarily while
checking the constructor. Its constructor and recursor are not.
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
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying primitive headSays sameHead declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy natDecl natInductInfo natName natZeroName natSuccName)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE binTy)
open Spec.CheckControls (addVal)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open OriginalArticle (Steps)
open Execution (Checks)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host env)
open NaturalPublication (line oneLevel header family)
open NaturalEquations (scope library theory)
open IndependentWitnesses (Piece)
open MixedFamily (Questions)
open MixedHistory (Plan Decision)
open Lean4Lean (VLevel)

open Spec (Expr LocalDecl InductDecl InductiveType Features Env)
open Spec.Revision.Layout (Request)
open NaturalHistory (one carrier seed addition)
open NaturalMembers (typeOf)
open PublishedAddition (file resultOf)
open AppliedFamily (field appAt)
open OpenContributions (Extension)
open UnseenValues (const headSays sameHead defined)
open ConstructorLookup (first)
open Elimination (inside under)
open HeadLevels (spine)

namespace IndexedDouble

noncomputable section

abbrev source := file 1
abbrev current := resultOf `Nat.add
abbrev sortOne := Expr.sort one
abbrev plus := Expr.const `Nat.add []
abbrev box := Expr.const `Box []
abbrev doubled (x : Expr) := Expr.app (.app plus x) x
abbrev doubledVar := doubled (.bvar 0)
abbrev kind := Expr.forallE natE sortOne
abbrev resultType := Expr.app box doubledVar
abbrev signature := Expr.forallE natE resultType

def constructor : Spec.Constructor :=
  ⟨`Box.make,[],[⟨natE,natE,one,.nonrecursive⟩],[doubledVar]⟩
def former : InductiveType := ⟨`Box,kind,[natE],one,[constructor],none⟩
def decl : InductDecl := ⟨0,[],[former]⟩
def flags : Features := { Revision.HistoryControls.plain with large := true }
def request : Request :=
  ⟨decl,false,some [flags],Revision.Layout.data decl false,[(Spec.Recursors.declared flags).record decl false 0]⟩

abbrev firstRecord := Spec.Block.typeInfo decl false former
abbrev interim := current.append (Spec.Block.typeInfos decl false)

def before (U : Nat) : Scope Base (params U) :=
  let prior := (IssuedDirectory.book (NaturalSession.index .large) NaturalSession.routing).scope M U
  {prior with constantAt := fun c us =>
    if Spec.nameEqB c natName then QuotientMembers.member (spine (LevelFacts.read M U) 0 us) first
    else if Spec.nameEqB c `Nat.add then spine (LevelFacts.read M U) 1 us
    else prior.constantAt c us}

def during (U : Nat) : Scope Base (params U) :=
  {before U with constantAt := fun c us =>
    if Spec.nameEqB c `Box then spine (LevelFacts.read M U) 3 us
    else (before U).constantAt c us}

abbrev indexType := field typeOf (under seed)
def temporary : Library Symbol := [(3,publish (n := 0) (saying indexType primitive))]
abbrev pending := temporary ++ source

theorem headers : Spec.Block.typeInfos decl false = [firstRecord] := rfl
theorem existing : after [] NaturalHistory.statements = source := by
  rw [source,file,DefinitionLink.add,NaturalEquations.same_library]
  rfl

theorem theory_at : result .empty NaturalHistory.events = current := by
  rw [NaturalHistory.events,result,List.foldl_cons,Event.next_eq,List.foldl_cons,Event.next_eq]
  rfl

theorem accepted : History .standard current := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  exact (PublishedAddition.issue F PublishedAddition.usual).2.1

theorem source_ordered : (source.map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨PublishedAddition.usual.slot,NaturalMembers.ordered⟩

theorem pending_ordered : (pending.map Prod.fst).Nodup := by
  rw [pending,temporary,source,file,DefinitionLink.add,NaturalEquations.same_library,NaturalSession.library]
  decide +kernel

theorem names : request.records.map ConstInfo.name = [`Box,`Box.make,Lean4Lean.recName `Box] := rfl

theorem unused (c : Name) (h : c ∈ [`Box,`Box.make,Lean4Lean.recName `Box]) :
    current.env.lookup c = none := by
  change (theory.env.extend addition).lookup c = none
  have separate : c ≠ addition.name := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl <;> rw [Ne,← Spec.nameEqB_iff] <;> decide +kernel
  rw [Env.lookup_extend_ne _ _ separate]
  change (largeNat.records.foldl Env.extend Env.empty).lookup c = none
  rw [← Spec.Check.extendN_eq]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem open_slot : current.env.lookup firstRecord.name = none := unused _ List.mem_cons_self

theorem growth : Grows current interim := by
  rw [interim,headers]
  exact Spec.OrdinaryHistory.growth open_slot

theorem interim_valid : interim.Valid := by
  rw [interim,headers]
  exact accepted.valid.append (by simpa using open_slot) (by simp)
    (by intro ci m; obtain rfl := List.mem_singleton.mp m; exact ⟨⟨trivial,trivial⟩,by nofun⟩)

theorem natural_lookup : current.visible.lookup natName = some natInductInfo :=
  (Spec.OrdinaryHistory.growth (ci := addition) PublishedAddition.usual.absent).visible.lookup
    NumericOwner.large_installed.family

abbrev At (prior : Library Symbol) (t : Theory) (dst : Scope Base []) (x y A : Expr) :=
  Piece M prior t 0 .safe dst [] [] x y A

theorem natural {prior : Library Symbol} {t : Theory} {dst : Scope Base []}
    (keep : library ⊆ prior) (nat : t.visible.lookup natName = some natInductInfo)
    (name : dst.constantAt natName [] = NaturalMembers.nat)
    (level : dst.universeAt one = oneLevel) :
    At prior t dst natE natE sortOne := by
  refine .imported (ci := natInductInfo)
    ⟨nat,⟨by nofun,by nofun⟩,trivial,by simp,by simp,rfl,.nil⟩ ⟨seed,primitive,?_,?_,?_⟩
  · change dst.write sortOne = _
    rw [sortOne,Scope.write,level]
  · rw [name]
    exact MixedAnswers.observe M NaturalMembers.ordered (fun _ m => keep m) NaturalMembers.heads.1
  · rw [name]
    exact MixedAnswers.observe M NaturalMembers.ordered (fun _ m => keep m) NaturalMembers.self

theorem old_nat : At source current (before 0) natE natE sortOne :=
  natural (fun _ h => List.mem_cons_of_mem _ h) natural_lookup rfl rfl

theorem staged_nat : At pending interim (during 0) natE natE sortOne :=
  natural (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (growth.visible.lookup natural_lookup) rfl rfl

theorem staged_add : At pending interim (during 0) plus plus (binTy natE) := by
  have present : ((1 : Symbol),NaturalSignature.lineAt) ∈ source := List.mem_cons_self
  obtain ⟨same,seen⟩ := HeadIntroductions.seen (Ω := []) (facts := []) present
  have retain : ∀ e ∈ source, e ∈ pending := fun _ h => List.mem_cons_of_mem _ h
  refine .imported (ci := addition)
    ⟨growth.visible.lookup (DefinitionLink.visible _ _ _ _),⟨by nofun,by nofun⟩,?_,by simp,by simp,rfl,.nil⟩
    ⟨NaturalSignature.statement,defined NaturalSignature.value,rfl,
      MixedAnswers.observe M source_ordered retain ?_,MixedAnswers.observe M source_ordered retain same⟩
  · exact ⟨by nofun,by nofun,by nofun⟩
  · rw [DefinitionLink.empty] at seen
    exact seen

theorem staged_box : At pending interim (during 0) box box kind := by
  have present : ((3 : Symbol),saying indexType primitive) ∈ temporary := by
    rw [temporary,PropextAdmission.publish_zero_eq_self]
    exact List.mem_cons_self
  obtain ⟨same,seen⟩ := HeadIntroductions.seen (Ω := []) (facts := []) present
  rw [DefinitionLink.empty] at seen
  have retain : ∀ e ∈ temporary, e ∈ pending := fun _ h => List.mem_append_left _ h
  refine .imported (ci := firstRecord)
    ⟨?_,⟨by nofun,by nofun⟩,?_,by simp,by simp,rfl,.nil⟩
    ⟨indexType,primitive,rfl,MixedAnswers.observe M (by simp [temporary]) retain seen,
      MixedAnswers.observe M (by simp [temporary]) retain same⟩
  · rw [interim,headers]
    exact Env.lookup_hideProofs (Env.lookup_extend_self _ firstRecord)
  · exact ⟨by nofun,trivial⟩

abbrev Under (x y A : Expr) := Piece M pending interim 0 .safe (during 0).push
  (inside [] typeOf) [.cdecl natE] x y A

theorem doubled_typed : Under doubledVar doubledVar natE := by
  have arg : Under (.bvar 0) (.bvar 0) natE := .slot (.zeroC (ty := natE))
  have op : Under plus plus (binTy natE) :=
    .shift (B := natE) interim_valid.hidden (.start (fun _ => rfl)) rfl staged_add
  have once : Under (.app plus (.bvar 0)) (.app plus (.bvar 0)) (.forallE natE natE) :=
    .apply (B := .forallE natE natE) op arg
  exact .apply (B := natE) once arg

theorem result_typed : Under resultType resultType sortOne := by
  have op : Under box box kind :=
    .shift (B := natE) interim_valid.hidden (.start (fun _ => rfl)) rfl staged_box
  exact .apply (B := sortOne) op doubled_typed

theorem initial_kind : At source current (before 0) kind kind (.sort (.imax one (.succ one))) :=
  .product (d := typeOf) (u := one) (v := .succ one) rfl rfl old_nat
    (.sort trivial trivial rfl rfl
      (MixedAnswers.observe M (small := []) List.nodup_nil (fun _ x => nomatch x) NaturalPublication.one))

theorem staged_signature : At pending interim (during 0) signature signature (.sort (.imax one one)) :=
  .product (d := typeOf) (u := one) (v := one) rfl rfl staged_nat result_typed

theorem formation : Revision.Layout.Formation .v438 (Questions M source current before)
    (Revision.Available current .safe) (Questions M pending interim during) decl := by
  rw [Revision.Layout.Formation.ordinary _ (by decide +kernel)]
  refine ⟨by decide +kernel,(fun _ m => nomatch m),trivial,?_,?_⟩
  · intro ty m
    obtain rfl := List.mem_singleton.mp m
    refine ⟨trivial,rfl,⟨⟨one,[],before 0,[],.start (fun _ => rfl),old_nat⟩,trivial⟩,
      .imax one (.succ one),[],before 0,[],.start (fun _ => rfl),initial_kind⟩
  · intro pair m
    obtain rfl := List.mem_singleton.mp m
    have naturalAt : Questions M pending interim during 0 [] natE natE sortOne :=
      ⟨[],during 0,[],.start (fun _ => rfl),staged_nat⟩
    refine ⟨⟨⟨trivial,naturalAt,.inr (by decide +kernel),
        natE,naturalAt,by decide +kernel⟩,trivial⟩,
      ⟨?_,trivial⟩,?_,trivial,.imax one one,[],during 0,[],.start (fun _ => rfl),staged_signature⟩
    · exact ⟨[expr],(during 0).push,inside [] typeOf,
        (OpenContributions.Extension.start (root := during 0) (fun _ => rfl)).next (A := natE) rfl,
        doubled_typed⟩
    · intro r hr
      obtain rfl := List.mem_singleton.mp hr
      decide +kernel

theorem shape : request.Matches .v438 :=
  ⟨rfl,⟨flags,[],rfl,Spec.Features.decideBlock_iff.mp (by decide +kernel),rfl⟩⟩

theorem distinct : (request.records.map ConstInfo.name).Nodup := by
  rw [names]
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,or_false,List.nodup_nil,and_true,
    not_or,← Spec.nameEqB_iff]
  decide +kernel

theorem reserved (ci : ConstInfo) (h : ci ∈ request.records) :
    Spec.isQuotFamily ci.name = false := by
  have hit := List.mem_map_of_mem (f := ConstInfo.name) h
  rw [names] at hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with eq | eq | eq <;> rw [eq,Spec.Check.isQuotFamily_eq] <;> decide +kernel

set_option smartUnfolding true in
theorem external : DisplayBlock.External (Spec.Revision.PublishedNames.names decl) decl := by
  have order : Spec.Revision.PublishedNames.names decl = [`Box,`Box.make,Lean4Lean.recName `Box] := rfl
  rw [order]
  constructor <;> simp [decl,former,constructor,kind,doubledVar,doubled,plus,sortOne,natE,
    Spec.InductDecl.ctors,List.zipIdx,FieldViews.External,Spec.ProductFormation.signature,
    Spec.Expr.forallTel,Spec.Expr.mentions]
  all_goals decide +kernel

abbrev rawAdd : T Base [] expr := const (NumeralHeader.named 1)

abbrev argument : T Base [expr,expr] expr :=
  appAt noSorts (appAt noSorts (under (under rawAdd)) (.var .zero)) (.var .zero)

abbrev stage : FormationSpine.Header Base (params 0) [expr] := .former indexType .stop

def row : InductiveFiles.Family Base [expr] :=
  ⟨.zero,none,[.add (under typeOf) (.result [argument])]⟩

abbrev body := InductiveFiles.body stage [row]

def proposal : MixedFamily.Input M source current request where
  before := before
  during := during
  temporary := temporary
  temporaryNames := pending_ordered
  temporaryTypes := .cons ⟨rfl,⟨indexType,rfl,rfl⟩,fun _ => rfl⟩ .nil
  safe := rfl
  shape := shape
  inherited := Spec.FamilyBasis.inherited shape (by decide +kernel)
  fresh := by
    intro ci mem
    exact unused _ (names ▸ List.mem_map_of_mem (f := ConstInfo.name) mem)
  distinct := distinct
  reserved := reserved
  layout := .ordinary (by decide +kernel) (by decide +kernel) (by decide +kernel)
  questions := formation
  external := external
  levels := rfl
  body := body
  printed := rfl
  first := former
  firstAt := rfl
  flags := flags
  read := rfl

end
end IndexedDouble
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
