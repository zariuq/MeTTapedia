module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryArticleAgreement
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An article that distinguishes the order of its universe arguments

The first declaration takes two levels and returns the sort at the
first one. The second uses it at zero and one and seals the body.
An intervening question checks the same term without publishing it.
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
open Articles (Terms Judged J image Policy)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert saying proved defined hidden assumed)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Expr LocalDecl Revision ConstInfo AxiomPolicy)
open Spec.Revision (Theory)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library Allows)
open MixedAnswers (Compared Aligned)
open SelectedSpine (TermAt Host)
open OpenContributions (Extension)
open IndependentWitnesses (Piece)
open ArticleEncoding (Vocabulary Emits)
open LevelTransport (publish)
open _root_.Lean (Name)

open FamilyControls (Directory environment)
open OrdinaryAgreement (Distinct Exact)
open ReadbackOrdinary (Link)
open CoreReadback (Book)
open Spec (Env)

open ArticleEncoding (Written)
open OrdinaryPrefix (active Prefix printed book)
open ReadbackScope (Reads)
open Ordinary (HasType)

open Articles (publishing)
open OriginalArticle (Steps)
open DeclarationOrder (Ready tasks after)
open Spec.OrdinaryHistory (Sequence)
open Spec.Revision (History Single)

open OrdinaryArticleAgreement (Action Encoding publications questions)
open UnseenValues (const headSays prop)
open HeadLevels (spine)

namespace OrderedParameters

noncomputable section

abbrev Label := Fin 2
abbrev M := Places.fin 2

def refer (i : Label) : Name := .num `OrderedParameters i.val

def locate : Name → Label
  | .num _ 0 => 0
  | _ => 1

def names : Directory Label := ⟨locate,fun c => (locate c,0),0,1⟩

theorem labels : Distinct names (active names refer) := by
  refine OrdinaryPrefix.distinct _ _ ?_
  intro c d left right fields
  exact left.symm.trans ((congrArg refer (congrArg Prod.fst fields)).trans right)

abbrev element := Expr.sort (.param 0)
abbrev domain := Expr.sort (.succ (.param 0))
abbrev typeOne := Expr.sort (.succ .zero)
abbrev first := ConstInfo.defnInfo (refer 0) 2 domain element .safe
abbrev levels : List VLevel := [.zero,.succ .zero]
abbrev use := Expr.const (refer 0) levels
abbrev probe := ConstInfo.defnInfo (refer 1) 0 typeOne use .safe
abbrev second := ConstInfo.opaqueInfo (refer 1) 0 typeOne use false

abbrev dom : TermAt Label (params 2) := sortAt noSorts (LevelFacts.read M 2 (.succ (.param 0)))
abbrev value : TermAt Label (params 2) := sortAt noSorts (LevelFacts.read M 2 (.param 0))
abbrev goal : TermAt Label [] := sortAt noSorts (FieldSorting.riseAt noSorts (zeroAt noSorts))
abbrev applied : TermAt Label [] := const (spine (LevelFacts.read M 0) 0 levels)
abbrev start := publish (n := 2) (saying dom (defined value))
abbrev check := saying goal (defined applied)
abbrev finish := saying goal (hidden applied)

def input : Steps Label .sealed := [.publish 0 start,.require check,.publish 1 finish]
def declarations : List Action := [.publish first,.ask probe,.publish second]

def atSlot (x : Var (params 2) level) : T (Names Label) (params 2) Articles.scheme :=
  saying (sortAt noSorts (FieldSorting.riseAt noSorts (.var x))) (defined (sortAt noSorts (.var x)))

theorem outermost : start = UnseenValues.forAll (Γ := []) 2 (atSlot (.succ .zero)) := by
  have original : LevelFacts.read M 2 (.param 0) = .var .zero :=
    LevelTransport.recover M (n := 2) .zero
  have swapped : LevelTransport.reverse (N := Label) 2 level .zero = .succ .zero := by
    apply CommonABT.index_injective (S := ParametricSource.ParameterTerms Terms (Names Empty))
    change LevelTransport.index _ = _
    rw [LevelTransport.index_reverse]
    rfl
  unfold start dom value
  rw [LiteralProof.successor,original]
  change UnseenValues.forAll (Γ := []) 2 (atSlot (LevelTransport.reverse (N := Label) 2 level .zero)) = _
  rw [swapped]

theorem scope : (publishing Label .sealed).Scoped [] input := by
  refine ⟨⟨by decide,?_⟩,?_,⟨by decide,?_⟩,trivial⟩
  · intro c _; rw [outermost]; rfl
  · intro c h
    fin_cases c
    · exact (h List.mem_cons_self).elim
    · rfl
  · intro c h
    fin_cases c
    · exact (h List.mem_cons_self).elim
    · rfl

theorem emitted : printed M names refer first start :=
  .definition ⟨rfl,by decide +kernel,trivial⟩ ⟨rfl,by decide +kernel,trivial⟩

theorem called : OrdinaryAcceptance.At M names refer 0 use applied :=
  ⟨rfl,by
    change ∀ l ∈ levels, l.WF 0
    simp only [levels,List.forall_mem_cons]
    exact ⟨trivial,trivial,fun _ h => nomatch h⟩,rfl⟩

theorem top : OrdinaryAcceptance.At M names refer 0 typeOne goal := ⟨rfl,trivial,trivial⟩

theorem unreserved (i : Label) : Spec.isQuotFamily (refer i) = false := by
  simp [refer,Spec.isQuotFamily,Spec.quotName,Spec.quotMkName,Spec.quotLiftName,Spec.quotIndName]

theorem encode (α : AxiomPolicy) : Encoding M names refer α .sealed input declarations :=
  .publish ⟨rfl,rfl,emitted⟩ ⟨unreserved 0,by nofun⟩
    (.ask (ci := probe) (.definition top called) ⟨unreserved 1,by nofun⟩
      (.publish (ci := second) ⟨rfl,rfl,.opaqueValue top called⟩
        ⟨unreserved 1,by nofun⟩ .empty))

abbrev afterOne := Theory.empty.append [first]

theorem typed (α : AxiomPolicy) : Single α .empty first :=
  .definition (by decide) (by nofun) (by decide +kernel) (by decide +kernel)
    (.sortDF (l := .succ (.param 0)) (by decide +kernel) (by decide +kernel) rfl)
    (.sortDF (l := .param 0) (by decide +kernel) (by decide +kernel) rfl)

theorem found : afterOne.visible.lookup (refer 0) = some first :=
  Env.lookup_hideProofs (Env.lookup_extend_self _ first)

theorem specialized : Revision.Derives afterOne 0 .safe [] use (.sort .zero) typeOne :=
  .delta (ci := first) (val := element) (ls := levels) found
    ⟨by nofun,by nofun⟩ rfl (by decide +kernel) (by decide +kernel) called.levels rfl

theorem headType :
    Revision.Derives afterOne 0 .safe [] typeOne typeOne (.sort (.succ (.succ .zero))) :=
  .sortDF trivial trivial rfl

theorem useType : Revision.Derives afterOne 0 .safe [] use use typeOne :=
  .trans specialized (.symm specialized)

theorem checks (α : AxiomPolicy) :
    Sequence α .empty (publications declarations) ∧
      ∀ q ∈ questions .empty declarations, Single α q.1 q.2 := by
  constructor
  · exact .next rfl (unreserved 0) (typed α) (.next
      (Env.lookup_extend_ne _ first (by intro eq; cases eq)) (unreserved 1)
      (.opaqueValue (by nofun) trivial called.levels headType useType) .empty)
  · intro q h
    have same : q = (afterOne,probe) := List.mem_singleton.mp h
    subst q
    exact .definition (by decide) (by nofun) trivial called.levels headType useType

theorem selected (F : Host Label) : Execution.Checks F .sealed [] input :=
  ((encode .standard).selected labels F).mpr ⟨scope,checks _⟩

abbrev final := Theory.empty.append [first,second]
abbrev library := after [] input

theorem all_levels (U : Nat) : Exact (book M names refer library final U) names :=
  (encode .standard).conversion labels OrdinaryPrefix.initial scope U

theorem first_body (F : Host Label) :
    ContextualAnswer.Selected F (Issued library) ⟨[],[],convert applied prop goal⟩ := by
  have proof : Revision.Derives final 0 .safe [] use (.sort .zero) typeOne :=
    Revision.Derives.weakenTheory (Spec.OrdinaryHistory.growth (ci := second)
      (Env.lookup_extend_ne _ first (by intro eq; cases eq))) specialized
  exact ((all_levels 0).selected (.start (fun _ => rfl)) (by simp) trivial F).mpr
    ⟨use,.sort .zero,typeOne,OrdinaryAcceptance.read called,
      ⟨trivial,trivial,rfl⟩,⟨trivial,trivial,rfl⟩,proof⟩

theorem opening (u v : VLevel) (wu : u.WF 0) (wv : v.WF 0) (S : Files.Says Label) :
    From (Issued library) ⟨[],[],headSays (spine (LevelFacts.read M 0) 0 [u,v]) S⟩ ↔
      S = saying (sortAt noSorts (LevelFacts.read M 0 (.succ u)))
        (defined (sortAt noSorts (LevelFacts.read M 0 u))) := by
  obtain ⟨C⟩ := exists_interpretation (Names Label)
  have wf : ∀ l ∈ [u,v], l.WF 0 :=
    List.forall_mem_cons.mpr ⟨wu,List.forall_mem_cons.mpr ⟨wv,fun _ h => nomatch h⟩⟩
  have original : ((0 : Label),start) ∈ library := List.mem_cons_of_mem _ List.mem_cons_self
  have size : [u,v].length = 2 := rfl
  have display : LevelTransport.image (LevelFacts.read M 0) [u,v] (saying dom (defined value)) =
      saying (sortAt noSorts (LevelFacts.read M 0 (.succ u)))
        (defined (sortAt noSorts (LevelFacts.read M 0 u))) := by
    let σ := LevelTransport.assignment (LevelFacts.read M 0) [u,v] 2
    change saying (sortAt noSorts (RecursorSubstitution.apply σ (LevelFacts.read M 2 (.succ (.param 0)))))
      (defined (sortAt noSorts (RecursorSubstitution.apply σ (LevelFacts.read M 2 (.param 0))))) = _
    rw [ReadbackSpecialization.level M 0 size,ReadbackSpecialization.level M 0 size]
    rfl
  constructor
  · intro seen
    obtain ⟨K,hit,opened⟩ := (PublicLicence.opened M C library 0 [u,v] wf S).mp seen
    have same : K = start :=
      congrArg Prod.snd ((List.inj_on_of_nodup_map (all_levels 0).ordered) hit original rfl)
    rw [same] at opened
    exact (opened.functional (LevelTransport.applied _ _ size _)).trans display
  · rintro rfl
    rw [← display]
    exact TelescopePublication.at_arguments C M _ original _ size wf

theorem reversed : ¬ From (Issued library) ⟨[],[],headSays
    (spine (LevelFacts.read M 0) 0 levels.reverse) (saying goal (defined prop))⟩ := by
  intro seen
  have eq := (opening (.succ .zero) .zero trivial trivial _).mp seen
  rw [LiteralProof.successor,LiteralProof.successor,LevelFacts.zero] at eq
  cases eq

theorem opaque_body : ¬ From (Issued library) ⟨[],[],headSays
    (spine (LevelFacts.read M 0) 1 []) (saying goal (defined applied))⟩ := by
  intro seen
  have origin : ((1 : Label),finish) ∈ library := List.mem_cons_self
  obtain ⟨K,hit,opened⟩ := (HeadInstantiation.lookup (Γ := []) (N := Label) (facts := [])
    (by intro _ h; cases h) (by intro _ h; cases h)).mp seen
  have same : K = finish :=
    congrArg Prod.snd ((List.inj_on_of_nodup_map (all_levels 0).ordered) hit origin rfl)
  rw [same] at opened
  cases opened

theorem no_extra : ¬ From (Issued library) ⟨[],[],headSays
    (spine (LevelFacts.read M 0) 0 (levels ++ [.zero])) (saying goal (defined prop))⟩ := by
  intro seen
  have ctx := (all_levels 0).state (.start (fun _ => rfl)) (by simp) trivial
  have supplied := (all_levels 0).toSupplied
  obtain ⟨a,S,ls,hit,valid,same,opened⟩ := ReadbackSpine.opening ctx.toState supplied.plain seen
  have args : ∀ l ∈ levels ++ [.zero], l.WF 0 := by
    simp only [levels,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨trivial,trivial,trivial,fun _ h => nomatch h⟩
  obtain ⟨rfl,rfl⟩ := HeadDirectory.arguments M args valid same
  have original : ((0 : Label),start) ∈ library := by
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have eq : S = start := congrArg Prod.snd ((List.inj_on_of_nodup_map (all_levels 0).ordered) hit original rfl)
  subst S
  have size := (((ReadbackSpine.published dom (defined value)).move _).finished opened
    (by change some UnseenValues.saysOperation ≠ some UnseenValues.levelsOperation; decide +kernel)).1
  exact (by decide +kernel : (levels ++ [VLevel.zero]).reverse.length ≠ 2) size

end
end OrderedParameters
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
