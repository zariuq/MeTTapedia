module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexArticle
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The return index of equality

The written constructor has result J a. In the context of its
header the new family J is the nearest binder, followed by a and
its type. No family variable is in scope in the external syntax.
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

namespace IndexControls

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (convert)
open _root_.Lean (Name)
open Spec (eqDecl)
open QuotientAdmission (eqHeader eqFamily)
open FormationSpine (enter)
open HeaderScope (owners)
open ArticleEncoding (Vocabulary)
open IndexQuestions (ask)

noncomputable section

abbrev here := expr :: expr :: expr :: params 1
abbrev value {N : Type} : T (Names N) here expr := .var (.succ .zero)
abbrev domain {N : Type} : T (Names N) here expr := .var (.succ (.succ .zero))
abbrev facts (N : Type) := enter eqHeader (Ordinary.context N 1)
abbrev request (N : Type) : Query Judged (Names N) :=
  ⟨here,facts N, convert value value domain⟩

variable {N : Type} (M : Places N)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (env : Vocabulary N) (old : DeclarationOrder.Library N)

theorem one_index : IndexArticle.questions eqDecl env eqHeader = some [request N] := by
  rfl

theorem actual : From (Issued old) (request N) := by
  apply LocalBinding.lookup
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

include M in
theorem selected : IndexQuestions.Answered F old (IndexArticle.questions eqDecl env eqHeader) := by
  rw [one_index]
  refine ⟨_,rfl,?_⟩
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact ContextualAnswer.run (B := Names N) M F (actual old)

theorem missing :
    ¬ IndexQuestions.Answered F old (ask (HeaderScope.push eqHeader (env 1)) (facts N) [] [.bvar 1]) :=
  IndexQuestions.mismatch (by decide)

theorem extra :
    ¬ IndexQuestions.Answered F old (ask (HeaderScope.push eqHeader (env 1)) (facts N)
      [.bvar 0,.bvar 0] [.bvar 1]) :=
  IndexQuestions.mismatch (by decide)

set_option smartUnfolding true in
theorem escaped (closed : (env 1).localAt 0 = none) :
    ¬ IndexQuestions.Answered F old (ask (HeaderScope.push eqHeader (env 1)) (facts N)
      [.bvar 2] [.bvar 1]) := by
  have wrong : (HeaderScope.push eqHeader (env 1)).write (.bvar 2) = none := by
    simp only [eqHeader,HeaderScope.push,FamilyIndices.outside,FamilyIndices.move,
      Scope.write,Scope.push,closed,Option.map_none]
  rw [ask,wrong]
  exact IndexQuestions.none

end


variable {N : Type} (env : Vocabulary N) {external : Name → N} {refer : N → Name}

theorem header (param : (env 1).universeAt (.param 0) = QuotientAdmission.u0)
    (zero : (env 1).universeAt .zero = UnseenValues.zeroAt noSorts) :
    PublicHeader.render (env 1) eqDecl = some ⟨_,eqHeader⟩ := by
  let shape (x z : T (Names N) (params 1) level) :
      FormationSpine.Header (Names N) (params 1) here :=
    .parameter (UnseenValues.sortAt noSorts x)
      (.parameter (.var .zero)
        (.former (AppliedFamily.field (.var (.succ .zero))
          (UnseenValues.sortAt noSorts (Elimination.under (Elimination.under
            (Elimination.under z))))) .stop))
  change some (α := PublicHeader.Prefix (Names N) (params 1))
    ⟨_,shape ((env 1).universeAt (.param 0)) ((env 1).universeAt .zero)⟩ = some ⟨_,eqHeader⟩
  rw [param,zero]
  rfl

theorem encoded (param : (env 1).universeAt (.param 0) = QuotientAdmission.u0)
    (zero : (env 1).universeAt .zero = UnseenValues.zeroAt noSorts) :
    ConstructorArticle.Input env external refer eqDecl eqHeader [eqFamily] := by
  refine ⟨⟨by decide +kernel,?_,?_,header env param zero⟩,?_,rfl,⟨fun _ => none,rfl⟩,?_,?_⟩
  · intro a h
    change a ∈ [Spec.Expr.sort (.param 0),.bvar 0] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨Spec.param0_wf,trivial⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨trivial,trivial⟩
  · intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨⟨trivial,trivial⟩,trivial,trivial⟩
  · intro ty mem
    obtain rfl := List.mem_singleton.mp mem
    rfl
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun _ h => nomatch h
  · intro p mem x h
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp h
    exact ⟨trivial,trivial⟩


open Articles (Policy)
open OriginalArticle (Steps)
open Spec (Revision)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)

theorem direct :
    ∀ q ∈ eqDecl.ctors, Spec.ConstructorFormation.Pattern eqDecl q.2 := by
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Here the extra index question is discharged by the authored
variable clause. No formation or index evidence is assumed. -/
theorem formation [DecidableEq N] (M : Places N)
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    {first : N} {p : Policy} {start rest : Steps N p} {t : Revision.Theory}
    {α : Spec.AxiomPolicy} {constants : List Spec.ConstInfo}
    (ready : Spec.OrdinaryProducts.Ready t)
    (aligned : ArticleEncoding.Faithful M external env)
    (unique : Function.Injective refer) (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ constants, Spec.isQuotFamily c.name = false)
    (original : ArticleEncoding.File env external refer p start constants)
    (fresh : (t.append constants).env.lookup Spec.eqName = none)
    (run : Execution.Checks F p []
      (start ++ .publish first (QuotientAdmission.eqScheme E r) :: rest)) :
    Spec.OrdinaryHistory.Sequence α t constants ∧
      ∀ prior : Spec.InductDecl → Prop,
        Revision.Layout.Formation t.revision (Revision.familyJ (t.append constants) .safe) prior
          (Revision.familyJ (Spec.FamilyAssignment.headers (t.append constants) eqDecl) .safe)
          eqDecl ∧ Spec.Block.LaidOut prior eqDecl := by
  have param : (env 1).universeAt (.param 0) = QuotientAdmission.u0 :=
    (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
      ((aligned 1).levels _ Spec.param0_wf)
  have zero : (env 1).universeAt .zero = UnseenValues.zeroAt noSorts :=
    (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
      ((aligned 1).levels _ Spec.zero_wf1)
  erw [← QuotientAdmission.eqHeader_block_eq_scheme E r] at run
  have clear : ∀ ci ∈ Spec.Block.typeInfos eqDecl false,
      (t.append constants).env.lookup ci.name = none := by
    intro ci mem
    obtain rfl := List.mem_singleton.mp mem
    exact fresh
  obtain ⟨prefixInfo,pick,_,_,_,ok⟩ := IndexArticle.first ready aligned unique free
    compatible permitted original (encoded env param zero) direct
    (by intro h; exact (Nat.lt_irrefl 1 h).elim) clear (List.nodup_singleton _) run
    (selected M F env _)
  exact ⟨prefixInfo,ok⟩

end IndexControls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
