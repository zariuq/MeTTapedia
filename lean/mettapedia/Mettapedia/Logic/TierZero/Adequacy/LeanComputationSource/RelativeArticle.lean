module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelativeSelection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ComputedArticles
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Original declarations following a shortened library

An article may depend on previously published terms and use a private
interpretation for its own proof search. The output relates the new
terms to the exact previous history.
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

namespace RelativeArticle

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open OriginalArticle (Steps Copies published)
open DeclarationOrder (after)
open Articles (Policy publishing)
open ArticleEncoding (Vocabulary Faithful)
open Files (Names)
open LeanDeclarations.Revised (Builds Library)
open _root_.Lean (Name)
open Spec (Revision AxiomPolicy ConstInfo)
open Spec.Revision.Core (Event result)
open CollectedFamilies (Justified)
open ComputedArticles (Prefix)
open UnseenValues (AlikeLists)

abbrev Host (N : Type) := GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))

variable {N : Type} [DecidableEq N] {M : Places N} {external : Name → N} {refer : N → Name}
    {env : Vocabulary N} {α : AxiomPolicy} {t : Revision.Theory} {lib : Library}
    {p : Policy} {D : ConstantTable.Table} {old short : DeclarationOrder.Library N}
    {cs : List ConstInfo} {ss : Steps N p} {F G : Host N}

/-- Every body in an ordinary contribution is recovered at its own position.
Only the supporting library may be abbreviated. The output directory is
for the original library followed by the new publications. -/
theorem recover (ordered : (old.map Prod.fst).Nodup)
    (world : Publication.Prefix M refer old D t)
    (aligned : Faithful M external env) (unique : Function.Injective refer)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
    (input : ArticleEncoding.File env external refer p ss cs)
    (like : AlikeLists old short) (run : Execution.Checks F p short ss) :
    ∃ D', Copies M refer α p D t ss cs D' ∧
      Publication.Prefix M refer (after old ss) D' (t.append cs) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨scope,ready⟩ := (RelativeSelection.selections M C F ordered like).mp run
  have authorized : ∀ c ∈ published ss, Spec.isQuotFamily (refer c) = false := by
    intro c member
    have mem : refer c ∈ cs.map ConstInfo.name := input.names.symm ▸ List.mem_map_of_mem member
    obtain ⟨entry,hit,eq⟩ := List.mem_map.mp mem
    exact eq ▸ permitted _ hit
  obtain ⟨ds,D',copy,next⟩ :=
    OriginalArticle.assemble C unique compatible authorized world scope (input.ordinary M) ready
  obtain rfl := ArticleEncoding.exact_list aligned unique world scope input copy
  exact ⟨D',copy,next⟩

variable (src : Prefix N α)

/-- An article may be split after any number of ordinary declarations.
The second host may use hidden proof bodies, while both declaration
sequences are recovered with their original terms. -/
theorem follow {tail : Steps N src.policy}
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Execution.Checks F src.policy [] src.statements)
    (like : AlikeLists (after [] src.statements) short)
    (input : ArticleEncoding.File src.env src.external src.refer src.policy tail cs)
    (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
    (run : Execution.Checks G src.policy short tail) :
    Execution.Checks F src.policy [] (src.statements ++ tail) ∧
    Spec.OrdinaryHistory.Sequence α t src.constants ∧
    Spec.OrdinaryHistory.Sequence α (t.append src.constants) cs ∧
    ∃ D', Publication.Prefix src.M src.refer (after (after [] src.statements) tail) D'
      ((t.append src.constants).append cs) := by
  obtain ⟨first,D,world⟩ := ArticleEncoding.sequence src.faithful src.distinct free
    src.compatible src.permitted src.file head
  obtain ⟨final,proof,done⟩ := recover (RelativeSelection.ordered_after (old := []) List.nodup_nil head) world
    src.faithful src.distinct src.compatible permitted input like run
  exact ⟨(RelativeSelection.depends src.M (old := []) List.nodup_nil head like).mpr run,first,proof.sequence,final,done⟩

theorem revised {tail : Steps N src.policy} (initial : Builds α t lib)
    (free : ∀ c, t.env.lookup (src.refer c) = none)
    (head : Execution.Checks F src.policy [] src.statements)
    (like : AlikeLists (after [] src.statements) short)
    (input : ArticleEncoding.File src.env src.external src.refer src.policy tail cs)
    (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
    (run : Execution.Checks G src.policy short tail) :
    Execution.Checks F src.policy [] (src.statements ++ tail) ∧
    Justified α (t.append src.constants) (cs.map Event.constant) ∧
    Builds α ((t.append src.constants).append cs)
      (ArticleReplay.install (ArticleReplay.install lib src.constants) cs) := by
  obtain ⟨all,first,second,_⟩ := follow src free head like input permitted run
  exact ⟨all,CollectedFamilies.certified (ComputedArticles.start second),
    ArticleReplay.generated second (ArticleReplay.generated first initial)⟩

theorem earlier {tail : Steps N src.policy} (pg : Spec.ProjGuardPolicy)
    (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (free : ∀ c, E.lookup (src.refer c) = none)
    (head : Execution.Checks F src.policy [] src.statements)
    (like : AlikeLists (after [] src.statements) short)
    (input : ArticleEncoding.File src.env src.external src.refer src.policy tail cs)
    (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
    (run : Execution.Checks G src.policy short tail) :
    Execution.Checks F src.policy [] (src.statements ++ tail) ∧
    Spec.TypedEnvExt true pg α (E,eqs)
      (cs.foldl Spec.Env.extend (src.constants.foldl Spec.Env.extend E),eqs) := by
  obtain ⟨all,first,second,_⟩ := follow src (t := .legacy pg E eqs) free head like input permitted run
  exact ⟨all,(Spec.OrdinaryHistory.earlier first).trans (Spec.OrdinaryHistory.earlier second)⟩

end RelativeArticle
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
