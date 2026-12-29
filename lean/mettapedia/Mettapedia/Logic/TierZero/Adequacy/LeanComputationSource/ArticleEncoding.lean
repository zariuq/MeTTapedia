module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryTerms
import all Init.Data.Repr
import all Lean.Level

/-!
# Exact ordinary records from an encoded article

The directory must preserve the names used in the original terms.
The declaration reader then recovers each original body and type,
including references to earlier polymorphic declarations.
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

namespace ArticleEncoding

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open SignatureIndexedABT (Term Fields)
open Files (Names)
open Ordinary (params)
open Articles (scheme Policy)
open HeaderContexts (atTerm)
open Lean4Lean (VLevel)
open LevelTransport (publish)
open LocalSyntax (Reads)
open OrdinaryLine (Spelling)
open UnseenValues (saying proved hidden defined assumed)
open _root_.Lean (Name)
open Spec (ConstInfo)
open ConstantSchemes (wrap statement)
open OrdinaryTerms (Aligned)

variable {N : Type}

abbrev Vocabulary (N : Type) := ∀ U, Scope (Names N) (params U)

structure Written (env : Vocabulary N) (external : Name → N) (refer : N → Name)
    (U : Nat) (e : Spec.Expr) (x : T (Names N) (params U) expr) : Prop where
  word : (env U).write e = some x
  levels : e.LevelWF U
  names : e.NamesIn (fun c => refer (external c) = c)

/-- A declaration is translated by its syntax alone. In particular
this relation contains no judgment on its type or its value. -/
inductive Emits (env : Vocabulary N) (external : Name → N) (refer : N → Name) :
    ConstInfo → Files.Says N → Prop
  | definition {name U A e a b} :
      Written env external refer U A a → Written env external refer U e b →
      Emits env external refer (.defnInfo name U A e .safe) (publish (saying a (defined b)))
  | opaqueValue {name U A e a b} :
      Written env external refer U A a → Written env external refer U e b →
      Emits env external refer (.opaqueInfo name U A e false) (publish (saying a (hidden b)))
  | proof {name U A e a b} :
      Written env external refer U A a → Written env external refer U e b →
      Emits env external refer (.thmInfo name U A e) (publish (saying a (proved b)))
  | assumption {name U A a} :
      Written env external refer U A a →
      Emits env external refer (.axiomInfo name U A false) (publish (saying a assumed))

variable {M : Places N} {env : Vocabulary N} {refer : N → Name} {external : Name → N}
    {old : DeclarationOrder.Library N} {D : ConstantTable.Table} {t : Spec.Revision.Theory}
    {S : Files.Says N} {ci other : ConstInfo} {U : Nat} {e y : Spec.Expr}
    {x : T (Names N) (params U) expr} {b : T (Names N) (params U) UnseenValues.value}

def Faithful (M : Places N) (external : Name → N) (env : Vocabulary N) :=
  ∀ U, Aligned M external U 0 (env U)

theorem Written.agrees (aligned : Faithful M external env)
    (world : Publication.Prefix M refer old D t) (written : Written env external refer U e x)
    (read : Reads D U 0 (atTerm M (rename (LevelTransport.reverse U) x)) y) :
    ExportOrder.turn U y = e :=
  OrdinaryTerms.agree M (aligned U) (OrdinaryTerms.supported M world written.levels written.names)
    written.word (BinderOrder.restore M read)

theorem displayed (M : Places N) (x : T (Names N) (params U) expr)
    (b : T (Names N) (params U) UnseenValues.value) :
    FirstFamily.code M (publish (saying x b)) = wrap U
      (statement (atTerm M (rename (LevelTransport.reverse U) x))
        (atTerm M (rename (LevelTransport.reverse U) b))) :=
  BinderOrder.encoded M _

theorem Emits.ordinary (M : Places N) (offered : Emits env external refer ci S) :
    ¬ OrdinaryLine.IsFamily (FirstFamily.code M S) := by
  cases offered <;> rw [displayed] <;> exact ArticleIdentity.disjoint _ _ _

theorem original (aligned : Faithful M external env)
    (world : Publication.Prefix M refer old D t)
    (offered : Emits env external refer ci S)
    (read : Spelling D ci.name (FirstFamily.code M S) other) : other = ci := by
  generalize eq : FirstFamily.code M S = b at read
  cases offered <;> rw [displayed] at eq <;> cases read <;>
    obtain ⟨rfl,a,val⟩ := ArticleIdentity.shape eq <;> cases val
  all_goals
    subst_vars
    congr 1 <;> solve_by_elim [Written.agrees]


theorem initial (M : Places N) (external : Name → N) (fields : Name → N × Nat) (nums texts : N) :
    Faithful M external (fun U => LiteralSyntax.scope M U external fields nums texts) :=
  OrdinaryTerms.initial M external fields nums texts

section
open OriginalArticle (Steps Copies published)
open Articles (publishing)
open DeclarationOrder (after)
variable [DecidableEq N] {p : Policy} {α : Spec.AxiomPolicy}

/-- Only publication contributes a declaration to the original file.
An extra checking request does not contribute a name. -/
inductive File (env : Vocabulary N) (external : Name → N) (refer : N → Name) (p : Policy) :
    Steps N p → List ConstInfo → Prop
  | empty : File env external refer p [] []
  | publish {c s} {ci : ConstInfo} {ss cs} :
      ci.name = refer c → Emits env external refer ci s →
      File env external refer p ss cs →
      File env external refer p (.publish c s :: ss) (ci::cs)
  | require {s ci ss cs} :
      Emits env external refer ci s →
      File env external refer p ss cs →
      File env external refer p (.require s :: ss) cs

variable {ss : Steps N p} {cs ds : List ConstInfo} {final : ConstantTable.Table}

theorem File.ordinary (M : Places N) (h : File env external refer p ss cs) :
    OriginalArticle.Ordinary M ss := by
  induction h with
  | empty => trivial
  | publish _ written _ ih | require written _ ih => exact ⟨written.ordinary M,ih⟩

theorem File.names (h : File env external refer p ss cs) :
    cs.map ConstInfo.name = (published ss).map refer := by
  induction h with
  | empty => rfl
  | publish named _ _ ih => exact congrArg₂ List.cons named ih
  | require _ _ ih => exact ih

/-- All recovered records coincide with the original input, in order.
The proof also checks the directory at the exact prefix where the
corresponding references are made. -/
theorem exact_list (aligned : Faithful M external env)
    (unique : Function.Injective refer)
    (world : Publication.Prefix M refer old D t)
    (scope : (publishing N p).Scoped (old.map Prod.fst) ss)
    (input : File env external refer p ss cs)
    (read : Copies M refer α p D t ss ds final) : ds = cs := by
  induction input generalizing t D old ds with
  | empty => cases read; rfl
  | require _ _ ih =>
    cases read with
    | require _ next => exact ih world scope.2 next
  | @publish c s ci ss cs name written _ ih =>
    cases read with
    | publish first _ _ _ tail =>
      have exactRecord := original aligned world written (name.symm ▸ first)
      have next := world.publish unique scope.1.1 first
      exact congrArg₂ List.cons exactRecord (ih next scope.2 tail)

theorem sequence {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    (aligned : Faithful M external env) (unique : Function.Injective refer)
    (free : ∀ c, t.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ cs, Spec.isQuotFamily c.name = false)
    (input : File env external refer p ss cs) (run : Execution.Checks F p [] ss) :
    Spec.OrdinaryHistory.Sequence α t cs ∧
      ∃ D, Publication.Prefix M refer (after [] ss) D (t.append cs) := by
  have authorized : ∀ c ∈ published ss, Spec.isQuotFamily (refer c) = false := by
    intro c member
    have mem : refer c ∈ cs.map ConstInfo.name := input.names.symm ▸ List.mem_map_of_mem member
    obtain ⟨entry,hit,eq⟩ := List.mem_map.mp mem
    exact eq ▸ permitted _ hit
  obtain ⟨ds,D',copy,result⟩ :=
    OriginalArticle.from_program unique free compatible authorized (input.ordinary M) run
  obtain rfl := exact_list aligned unique (Publication.start free) (DeclarationOrder.scoped_steps run) input copy
  exact ⟨copy.sequence,D',result⟩

end

end ArticleEncoding
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
