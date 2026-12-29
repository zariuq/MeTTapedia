module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OriginalArticle
import all Init.Data.Repr
import all Lean.Level

/-!
# Uniqueness of the original reference declarations

The scope of a universe variable determines the arity, and the body
in the source fixes the resulting declaration even if the execution
later discards it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding true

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

namespace ArticleIdentity

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open CodedDerivations
open ConstantTable (Table)
open OrdinaryLine (IsFamily Spelling proved hidden assumed)
open ConstantSchemes (wrap quantified statement defined)
open OriginalArticle (Copies Steps)
open Spec (ConstInfo AxiomPolicy Revision)
open _root_.Lean (Name)
open Articles (Policy publishing)

variable {D : Table} {ci ci' : ConstInfo} {name : Name} {s a b v w : Tree} {U V : Nat}

theorem shape (same : wrap U (statement a v) = wrap V (statement b w)) :
    U = V ∧ a = b ∧ v = w := by
  induction U generalizing V with
  | zero =>
    cases V with
    | zero =>
      simpa only [wrap,statement,Term.node.injEq,Fields.cons.injEq,true_and,and_true] using same
    | succ => cases same
  | succ U ih =>
    cases V with
    | zero => cases same
    | succ V =>
      have inner : wrap U (statement a v) = wrap V (statement b w) := by
        simpa only [wrap,quantified,Term.node.injEq,Fields.cons.injEq,true_and,and_true] using same
      exact ⟨congrArg Nat.succ (ih inner).1,(ih inner).2⟩

theorem disjoint (U : Nat) (a v : Tree) : ¬ IsFamily (wrap U (statement a v)) := by
  rintro ⟨k,fields,same⟩
  induction U generalizing k with
  | zero => cases k <;> cases same
  | succ U ih =>
    cases k with
    | zero => cases same
    | succ k =>
      apply ih k
      simpa only [wrap,quantified,Term.node.injEq,Fields.cons.injEq,true_and,and_true] using same

theorem ordinary (read : Spelling D name s ci) : ¬ IsFamily s := by
  cases read <;> exact disjoint _ _ _

theorem unique (left : Spelling D name s ci) (right : Spelling D name s ci') : ci = ci' := by
  generalize eq : s = code at right
  cases left <;> cases right <;> obtain ⟨rfl,rfl,body⟩ := shape eq <;> cases body
  all_goals congr 2 <;> solve_by_elim [LocalSyntax.Reads.unique]

variable {N : Type} [DecidableEq N] {M : Places N} {refer : N → Name} {p : Policy}
    {t : Revision.Theory} {α β : AxiomPolicy} {ss : Steps N p}
    {cs ds : List ConstInfo} {X Y : Table}

/-- Different successful choices, even under different ambient
policies, reconstruct the same declarations and terminal name table. -/
theorem determined {t' : Revision.Theory}
    (a : Copies M refer α p D t ss cs X)
    (b : Copies M refer β p D t' ss ds Y) : cs = ds ∧ X = Y := by
  induction a generalizing t' ds Y with
  | empty => cases b; exact ⟨rfl,rfl⟩
  | require _ _ ih => cases b with | require _ tail => exact ih tail
  | publish left _ _ _ _ ih =>
    cases b with
    | publish right _ _ _ tail =>
      cases unique left right
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

end ArticleIdentity
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
