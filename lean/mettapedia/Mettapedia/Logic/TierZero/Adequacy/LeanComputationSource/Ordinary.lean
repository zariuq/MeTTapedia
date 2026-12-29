module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Focus
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SeenDefinitions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UnseenValues
import all Init.Data.Repr

/-!
# The introductions for ordinary constants

A definition, theorem or opaque constant must be checked at its declared
type. An axiom under the open policy has a formation obligation. Under
the sealed policy it cannot be introduced. These statements require
exhaustiveness in the full imported text. In particular, the three
specific axiom permissions only apply to assumptions.

The final clause opens a universe parameter with the local premise
that it is a level. The parameter stays bound in both directions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level value assumed defined proved hidden saying forLevels convert sameLevel
  sayingAt assumedAt definedAt provedAt hiddenAt forLevelsAt convertAt sameLevelAt sortAt zeroAt prop
  operationOf firstOf secondOf saysOperation levelsOperation)
open scoped UnseenValues

namespace Ordinary

/-- The declarations whose conditions we recover. -/
def positions : List Nat := evaluated%
  (["Axiom", "Definition", "Theorem", "Opaque", "Polymorphic"].map names.idxOf)

/-- The remaining clauses with the same judgment. -/
def separate : List Nat := evaluated%
  (["Declare", "DeclareQuotient", "DeclareTexts", "DeclareEncoding", "DeclareRule",
    "EqualPropositions", "Choice", "EqualClasses"].map names.idxOf)

def specific : List Nat := evaluated% (["Propext", "Choose", "Sound"].map operationNames.idxOf)
def assumedTag : Nat := evaluated% (operationNames.idxOf "Assumed")

/-- A negative test on the constructors visible in an inference.
A variable could be replaced by any constructor. -/
def named (tags : List Nat) : SchemeTree → Bool
  | .node (.inl (.operation i _)) _ => tags.contains i
  | _ => false

def marked : Fields (HeadCode ⊕ Nat) → Bool
  | .cons _ _ (.cons _ v _) => named [assumedTag] v
  | _ => false

def unrelated : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ p (.cons _ (.node (.inl (.operation i _)) fields) _)) =>
    !(i == saysOperation || i == levelsOperation) || (named specific p && marked fields)
  | _ => false

def separatedAt : Nat → Bool := Focus.testAt unrelated separate
kernel_checks separated : separatedAt below 8

theorem covers : Focus.Covers (4 : Fin LogicRange.judgmentCount) positions separate unrelated where
  all := by kernel_reflexivity
  other := separated

/-- The test on the conclusion of an actual instance. -/
def special (t : Tree) : Bool :=
  ((firstOf t).bind operationOf).any specific.contains &&
    (((secondOf t).bind secondOf).bind operationOf).any (· == assumedTag)

def focused (t : Tree) : Bool :=
  ((secondOf t).bind operationOf).any (fun i => i == saysOperation || i == levelsOperation) && !(special t)

theorem named_at {u : SchemeTree} {tags : List Nat} (h : named tags u = true)
    (ss : List SortCode) (vs : List Tree) (d : Nat) :
    (operationOf (instanceOf ss vs d u)).any tags.contains = true := by
  match u, h with
  | .node (.inl (.operation i ls)) fs, h =>
    rw [UnseenValues.operation_instance]
    exact h

theorem marked_at {fs : Fields (HeadCode ⊕ Nat)} (h : marked fs = true)
    (ss : List SortCode) (vs : List Tree) (d i : Nat) (ls : List SortCode) :
    ((secondOf (instanceOf ss vs d (.node (.inl (.operation i ls)) fs))).bind operationOf).any
      (· == assumedTag) = true := by
  match fs, h with
  | .cons _ _ (.cons b (.node (.inl (.operation j _)) _) _), h =>
    change [assumedTag].contains j = true at h
    rw [List.contains_iff_mem, List.mem_singleton] at h
    subst j
    rfl

theorem misses (t : SchemeTree) (h : unrelated t = true) (ss : List SortCode) (vs : List Tree) :
    focused (instanceOf ss vs 0 t) = false := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n p (.cons m (.node (.inl (.operation i ls)) fs) rest)), h =>
    have root : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fs) rest))))).bind operationOf = some i :=
      by kernel_rfl
    change (!(i == saysOperation || i == levelsOperation) || (named specific p && marked fs)) = true at h
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true_iff] at h
    unfold focused
    rw [root, Option.any_some]
    rcases h with other | ⟨one, two⟩
    · rw [other, Bool.false_and]
    · have a := named_at one ss vs (0+n)
      have b := marked_at two ss vs (0+m) i ls
      refine Bool.and_eq_false_iff.mpr (.inr ?_)
      exact congrArg Bool.not (Bool.and_eq_true_iff.mpr ⟨a, b⟩)

end Ordinary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
