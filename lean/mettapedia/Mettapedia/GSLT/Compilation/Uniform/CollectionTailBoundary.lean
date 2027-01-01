module

public import Mettapedia.GSLT.Compilation.Uniform.EquationRules
public import Mettapedia.GSLT.Compilation.Uniform.CheckedStep
public import Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch

/-!
# A symbolic collection tail is not an enumerated remainder

There are two distinct boundaries here. The uniform compiler refuses a
rule that splices a bag rest as a vector rest. The scoped matcher can
carry an unfinished collection as an opaque value, but cannot inspect
it as an exact collection of the visible elements. Legacy syntax
validation alone establishes neither boundary. The checked entry for
authored presentations, `CheckedStep.step?`, refuses the presentation
below at every term.

The controls use declared constructors. They do not change the default
legacy source step or assign a silent failure semantics to an unknown
tail. With two completions that differ in readiness, an observer needs
to wait for a resolving read or explicitly choose a narrowing policy.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CollectionTailBoundary

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch

/-- The existing scoped semantics can capture an open collection whole;
none of its structural collection rules can enumerate the unknown tail. -/
theorem open_collection_match_only_captures
    {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth : Nat}
    {site : RulePatternSite} {path : List Nat} {initial final : Assignment}
    {pattern : Pattern} {kind : CollType} {present : List Pattern} {rest : String}
    (matched : Matches rule spec ambient site path depth initial pattern
      (.collection kind present (some rest)) final) :
    ∃ name, pattern = .fvar name ∧
      capture? rule spec ambient depth site path initial name (.collection kind present (some rest)) =
        some final := by
  cases matched with
  | capture found => exact ⟨_, rfl, found⟩

theorem structural_collection_does_not_inspect_unknown_tail
    (rule : RewriteRule) (spec : RuleBindingSpec) (ambient depth : Nat)
    (site : RulePatternSite) (path : List Nat) (initial : Assignment)
    (kind subjectKind : CollType) (patterns present : List Pattern)
    (rest : Option String) (pending : String) :
    matchAt rule spec ambient site path depth initial (.collection kind patterns rest)
      (.collection subjectKind present (some pending)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro result found
  obtain ⟨_, impossible, _⟩ := open_collection_match_only_captures (matchAt_sound found)
  cases impossible

/-! ## An exact arity guard, without authority to enumerate a tail

When only the length of a tail is known, an arity guard may be settled
even though a structural match still needs actual members. With no
length observation, a prefix already too large permits rejection; an
exact-length prefix alone does not permit success.
-/

inductive ArityRead where
  | permits | rejects | waiting
  deriving DecidableEq, Repr

def allowedLength (tailLength : Option Nat) (extra : Nat) : Prop :=
  match tailLength with
  | none => True
  | some known => extra = known

def vectorArity (expected prefixSize : Nat) (tailLength : Option Nat) : ArityRead :=
  match tailLength with
  | some extra => if prefixSize + extra = expected then .permits else .rejects
  | none => if expected < prefixSize then .rejects else .waiting

theorem arity_read_exact (expected prefixSize : Nat) (tailLength : Option Nat) :
    (vectorArity expected prefixSize tailLength = .permits ↔
      ∀ extra, allowedLength tailLength extra → prefixSize + extra = expected) ∧
    (vectorArity expected prefixSize tailLength = .rejects ↔
      ¬ ∃ extra, allowedLength tailLength extra ∧ prefixSize + extra = expected) ∧
    (vectorArity expected prefixSize tailLength = .waiting ↔
      (∃ extra, allowedLength tailLength extra ∧ prefixSize + extra = expected) ∧
      ∃ extra, allowedLength tailLength extra ∧ prefixSize + extra ≠ expected) := by
  cases tailLength with
  | some size =>
    by_cases exactSize : prefixSize + size = expected <;>
      simp [vectorArity, allowedLength, exactSize]
  | none =>
    by_cases tooMany : expected < prefixSize
    · have impossible : ¬ ∃ extra, prefixSize + extra = expected := by
        rintro ⟨extra, found⟩
        omega
      have denied : ∃ extra, prefixSize + extra ≠ expected := ⟨0, by omega⟩
      simp [vectorArity, allowedLength, tooMany, impossible, denied]
    · have yes : ∃ extra, prefixSize + extra = expected :=
        ⟨expected - prefixSize, by omega⟩
      have no : ∃ extra, prefixSize + extra ≠ expected :=
        ⟨expected + 1, by omega⟩
      have notAll : ¬ ∀ extra, prefixSize + extra = expected := by
        obtain ⟨witness, different⟩ := no
        exact fun all => different (all witness)
      simp [vectorArity, allowedLength, tooMany, yes, no, notAll]

/-- Revealing the length of an opaque tail can settle waiting, but it
cannot overturn an already decided arity on the same prefix and demand. -/
theorem decided_arity_survives_refinement (expected prefixSize : Nat)
    {before after : Option Nat}
    (refines : ∀ extra, allowedLength after extra → allowedLength before extra) :
    (vectorArity expected prefixSize before = .permits →
      vectorArity expected prefixSize after = .permits) ∧
    (vectorArity expected prefixSize before = .rejects →
      vectorArity expected prefixSize after = .rejects) := by
  have old := arity_read_exact expected prefixSize before
  have new := arity_read_exact expected prefixSize after
  exact ⟨fun yes => new.1.mpr fun extra allowed => old.1.mp yes extra (refines extra allowed),
    fun no => new.2.1.mpr fun ⟨extra, allowed, eq⟩ =>
      old.2.1.mp no ⟨extra, refines extra allowed, eq⟩⟩

private theorem arguments_same_length {rule : RewriteRule} {spec : RuleBindingSpec}
    {ambient depth index : Nat} {site : RulePatternSite} {path : List Nat}
    {initial final : Assignment} {patterns values : List Pattern}
    (matched : Arguments rule spec ambient site path depth initial index patterns values final) :
    patterns.length = values.length := by
  induction patterns generalizing initial index values with
  | nil => cases matched; rfl
  | cons first rest ih =>
    cases matched with
    | cons _ tail => exact congrArg Nat.succ (ih tail)

/-- Arity rejection excludes a structural match against every allowed
materialized tail. Arity permission alone does not match the elements. -/
theorem rejected_arity_has_no_materialized_match
    (rule : RewriteRule) (spec : RuleBindingSpec) (ambient depth : Nat)
    (site : RulePatternSite) (path : List Nat) (initial : Assignment)
    (patterns visible tail : List Pattern) (tailLength : Option Nat)
    (allowed : allowedLength tailLength tail.length)
    (rejected : vectorArity patterns.length visible.length tailLength = .rejects) :
    matchAt rule spec ambient site path depth initial (.collection .vec patterns none)
      (.collection .vec (visible ++ tail) none) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro result found
  have impossible := (arity_read_exact patterns.length visible.length tailLength).2.1.mp rejected
  cases matchAt_sound found with
  | bag different _ => exact different rfl
  | vector paired =>
    have same := arguments_same_length paired
    exact impossible ⟨tail.length, allowed, by simpa [List.length_append] using same.symm⟩

namespace Controls

def ty : TypeExpr := .base "T"
def bagTy : TypeExpr := .collection .hashBag ty
def vecTy : TypeExpr := .collection .vec ty
def declare (name : String) (param : Option TypeExpr) : GrammarRule :=
  { label := name, category := "T",
    params := param.toList.map (TermParam.simple "item"),
    syntaxPattern := [.terminal name] ++ param.toList.map (fun _ => .nonTerminal "item"),
    collectionRepresentation := .wrapped }

def pack : RewriteRule :=
  { name := "pack", typeContext := [("x",ty),("tail",bagTy)], premises := [],
    left := .apply "f" [.collection .hashBag [.fvar "x"] (some "tail")],
    right := .apply "g" [.collection .vec [.fvar "x"] (some "tail")] }
def one : RewriteRule :=
  { name := "one", typeContext := [("x",ty)], premises := [],
    left := .apply "g" [.collection .vec [.fvar "x"] none],
    right := .apply "h" [.fvar "x"] }
def lang : LanguageDef.Source :=
  { LanguageDef.Source.empty "declaredBadTail" with
    types := [TypeDecl.plain "T"],
    terms := [declare "f" (some bagTy), declare "g" (some vecTy), declare "h" (some ty),
      declare "a" none, declare "b" none],
    rewrites := [pack, one] }

def nounA : Pattern := .apply "a" []
def nounB : Pattern := .apply "b" []
def tag (value : Pattern) : Pattern := .apply "g" [value]
def openA : Pattern := .collection .vec [nounA] (some "tail")
def openB : Pattern := .collection .vec [nounB] (some "tail")
def oneA : Pattern := .collection .vec [nounA] none
def twoAB : Pattern := .collection .vec [nounA, nounB] none
def answerA : Pattern := .apply "h" [nounA]

/-- Constructor validation is not the uniform compiler's admission check.
There is no unknown-constructor error hiding the unsupported RHS splice. -/
theorem syntactic_validation_does_not_approve_rekinding :
    lang.validate = [] ∧ EquationRules.clausesOf lang [] = .error (.restOfResult "pack") := by
  refine ⟨?_, EquationRules.Controls.eq_error_of_refusalOf ?_⟩
  · decide_cbv
  · decide_cbv

/-- The checked entry refuses the presentation at every term and in every
relation environment: its rule check rejects the re-kinding rule that
syntactic validation accepts. The unchecked runs below are reachable only
by calling the engine directly. -/
theorem checked_step_refuses_rekinding (relations : RelationEnv) (term : Pattern) :
    CheckedStep.step? [] relations lang term = none :=
  CheckedStep.step?_eq_none_iff.mpr (by decide_cbv)

/-- The unchecked sequence is real: it first carries an open rest through a
cross-kind splice, and then the raw matcher does not inspect that rest. -/
theorem unchecked_reader_guesses_empty_tail :
    rewriteStepWithPremises lang (.apply "f" [.collection .hashBag [nounA, nounB] none]) =
      [tag openA, tag openB] ∧ rewriteStepWithPremises lang (tag openA) = [answerA] := by
  decide_cbv

/-- The guessed answer is not justified by the visible prefix. Extending
the same prefix by one legal element removes the match. -/
theorem tail_completions_have_different_readiness :
    rewriteStepWithPremises lang (tag oneA) = [answerA] ∧
      rewriteStepWithPremises lang (tag twoAB) = [] := by
  decide_cbv

def hold : RewriteRule :=
  { name := "hold", typeContext := [("x",ty)], premises := [],
    left := .fvar "x", right := .apply "h" [.fvar "x"] }
def spec : RuleBindingSpec := { dependencies := [("x", [])] }

theorem scoped_capture_keeps_tail_without_enumerating :
    (matchAt hold spec 0 .left [] 0 [] hold.left openA).map
      (fun assignment => assignment.map (fun binding => (binding.1, binding.2.body))) =
        [[("x", openA)]] ∧ matchAt one spec 0 .left [] 0 [] one.left (tag openA) = [] := by
  decide_cbv

theorem known_length_wait_and_early_rejection :
    vectorArity 1 1 none = .waiting ∧
    vectorArity 1 2 none = .rejects ∧
    vectorArity 3 1 (some 2) = .permits := by
  decide_cbv

/-- Equal length permits both resumes; it does not determine the answer
or license reusing the bindings from the other completion. -/
theorem equal_shape_does_not_determine_resumed_binding :
    vectorArity 1 0 (some 1) = .permits ∧
    rewriteStepWithPremises lang (tag oneA) = [answerA] ∧
    rewriteStepWithPremises lang (tag (.collection .vec [nounB] none)) =
      [.apply "h" [nounB]] ∧ answerA ≠ .apply "h" [nounB] := by
  decide_cbv

end Controls
end Mettapedia.GSLT.Compilation.Uniform.CollectionTailBoundary
