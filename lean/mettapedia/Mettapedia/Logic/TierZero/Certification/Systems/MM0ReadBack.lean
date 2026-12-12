module

public import Mettapedia.Logic.TierZero.Certification.Criterion
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0

/-!
# MM0's proofs are certificates: accepted proof objects read back as derivations

MM0's own proof objects are `ProofWitness` trees: references to local hypotheses, applications
of table entries with their substitution images and ordered children, and conversions carrying
conversion witnesses. MM0's logic at a scope is the judgment signature of its three rules
(`signature`). This file shows that the proof objects are derivations of that signature, at the
level of data.

* **Reading** (`read`). A witness accepted for a claim reads as a derivation of the claim, node
  by node. Every node concludes the claim it is checked against, and its premises are computed
  from the node's own data, never extracted from the proof of acceptance. A hypothesis reference
  reads as a `hypothesis` node, without premises. A theorem application reads as a `theoremApp`
  node whose premises are the hypotheses of its table entry instantiated at its arguments
  (`theoremInstance?`), in declaration order, read from its children in order. A conversion
  reads as a `conversion` node whose one premise is the left endpoint its conversion witness
  computes, read from its child; the conversion witness certifies the side condition and is
  erased.
* **Every derivation is read** (`read_onto`). A theorem application collects the witnesses of
  its premises in order, and a conversion step gets a conversion witness from the completeness
  of conversion witnesses.
* **Read-back** (`readBack`). The two together are a read-back of MM0's own checker for the
  provability of the signature, so that checker's exact authority follows from the reading
  alone.
* **Many-to-one** (`read_conversion_irrelevant`). Two accepted conversions of the same proof to
  the same claim read as the same derivation, whatever their conversion witnesses.

Controls, at the scope of the kernel's own proof controls: the modus ponens witness of `q` from
the local hypotheses `p` and `p → q` reads as the theorem application of modus ponens to the
two hypothesis nodes (`Controls.read_modusPonens`). The same witness claimed for `p` is refused,
and so is the witness with its two children swapped, although `q` is provable
(`Controls.refused_witnesses`). Folding a definition in one step and the same fold preceded by
a reflexivity step are different accepted conversion witnesses whose proofs read as one
derivation (`Controls.read_forgets_conversion_witness`), while unfolding in the wrong direction
is refused (`Controls.unfoldStep_refused`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.MM0

open Mettapedia.TypeTheory
open Mettapedia.Languages.MM0.Kernel

/-! ## What acceptance says, node by node -/

/-- The theorem instance that an application node computes from its own data: the table entry
at its index, instantiated at its arguments. -/
def theoremInstance? (scope : BorrowedProofCursor.Scope) (index : Nat) (arguments : List Preterm) :
    Option TheoremInstance :=
  (scope.theorems index).bind fun declaration =>
    declaration.instantiate? scope.signature scope.context arguments

theorem theoremInstance?_eq_some_iff {scope : BorrowedProofCursor.Scope} {index : Nat}
    {arguments : List Preterm} {instantiation : TheoremInstance} :
    theoremInstance? scope index arguments = some instantiation ↔
      ∃ declaration, scope.theorems index = some declaration ∧
        TheoremDecl.Instantiates scope.signature scope.context declaration arguments
          instantiation := by
  simp only [theoremInstance?, Option.bind_eq_some_iff, TheoremDecl.instantiate_eq_some_iff]

/-- A computed theorem instance is an instance of the `theoremApp` rule. -/
theorem rule_of_theoremInstance? {scope : BorrowedProofCursor.Scope} {index : Nat}
    {arguments : List Preterm} {instantiation : TheoremInstance}
    (computed : theoremInstance? scope index arguments = some instantiation) :
    BorrowedProofCursor.Rules scope instantiation.hypotheses instantiation.conclusion := by
  obtain ⟨_, known, instantiated⟩ := theoremInstance?_eq_some_iff.mp computed
  exact .theoremApp known instantiated

section Acceptance

variable {scope : BorrowedProofCursor.Scope} {expression : Preterm}

/-- Acceptance is the checking relation of the submitted witness. -/
theorem checker_check_iff {witness : ProofWitness} :
    (checker scope).check expression witness = true ↔
      ProofWitness.Checks scope.signature scope.definitions scope.theorems scope.context
        scope.hypotheses witness expression :=
  ProofWitness.check_iff _ _ _ _ _ _ _

/-- The `i`-th child of a checked list proves the `i`-th expression. -/
theorem checksList_get {children : List ProofWitness} {expressions : List Preterm}
    (checked : ProofWitness.ChecksList scope.signature scope.definitions scope.theorems
      scope.context scope.hypotheses children expressions)
    {i : Nat} (inChildren : i < children.length) (inExpressions : i < expressions.length) :
    ProofWitness.Checks scope.signature scope.definitions scope.theorems scope.context
      scope.hypotheses (children.get ⟨i, inChildren⟩)
      (expressions.get ⟨i, inExpressions⟩) := by
  induction children generalizing expressions i with
  | nil => exact absurd inChildren (Nat.not_lt_zero i)
  | cons child children ih =>
      cases checked with
      | cons head tail =>
          cases i with
          | zero => exact head
          | succ i =>
              exact ih tail (Nat.lt_of_succ_lt_succ inChildren)
                (Nat.lt_of_succ_lt_succ inExpressions)

/-- Children of the right number, the `i`-th proving the `i`-th expression, form a checked
list. -/
theorem checksList_of_get {children : List ProofWitness} {expressions : List Preterm}
    (length : children.length = expressions.length)
    (pointwise : ∀ i (inChildren : i < children.length) (inExpressions : i < expressions.length),
      ProofWitness.Checks scope.signature scope.definitions scope.theorems scope.context
        scope.hypotheses (children.get ⟨i, inChildren⟩)
        (expressions.get ⟨i, inExpressions⟩)) :
    ProofWitness.ChecksList scope.signature scope.definitions scope.theorems scope.context
      scope.hypotheses children expressions := by
  induction children generalizing expressions with
  | nil =>
      cases expressions with
      | nil => exact .nil
      | cons => simp at length
  | cons child children ih =>
      cases expressions with
      | nil => simp at length
      | cons expression expressions =>
          exact .cons (pointwise 0 (Nat.succ_pos _) (Nat.succ_pos _))
            (ih (by simpa using length) fun i inChildren inExpressions =>
              pointwise (i + 1) (Nat.succ_lt_succ inChildren) (Nat.succ_lt_succ inExpressions))

/-- An accepted hypothesis reference names a local hypothesis that is the claim. -/
theorem accepted_hyp {index : Nat}
    (accepted : (checker scope).check expression (.hyp index) = true) :
    scope.hypotheses[index]? = some expression := by
  cases checker_check_iff.mp accepted with
  | hyp found => exact found

/-- An accepted theorem application computes a theorem instance from its own data; its children
prove the instance's hypotheses in order, and the instance concludes the claim. -/
theorem accepted_theoremApp {index : Nat} {arguments : List Preterm} {children : List ProofWitness}
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true) :
    ∃ instantiation, theoremInstance? scope index arguments = some instantiation ∧
      ProofWitness.ChecksList scope.signature scope.definitions scope.theorems scope.context
        scope.hypotheses children instantiation.hypotheses ∧
      instantiation.conclusion = expression := by
  cases checker_check_iff.mp accepted with
  | theoremApp known instantiated checked =>
      exact ⟨_, theoremInstance?_eq_some_iff.mpr ⟨_, known, instantiated⟩, checked, rfl⟩

/-- An accepted conversion's witness computes a conversion from the conclusion of its child to
the claim. -/
theorem accepted_conversion {witness : ConvWitness} {child : ProofWitness}
    (accepted : (checker scope).check expression (.conversion witness child) = true) :
    ∃ left sort,
      witness.conversion? scope.signature scope.definitions scope.context =
          some ⟨left, expression, sort⟩ ∧
        ProofWitness.Checks scope.signature scope.definitions scope.theorems scope.context
          scope.hypotheses child left := by
  cases checker_check_iff.mp accepted with
  | conversion converted checked => exact ⟨_, _, converted.eval, checked⟩

theorem theoremInstance?_ne_none {index : Nat} {arguments : List Preterm}
    {children : List ProofWitness}
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true) :
    theoremInstance? scope index arguments ≠ none := by
  obtain ⟨_, computed, _⟩ := accepted_theoremApp accepted
  simp [computed]

theorem conversion?_ne_none {witness : ConvWitness} {child : ProofWitness}
    (accepted : (checker scope).check expression (.conversion witness child) = true) :
    witness.conversion? scope.signature scope.definitions scope.context ≠ none := by
  obtain ⟨_, _, computed, _⟩ := accepted_conversion accepted
  simp [computed]

section TheoremApp

variable {index : Nat} {arguments : List Preterm} {children : List ProofWitness}
  {instantiation : TheoremInstance}

theorem theoremApp_checks
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true)
    (computed : theoremInstance? scope index arguments = some instantiation) :
    ProofWitness.ChecksList scope.signature scope.definitions scope.theorems scope.context
        scope.hypotheses children instantiation.hypotheses ∧
      instantiation.conclusion = expression := by
  obtain ⟨found, foundComputed, checked, concludes⟩ := accepted_theoremApp accepted
  obtain rfl := Option.some.inj (foundComputed.symm.trans computed)
  exact ⟨checked, concludes⟩

/-- The instance an accepted application computes is an instance of the `theoremApp` rule,
concluding the claim. -/
theorem theoremApp_rule
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true)
    (computed : theoremInstance? scope index arguments = some instantiation) :
    BorrowedProofCursor.Rules scope instantiation.hypotheses expression :=
  (theoremApp_checks accepted computed).2 ▸ rule_of_theoremInstance? computed

theorem theoremApp_child_lt
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true)
    (computed : theoremInstance? scope index arguments = some instantiation)
    (position : Fin instantiation.hypotheses.length) : position.val < children.length :=
  Nat.lt_of_lt_of_eq position.isLt (theoremApp_checks accepted computed).1.length_eq.symm

/-- The child at a premise position is accepted for the hypothesis at that position. -/
theorem theoremApp_child_accepted
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true)
    (computed : theoremInstance? scope index arguments = some instantiation)
    (position : Fin instantiation.hypotheses.length) :
    (checker scope).check (instantiation.hypotheses.get position)
      (children.get ⟨position.val, theoremApp_child_lt accepted computed position⟩) = true :=
  checker_check_iff.mpr (checksList_get (theoremApp_checks accepted computed).1
    (theoremApp_child_lt accepted computed position) position.isLt)

end TheoremApp

section Conversion

variable {witness : ConvWitness} {child : ProofWitness} {converted : ConversionResult}

theorem conversion_checks
    (accepted : (checker scope).check expression (.conversion witness child) = true)
    (computed : witness.conversion? scope.signature scope.definitions scope.context =
      some converted) :
    Converts scope.signature scope.definitions scope.context converted.left expression
        converted.sort ∧
      ProofWitness.Checks scope.signature scope.definitions scope.theorems scope.context
        scope.hypotheses child converted.left := by
  obtain ⟨_, _, found, checked⟩ := accepted_conversion accepted
  obtain rfl := Option.some.inj (found.symm.trans computed)
  exact ⟨(ConvWitness.conversion_sound found).derives, checked⟩

/-- The conversion an accepted witness computes is an instance of the `conversion` rule, from
its left endpoint to the claim. -/
theorem conversion_rule
    (accepted : (checker scope).check expression (.conversion witness child) = true)
    (computed : witness.conversion? scope.signature scope.definitions scope.context =
      some converted) :
    BorrowedProofCursor.Rules scope [converted.left] expression :=
  .conversion (conversion_checks accepted computed).1

/-- The child of an accepted conversion is accepted for the left endpoint. -/
theorem conversion_child_accepted
    (accepted : (checker scope).check expression (.conversion witness child) = true)
    (computed : witness.conversion? scope.signature scope.definitions scope.context =
      some converted)
    (position : Fin [converted.left].length) :
    (checker scope).check ([converted.left].get position) child = true := by
  obtain ⟨_ | n, bound⟩ := position
  · exact checker_check_iff.mpr (conversion_checks accepted computed).2
  · simp at bound

end Conversion

end Acceptance

/-! ## The reading -/

/-- The derivation by a rule instance with no premises. -/
def leaf {scope : BorrowedProofCursor.Scope} {expression : Preterm}
    (rule : BorrowedProofCursor.Rules scope [] expression) :
    JudgmentDerivation.Derivation (signature scope) expression :=
  .node ⟨⟨([], expression), rule⟩, rfl⟩ fun position => position.down.elim0

/-- **Reading an accepted proof object as a derivation** of MM0's rules, at the claim it is
accepted for. Each node concludes that claim; its premises are computed from the node's own data:
none for a hypothesis reference, the instantiated hypotheses of the table entry for a theorem
application, and the left endpoint of the conversion for a conversion, whose witness is
erased. -/
def read (scope : BorrowedProofCursor.Scope) :
    (expression : Preterm) → (witness : ProofWitness) →
    (checker scope).check expression witness = true →
      JudgmentDerivation.Derivation (signature scope) expression
  | _, .hyp _, accepted => leaf (.hypothesis (accepted_hyp accepted))
  | expression, .theoremApp index arguments children, accepted =>
      match computed : theoremInstance? scope index arguments with
      | none => absurd computed (theoremInstance?_ne_none accepted)
      | some instantiation =>
          .node ⟨⟨(instantiation.hypotheses, expression), theoremApp_rule accepted computed⟩,
              rfl⟩
            fun position =>
              read scope (instantiation.hypotheses.get position.down)
                (children.get
                  ⟨position.down.val, theoremApp_child_lt accepted computed position.down⟩)
                (theoremApp_child_accepted accepted computed position.down)
  | expression, .conversion witness child, accepted =>
      match computed : witness.conversion? scope.signature scope.definitions scope.context with
      | none => absurd computed (conversion?_ne_none accepted)
      | some converted =>
          .node ⟨⟨([converted.left], expression), conversion_rule accepted computed⟩, rfl⟩
            fun position =>
              read scope ([converted.left].get position.down) child
                (conversion_child_accepted accepted computed position.down)
termination_by _ witness _ => sizeOf witness
decreasing_by
  · exact Nat.lt_of_lt_of_le (List.sizeOf_get _ _) (by simp +arith)
  · simp +arith

section Computation

variable {scope : BorrowedProofCursor.Scope} {expression : Preterm}

/-- A hypothesis reference reads as the `hypothesis` leaf of its claim. -/
theorem read_hyp {index : Nat} (accepted : (checker scope).check expression (.hyp index) = true) :
    read scope expression (.hyp index) accepted = leaf (.hypothesis (accepted_hyp accepted)) := by
  rw [read]

/-- A theorem application reads as the `theoremApp` node of the instance its own data compute,
with its children read at the instantiated hypotheses in order. -/
theorem read_theoremApp {index : Nat} {arguments : List Preterm} {children : List ProofWitness}
    (accepted : (checker scope).check expression (.theoremApp index arguments children) = true)
    {instantiation : TheoremInstance}
    (computed : theoremInstance? scope index arguments = some instantiation) :
    read scope expression (.theoremApp index arguments children) accepted =
      .node ⟨⟨(instantiation.hypotheses, expression),
          theoremApp_rule accepted computed⟩, rfl⟩ fun position =>
          read scope (instantiation.hypotheses.get position.down)
            (children.get ⟨position.down.val,
              theoremApp_child_lt accepted computed position.down⟩)
            (theoremApp_child_accepted accepted computed position.down) := by
  rw [read]
  split
  next none_eq => exact absurd computed (by simp [none_eq])
  next found some_eq =>
    obtain rfl := Option.some.inj (some_eq.symm.trans computed)
    rfl

/-- A conversion reads as the `conversion` node from the left endpoint its witness computes, with
its child read at that endpoint. -/
theorem read_conversion {witness : ConvWitness} {child : ProofWitness}
    (accepted : (checker scope).check expression (.conversion witness child) = true)
    {converted : ConversionResult}
    (computed : witness.conversion? scope.signature scope.definitions scope.context =
      some converted) :
    read scope expression (.conversion witness child) accepted =
      .node ⟨⟨([converted.left], expression), conversion_rule accepted computed⟩, rfl⟩
        fun position =>
          read scope ([converted.left].get position.down) child
            (conversion_child_accepted accepted computed position.down) := by
  rw [read]
  split
  next none_eq => exact absurd computed (by simp [none_eq])
  next found some_eq =>
    obtain rfl := Option.some.inj (some_eq.symm.trans computed)
    rfl

/-- The reading depends on the witness only, not on the proof of its acceptance. -/
theorem read_congr {first second : ProofWitness} (same : first = second)
    (acceptedFirst : (checker scope).check expression first = true)
    (acceptedSecond : (checker scope).check expression second = true) :
    read scope expression first acceptedFirst = read scope expression second acceptedSecond := by
  subst same
  rfl

/-- **The reading forgets conversion witnesses**: two accepted conversions of the same proof to
the same claim read as the same derivation, whatever their conversion witnesses. -/
theorem read_conversion_irrelevant {first second : ConvWitness} {child : ProofWitness}
    (acceptedFirst : (checker scope).check expression (.conversion first child) = true)
    (acceptedSecond : (checker scope).check expression (.conversion second child) = true) :
    read scope expression (.conversion first child) acceptedFirst =
      read scope expression (.conversion second child) acceptedSecond := by
  obtain ⟨left, _, computedFirst, childFirst⟩ := accepted_conversion acceptedFirst
  obtain ⟨_, _, computedSecond, childSecond⟩ := accepted_conversion acceptedSecond
  obtain rfl := childFirst.deterministic childSecond
  rw [read_conversion acceptedFirst computedFirst, read_conversion acceptedSecond computedSecond]

end Computation

/-! ## Every derivation is read -/

/-- **Every derivation of MM0's rules is the reading of an accepted proof object.** -/
theorem read_onto (scope : BorrowedProofCursor.Scope) {expression : Preterm}
    (d : JudgmentDerivation.Derivation (signature scope) expression) :
    ∃ witness, ∃ accepted : (checker scope).check expression witness = true,
      read scope expression witness accepted = d := by
  refine JudgmentDerivation.Derivation.rec (motive := fun judgment d =>
    ∃ witness, ∃ accepted : (checker scope).check judgment witness = true,
      read scope judgment witness accepted = d) ?_ d
  intro judgment rule premises ih
  obtain ⟨⟨⟨hypotheses, conclusion⟩, membership⟩, concludes⟩ := rule
  change conclusion = judgment at concludes
  subst concludes
  choose witnesses accepted same using ih
  cases membership with
  | @hypothesis index _ found =>
      refine ⟨.hyp index, checker_check_iff.mpr (.hyp found), ?_⟩
      rw [read_hyp]
      exact congrArg (JudgmentDerivation.Derivation.node _)
        (funext fun position => position.down.elim0)
  | @theoremApp index declaration arguments instantiation known instantiated =>
      have computed : theoremInstance? scope index arguments = some instantiation :=
        theoremInstance?_eq_some_iff.mpr ⟨declaration, known, instantiated⟩
      have checked : ProofWitness.ChecksList scope.signature scope.definitions scope.theorems
          scope.context scope.hypotheses (List.ofFn fun i => witnesses ⟨i⟩)
          instantiation.hypotheses :=
        checksList_of_get List.length_ofFn fun i _ inExpressions => by
          rw [List.get_ofFn]
          exact checker_check_iff.mp (accepted ⟨⟨i, inExpressions⟩⟩)
      have whole :=
        checker_check_iff.mpr (ProofWitness.Checks.theoremApp known instantiated checked)
      refine ⟨.theoremApp index arguments (List.ofFn fun i => witnesses ⟨i⟩), whole, ?_⟩
      rw [read_theoremApp whole computed]
      exact congrArg (JudgmentDerivation.Derivation.node _) (funext fun position =>
        (read_congr (List.get_ofFn _ _) _ _).trans (same position))
  | @conversion left right sort converts =>
      obtain ⟨conversionWitness, conversionChecked⟩ := converts.certificate_exists
      have whole := checker_check_iff.mpr (ProofWitness.Checks.conversion conversionChecked
        (checker_check_iff.mp (accepted ⟨⟨0, Nat.zero_lt_one⟩⟩)))
      refine ⟨.conversion conversionWitness (witnesses ⟨⟨0, Nat.zero_lt_one⟩⟩), whole,
        ?_⟩
      rw [read_conversion whole conversionChecked.eval]
      refine congrArg (JudgmentDerivation.Derivation.node _) (funext fun position => ?_)
      obtain ⟨⟨_ | n, bound⟩⟩ := position
      · exact same ⟨⟨0, bound⟩⟩
      · change n + 1 < 1 at bound
        omega

/-- **MM0's proofs are certificates.** Every proof object that MM0's checker accepts reads back as
a derivation of its claim in the signature of MM0's own rules, and every derivation is the
reading of an accepted proof object. The reading is many-to-one: it forgets conversion witnesses
(`read_conversion_irrelevant`). Its authority, `(readBack scope).authority`, is the statement of
`checker_authority`, recovered from the reading alone. -/
def readBack (scope : BorrowedProofCursor.Scope) :
    DeBruijn.ReadBack (signature scope) (checker scope) where
  read := read scope
  onto := read_onto scope

example (scope : BorrowedProofCursor.Scope) :
    (checker scope).Authority (signature scope).Provable :=
  (readBack scope).authority

/-! ## Controls -/

namespace Controls

/-- The table entry of modus ponens, instantiated at `p, q`, has the hypotheses `p` and
`p → q`, which are the local hypotheses of the scope, and concludes `q`. -/
theorem modusPonens_instance :
    theoremInstance? modusPonensScope 0 [.var 0, .var 1] =
      some ⟨ProofControls.hypotheses, .var 1⟩ := by
  decide +kernel

/-- The derivation of `q` by the modus ponens theorem from the local hypotheses `p` and `p → q`:
a theorem-application node with two premises, the hypothesis nodes of `p` and of `p → q`. -/
def modusPonensDerivation : JudgmentDerivation.Derivation (signature modusPonensScope) (.var 1) :=
  .node ⟨⟨(ProofControls.hypotheses, .var 1),
      rule_of_theoremInstance? modusPonens_instance⟩, rfl⟩
    fun position => leaf (.hypothesis (index := position.down.val)
      (List.getElem?_eq_getElem position.down.isLt))

/-- **The read-back of the modus ponens witness is the modus ponens derivation.** -/
theorem read_modusPonens :
    read modusPonensScope (.var 1) ProofControls.mp ProofControls.modus_ponens_accepts =
      modusPonensDerivation := by
  refine (read_theoremApp (scope := modusPonensScope) (children := [.hyp 0, .hyp 1])
    ProofControls.modus_ponens_accepts modusPonens_instance).trans ?_
  refine congrArg (JudgmentDerivation.Derivation.node _) (funext fun position => ?_)
  obtain ⟨⟨_ | _ | n, bound⟩⟩ := position
  · exact read_hyp _
  · exact read_hyp _
  · change n + 1 + 1 < 2 at bound
    omega

/-- **Negative control**: the modus ponens witness claimed for `p` instead of `q` is refused, and
so is the witness with its two children swapped, although `q` is provable. Neither is read. -/
theorem refused_witnesses :
    (checker modusPonensScope).check (.var 0) ProofControls.mp = false ∧
      (checker modusPonensScope).check (.var 1) (.theoremApp 0 [.var 0, .var 1] [.hyp 1, .hyp 0]) =
        false :=
  ⟨wrongConclusion_refused, by decide +kernel⟩

/-- Folding the definition `t₁ x := x` at `x := p` in one step: `p` converts to `t₁ p`. -/
def foldStep : ConvWitness := .symm (.unfold 1 [.var 0] [])

/-- The same fold, preceded by a reflexivity step at `p`. -/
def paddedFoldStep : ConvWitness := .trans (.refl (.var 0)) foldStep

theorem foldStep_accepted :
    (checker modusPonensScope).check (.app (.term 1) (.var 0)) (.conversion foldStep (.hyp 0)) =
      true := by
  decide +kernel

theorem paddedFoldStep_accepted :
    (checker modusPonensScope).check (.app (.term 1) (.var 0))
      (.conversion paddedFoldStep (.hyp 0)) = true := by
  decide +kernel

/-- **The reading forgets conversion witnesses**: the one-step fold and the padded fold are
different conversion witnesses, both accepted for `t₁ p` from the hypothesis `p`, and the two
proofs read as the same derivation. -/
theorem read_forgets_conversion_witness :
    foldStep ≠ paddedFoldStep ∧
      read modusPonensScope _ _ foldStep_accepted =
        read modusPonensScope _ _ paddedFoldStep_accepted :=
  ⟨nofun, read_conversion_irrelevant _ _⟩

/-- Negative control: unfolding the definition, the wrong direction, is refused for the same
claim. -/
theorem unfoldStep_refused :
    (checker modusPonensScope).check (.app (.term 1) (.var 0))
      (.conversion (.unfold 1 [.var 0] []) (.hyp 0)) = false := by
  decide +kernel

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.MM0
