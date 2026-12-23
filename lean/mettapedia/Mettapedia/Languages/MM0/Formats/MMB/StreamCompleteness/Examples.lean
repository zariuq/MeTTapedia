module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Theories
public import Mettapedia.Languages.MM0.Kernel.ProofSharing

/-!
# Examples for the completeness of proof streams

One file has implication, quantification, equality and a definition whose body has a dummy: `tr` is `all y (eq y y)`. Its
three axioms are `p, q ⊢ imp p q`, `p ⊢ all x p` and `⊢ eq a a`.

* `below`: from `imp tr tr` follows `imp (all x (eq x x)) tr`. The proof needs a conversion below `imp`, which gives the
  dummy of the definition the name `x`. A stream exists by the theorem, and the one that its proof builds is accepted.
* `truth`: `⊢ tr`. The statement has no variable, and the derivation uses a dummy.
* `variable_refused`: no stream proves an arbitrary statement `⊢ p` in this file, although there are streams for the two
  theorems above.
* `undeclared_refused`: a definition whose body depends on a variable that its result does not declare has no stream.
* `early_refused`: if `⊢ tr` stands before the axioms from which it follows, no proof streams are accepted for the file.

Statements that have a derivation and no stream, because a condition of the theorem fails, are in `Conditions`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Examples

open Kernel
open MeTTa.StreamReading (terms termDeclaration)
open MeTTa.DeclarationSoundness (Allowed sorts)
open MeTTa.FileSoundness (definitions theorems)

/-! ## The file -/

/-- Descriptors: a closed statement, a closed number, a bound variable for numbers that is the first bound variable of its
entry, and a statement that may depend on this variable. -/
def prop : ExprType := ⟨0, false, ∅⟩
def number : ExprType := ⟨1, false, ∅⟩
def variable₀ : ExprType := ⟨1, true, {0}⟩
def open₀ : ExprType := ⟨0, false, {0}⟩

/-- The terms `imp p q`, `all x p`, `eq a b` and `tr = all y (eq y y)`; the axioms `p, q ⊢ imp p q`, `p ⊢ all x p` and
`⊢ eq a a`. -/
def tables : Tables where
  sorts := [{ provable := true }, {}]
  terms := [⟨0, [prop, prop], prop, none⟩, ⟨0, [variable₀, open₀], prop, none⟩, ⟨0, [number, number], prop, none⟩,
    ⟨0, [], prop, some [.term 1, .dummy 1, .term 2, .ref 0, .ref 0]⟩]
  thms := [⟨[prop, prop], [.term 0, .ref 0, .ref 1, .hyp, .ref 1, .hyp, .ref 0]⟩,
    ⟨[variable₀, open₀], [.term 1, .ref 0, .ref 1, .hyp, .ref 1]⟩, ⟨[number], [.term 2, .ref 0, .ref 0]⟩]

def statements : List Statement :=
  [⟨.sort, []⟩, ⟨.sort, []⟩, ⟨.term, []⟩, ⟨.term, []⟩, ⟨.term, []⟩,
    ⟨.term, [.dummy 1, .ref 0, .ref 0, .term 2, .term 1]⟩,
    ⟨.axiomDecl, [.ref 0, .hyp, .ref 1, .hyp, .ref 0, .ref 1, .term 0]⟩,
    ⟨.axiomDecl, [.ref 1, .hyp, .ref 0, .ref 1, .term 1]⟩, ⟨.axiomDecl, [.ref 0, .ref 0, .term 2]⟩]

theorem accepted : verify tables statements = true := by decide

/-- So the tables hold the declarations of a theory that the kernel admits in this order. -/
theorem theory_admitted : ∃ admissions theory, Theory.Runs {} admissions theory ∧ InOrder 0 0 0 admissions ∧
    admissions.map statementKind = statements.map (·.kind) ∧ MeTTa.FileSoundness.Represents theory tables :=
  ((exists_streams_iff_runs _).mp ⟨statements, rfl, accepted⟩).2

/-- The file with one more theorem. -/
def withTheorem (entry : ThmEntry) : Tables := { tables with thms := tables.thms ++ [entry] }

/-! ## A conversion below another term -/

/-- `{x}: imp tr tr ⊢ imp (all x (eq x x)) tr`. -/
def below : ThmEntry :=
  ⟨[variable₀], [.term 0, .term 1, .ref 0, .term 2, .ref 0, .ref 0, .term 3, .hyp, .term 0, .term 3, .term 3]⟩

/-- The statement as the kernel reads it. -/
def belowDeclaration : TheoremDecl where
  arguments := [.bound 1]
  hypotheses := [Preterm.applyArgs (.term 0) [.term 3, .term 3]]
  conclusion := Preterm.applyArgs (.term 0)
    [Preterm.applyArgs (.term 1) [.var 0, Preterm.applyArgs (.term 2) [.var 0, .var 0]], .term 3]

/-- The kernel derives it from its hypothesis by a conversion: `tr` is unfolded in the first argument, with `x` for the
dummy. -/
theorem below_justified : Justified tables below false where
  loads := by decide
  statement := by
    refine ⟨belowDeclaration, by decide, (TheoremDecl.check_iff _ _ _).mp (by decide +kernel), fun _ =>
      ⟨[], (fun _ member => nomatch member), ?_⟩⟩
    exact ((ProofWitness.check_iff _ _ _ _ _
      (.conversion (.congruence 0 [.unfold 3 [] [0], .refl (.term 3)]) (.hyp 0)) _).mp (by decide +kernel)).derives

/-- **So a stream proves it.** -/
theorem below_accepted : ∃ proof,
    verify (withTheorem below) (statements ++ [⟨.theoremDecl, proof⟩]) = true :=
  (extends_iff accepted below).mpr below_justified

/-- The stream that the proof of the theorem builds. The hypothesis is built and recorded. Then the conclusion is built,
the hypothesis is taken as a proof, and `conv` leaves the goal that the two are equal. In this goal the definition is on the
right, so the sides are exchanged; `cong` leads to the arguments, the first goal is closed by unfolding `tr`, and the second
one has equal sides. -/
def belowStream : List ProofCmd :=
  [.termSave 3, .ref 1, .termSave 0, .hyp,
   .ref 0, .ref 0, .ref 0, .termSave 2, .termSave 1, .ref 1, .termSave 0,
   .ref 3, .conv, .symm, .cong, .ref 5, .unfold, .refl, .refl]

theorem belowStream_accepted :
    verify (withTheorem below) (statements ++ [⟨.theoremDecl, belowStream⟩]) = true := by decide

/-- The sides must be exchanged: the machine unfolds only a definition on the left. -/
theorem without_symm_refused :
    verify (withTheorem below) (statements ++ [⟨.theoremDecl, belowStream.erase .symm⟩]) = false := by decide

/-! ## A dummy in a derivation -/

/-- `⊢ tr`. -/
def truth : ThmEntry := ⟨[], [.term 3]⟩

/-- The kernel derives it with a dummy `y`: `⊢ eq y y` by the third axiom, `⊢ all y (eq y y)` by the second, and the
definition is folded. -/
theorem truth_justified : Justified tables truth false where
  loads := by decide
  statement := by
    refine ⟨⟨[], [], .term 3⟩, by decide, (TheoremDecl.check_iff _ _ _).mp (by decide +kernel), fun _ =>
      ⟨[1], fun sort member => ?_, ?_⟩⟩
    · obtain rfl := List.mem_singleton.mp member
      exact ⟨{}, rfl, rfl, rfl⟩
    · exact ((ProofWitness.check_iff _ _ _ _ _ (.conversion (.symm (.unfold 3 [] [0]))
        (.theoremApp 1 [.var 0, Preterm.applyArgs (.term 2) [.var 0, .var 0]] [.theoremApp 2 [.var 0] []])) _).mp
          (by decide +kernel)).derives

theorem truth_accepted : ∃ proof,
    verify (withTheorem truth) (statements ++ [⟨.theoremDecl, proof⟩]) = true :=
  (extends_iff accepted truth).mpr truth_justified

/-! ## Statements without a derivation -/

/-- A variable converts only into a variable, because the body of the definition is an application. -/
theorem variable_of_converts {context : Context} {left right : Preterm} {sort : Nat}
    (converts : Converts (terms tables) (definitions tables) context left right sort) :
    (∃ x, left = .var x) ↔ ∃ x, right = .var x := by
  have application (t : Nat) (es : List Preterm) : ¬ ∃ x, Preterm.applyArgs (.term t) es = .var x :=
    fun ⟨_, same⟩ => variable_ne_application same.symm
  induction converts using Converts.rec (motive_2 := fun lefts rights _ _ => lefts.length = rights.length) with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | congruence => exact iff_of_false (application _ _) (application _ _)
  | @unfold symbol _ arguments images result known unfolds =>
    refine iff_of_false (application _ _) fun ⟨x, same⟩ => ?_
    cases unfolds with
    | @intro _ body _ _ defined _ _ substituted =>
      have only : symbol = 3 := by
        by_contra other
        have none : definitions tables symbol = none := by
          match symbol, other with
          | 0, _ | 1, _ | 2, _ => decide
          | n + 4, _ => simp [definitions, tables]
        rw [none] at defined
        cases defined
      subst only
      obtain rfl : (⟨[1], Preterm.applyArgs (.term 1) [.var 0, Preterm.applyArgs (.term 2) [.var 0, .var 0]]⟩ :
        Definition.Body) = body := Option.some.inj ((by decide : definitions tables 3 = some _).symm.trans defined)
      subst same
      cases substituted
  | nil => rfl
  | cons _ _ _ _ _ ih => exact congrArg (· + 1) ih

/-- Without hypotheses the file proves no variable: the conclusions of its axioms are applications. -/
theorem no_variable_derived {context : Context} {hypotheses : List Preterm} {e : Preterm}
    (derived : Derives (terms tables) (definitions tables) (theorems tables) context hypotheses e)
    (none : hypotheses = []) : ¬ ∃ x, e = .var x := by
  induction derived using Derives.rec (motive_2 := fun _ _ => hypotheses = []) with
  | hypothesis member => rw [none] at member; cases member
  | @theoremApp T declaration _ _ known instantiates _ _ =>
    rintro ⟨x, same⟩
    have substituted := instantiates.conclusion
    rw [same] at substituted
    match T with
    | 0 =>
      obtain rfl := Option.some.inj ((by decide : theorems tables 0 = some ⟨[.regular 0 ∅, .regular 0 ∅],
        [.var 0, .var 1], Preterm.applyArgs (.term 0) [.var 0, .var 1]⟩).symm.trans known)
      cases substituted
    | 1 =>
      obtain rfl := Option.some.inj ((by decide : theorems tables 1 = some ⟨[.bound 1, .regular 0 {0}], [.var 1],
        Preterm.applyArgs (.term 1) [.var 0, .var 1]⟩).symm.trans known)
      cases substituted
    | 2 =>
      obtain rfl := Option.some.inj ((by decide : theorems tables 2 = some ⟨[.regular 1 ∅], [],
        Preterm.applyArgs (.term 2) [.var 0, .var 0]⟩).symm.trans known)
      cases substituted
    | n + 3 => simp [theorems, tables] at known
  | conversion converts _ ih => exact fun found => ih ((variable_of_converts converts).mpr found)
  | nil => exact none
  | cons => exact none

/-- `⊢ p` for an arbitrary statement `p`. -/
def arbitrary : ThmEntry := ⟨[prop], [.ref 0]⟩

/-- **No stream proves an arbitrary statement**, by the exactness of the theorem. -/
theorem variable_refused (proof : List ProofCmd) :
    verify (withTheorem arbitrary) (statements ++ [⟨.theoremDecl, proof⟩]) = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  obtain ⟨declaration, declared, _, derivable⟩ := ((extends_iff accepted arbitrary).mp ⟨proof, checked⟩).statement
  obtain rfl := Option.some.inj ((by decide : Statements.theoremDecl tables.terms arbitrary =
    some ⟨[.regular 0 ∅], [], .var 0⟩).symm.trans declared)
  obtain ⟨_, _, derived⟩ := derivable rfl
  exact no_variable_derived derived rfl ⟨0, rfl⟩

/-! ## A definition that hides a variable -/

/-- `{x}: eq x x` as the body of a definition whose result does not declare that it depends on `x`. -/
def undeclared : TermEntry := ⟨0, [variable₀], prop, some [.term 2, .ref 0, .ref 0]⟩

/-- **No stream is accepted for it**: the body is not admissible. -/
theorem undeclared_refused (proof : List ProofCmd) : checkTermDecl tables undeclared proof = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  obtain ⟨body, read, admissible⟩ := ((term_accepted_iff_justified (admitted_of_verify accepted)).mp
    ⟨proof, checked⟩).body _ rfl
  obtain rfl := Option.some.inj (Prod.mk.inj (Option.some.inj ((by decide : Statements.termDecl tables.terms undeclared =
    some (termDeclaration undeclared, some ⟨[], Preterm.applyArgs (.term 2) [.var 0, .var 0]⟩)).symm.trans read))).2
  exact absurd ((Definition.checkBody_iff _ _ _ _).mpr admissible) (by decide +kernel)

/-- With the declared dependency a stream is accepted. -/
theorem declared_accepted : checkTermDecl tables { undeclared with ret := open₀ } [.ref 0, .ref 0, .term 2] = true := by
  decide

/-! ## A theorem before its axioms -/

/-- The declarations of the file with `⊢ tr` as the first assertion. -/
def early : Tables := { tables with thms := truth :: tables.thms }

def earlyKinds : List StatementKind :=
  [.sort, .sort, .term, .term, .term, .term, .theoremDecl, .axiomDecl, .axiomDecl, .axiomDecl]

/-- **No proof streams are accepted for this file**, although its axioms prove the theorem: at its place nothing is derivable.
So the order of the declarations is part of what a file states. -/
theorem early_refused (others : List Statement) (kinds : others.map (·.kind) = earlyKinds) :
    verify early others = false := by
  refine Bool.eq_false_iff.mpr fun checked => ?_
  have here := ((exists_streams_iff _).mp ⟨others, kinds, checked⟩).each
    (([.sort, .sort, .term, .term, .term, .term] : List StatementKind).map fun kind => ⟨kind, []⟩) ⟨.theoremDecl, []⟩
    (([.axiomDecl, .axiomDecl, .axiomDecl] : List StatementKind).map fun kind => ⟨kind, []⟩) rfl
  obtain ⟨entry, found, justified⟩ := here
  obtain rfl : truth = entry := Option.some.inj found
  obtain ⟨declaration, declared, _, derivable⟩ := justified.statement
  obtain rfl := Option.some.inj ((by decide : Statements.theoremDecl (tables.terms.take 4) truth =
    some ⟨[], [], .term 3⟩).symm.trans declared)
  obtain ⟨_, _, derived⟩ := derivable rfl
  exact no_derivation_without_hypotheses_or_theorems _ _ _ _ derived

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Examples
