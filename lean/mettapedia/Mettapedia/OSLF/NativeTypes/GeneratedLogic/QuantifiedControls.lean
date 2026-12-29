module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedModels

/-!
# Four relations on a two-sort request system

A request and its answer have distinct sorts. One label permits
every answer, another copies the requested bit, a third always
returns the first bit and a fourth is absent. The laws quantify
over the respective sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

namespace Requests

inductive Value where
  | request (bit : Bool)
  | answer (bit : Bool)
  deriving DecidableEq, Repr

open Value

def input := TypeExpr.base "Request"
def output := TypeExpr.base "Answer"

def allowed : Value → StepLabel → Value → Bool
  | .request b,.rule i,.answer c => i == 0 || (i == 1 && b == c) || (i == 2 && !c)
  | .request _,.any,.answer _ => true
  | _,_,_ => false

def model : FiniteStructure Value where
  elements := [request false,request true,answer false,answer true]
  complete := by
    rintro (b|b) <;> cases b <;> simp
  step := allowed
  built x c ps := ps.isEmpty && c == (match x with
    | .request false => "Left" | .request true => "Right"
    | .answer false => "No" | .answer true => "Yes")
  split _ _ _ _ := false
  empty _ _ := false
  single _ _ _ := false
  body _ _ := false
  multiBody _ _ _ := false
  bound _ _ := false
  typed x t := match x with | .request _ => t == input | .answer _ => t == output
  named x p := p == .apply (match x with
    | .request false => "Left" | .request true => "Right"
    | .answer false => "No" | .answer true => "Yes") []
  same x y := decide (x = y)
  apply inner _ := inner
  inRelation x r := x == answer true && r == "Positive"

def theory := native model.native
def allPairs : Law 2 := .edge 1 (.rule 0) 0
def copiesBit : Law 2 := .edge 1 (.rule 1) 0
def oneBit : Law 2 := .edge 1 (.rule 2) 0
def absent : Law 2 := .edge 1 (.rule 3) 0

def ask (q : Law 0) := check model q empty

theorem asks (q : Law 0) : ask q ↔ theory.valid q := check_iff model q empty

theorem pointwise_only :
    theory.valid (Law.total input output copiesBit) ∧ ¬ theory.valid (Law.common input output copiesBit) :=
  ⟨(asks _).mp (by decide),fun same => Bool.false_ne_true ((asks _).mpr same)⟩

theorem all_have_common : theory.valid (Law.common input output allPairs) :=
  (asks _).mp (by decide)

theorem specified_absent : ¬ theory.valid (Law.total input output absent) :=
  fun yes => Bool.false_ne_true ((asks _).mpr yes)

theorem specified_multivalued : ¬ theory.valid (Law.functional input output allPairs) :=
  fun yes => Bool.false_ne_true ((asks _).mpr yes)

theorem specified_wrong : ¬ theory.valid (Law.complies input output oneBit copiesBit) :=
  fun yes => Bool.false_ne_true ((asks _).mpr yes)

theorem specified_working : theory.valid (Law.selector input output copiesBit allPairs) :=
  (asks _).mp (by decide)

theorem specified_unique :
    ∃ f : Section theory input output copiesBit, Meets f allPairs ∧
      ∀ g : Section theory input output copiesBit, f = g :=
  (selector_separated (fun _ _ => decide_eq_true_iff)).mp specified_working

/-- After selecting the request and a matching output, every further
output of that same request agrees with the selected one. -/
def dependent : Law 0 :=
  .allOf input (.allWithin output copiesBit
    (.allWithin output (.edge 2 (.rule 1) 0) (.equal 0 1)))

theorem dependent_checked : theory.valid dependent := (asks _).mp (by decide)

theorem independent_output_fails :
    ¬ theory.valid (.allOf input (.allWithin output copiesBit
      (.allWithin output (.edge 2 (.rule 0) 0) (.equal 0 1)))) :=
  fun yes => Bool.false_ne_true ((asks _).mpr yes)

/-- Each request can reach every answer. A hidden component breaks
that assertion despite preserving every context-free modal formula. -/
theorem modal_does_not_imply_quantified :
    theory.valid (.allOf input (.allOf output allPairs)) ∧
    ¬ (native (copies model.native Bool)).valid (.allOf input (.allOf output allPairs)) :=
  ⟨(asks _).mp (by decide),incompatible_copies (x := request true) (y := answer true) rfl rfl _⟩

abbrev Printed := Value × ℕ

def allRows : List Printed :=
  [(request true,0),(answer true,1),(request false,0),(answer false,1),(answer true,2)]

def page (rows : List Printed) (final : Bool) : Survey Printed Value :=
  Survey.fromModel model Prod.fst rows final

theorem full_page_exact {n : ℕ} (q : Law n) (a : Tuple Printed n) :
    (page allRows true).evaluate q a = some (check model q (Prod.fst ∘ a)) := by
  refine Survey.fromModel_correct _ _ _ (fun _ _ => decide_eq_true_iff) ?_ q a
  rintro t (b|b) _ <;> cases b <;> simp [allRows]

def atLeast (k : ℕ) : Law 0 := .count k output (.test 0 .top)

theorem duplicates_ignored : (page allRows true).evaluate (atLeast 3) empty = some false := by decide
theorem two_distinct : (page allRows true).evaluate (atLeast 2) empty = some true := by decide
theorem missing_is_open :
    (page [(answer false,0),(answer false,1)] false).evaluate (atLeast 2) empty = none := by decide
theorem found_in_open :
    (page [(answer false,0),(answer true,0)] false).evaluate (atLeast 2) empty = some true := by decide

/-- An incorrectly sealed single answer cannot be treated as a model
of the original observations. -/
theorem bad_seal :
    ¬ (page [(answer false,0)] true).Completion (theory.restrict Prod.fst) := by
  intro valid
  have two : (theory.restrict (Prod.fst : Printed → Value)).valid (atLeast 2) := by
    exact ⟨(answer true,0),⟨rfl,True.intro⟩,(answer false,0),⟨⟨rfl,True.intro⟩,Bool.false_ne_true⟩,True.intro⟩
  exact (valid.sound (atLeast 2) empty).2 (by decide) two

end Requests
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
