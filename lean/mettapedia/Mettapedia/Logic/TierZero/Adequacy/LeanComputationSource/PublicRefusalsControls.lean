module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRefusals

/-! # Distinguishing structural decisions from unanswered typing questions -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicArticle.Inspection.Controls

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)

def side (u : VLevel) : InductiveType := ⟨`Side,.sort u,[],u,[],none⟩
def left : InductiveType := ⟨`Left,.sort (.param 0),[],.param 0,[],none⟩
def pair (level : VLevel) : InductDecl := ⟨1,[],[left,side level]⟩
def levels (level : VLevel) : Test := .level (pair level) (side level)

def ask (q : Test) : Theory × Test := (.empty,q)
def pending : Theory × Test := ask (.term (.formation 0 (.sort .zero)))

/-- The levels may have different syntax yet agree on every assignment. -/
theorem equal_levels :
    scan [ask (levels (.max (.param 0) .zero))] = .remaining [] := by
  have eq : VLevel.max (.param 0) .zero ≈ (pair (.max (.param 0) .zero)).resultLevel := by
    rw [Lean4Lean.VLevel.equiv_def]
    intro ls
    change max _ 0 = _
    exact Nat.max_zero _
  have wf : VLevel.WF 1 (.max (.param 0) .zero) := by decide
  change join 1 (if VLevel.WF 1 (.max (.param 0) .zero) then
    (if VLevel.max (.param 0) .zero ≈ (pair (.max (.param 0) .zero)).resultLevel then
      Result.remaining [] else .refused 0 .unequalLevels) else .refused 0 .outOfScope) (.remaining []) = _
  rw [ite_eq_left wf,ite_eq_left eq]
  rfl

theorem repeated :
    scan [pending,ask (levels (.param 0)),pending] = .remaining [pending,pending] := by
  rfl

theorem shifted :
    scan [pending,ask (levels (.param 0)),ask (levels (.param 1))] = .refused 2 .outOfScope := by
  rfl

theorem wrong_level :
    scan [pending,ask (levels .zero)] = .refused 1 .unequalLevels := by
  rfl

def marks (imp project : Bool) : Features := ⟨imp,false,false,project,false⟩
def request (project : Bool) : Revision.Layout.Request :=
  ⟨pair (.param 0),false,some [marks true false,marks true project],[],[]⟩

theorem no_marker :
    scan [ask (.markers (request false) (marks true false))] = .remaining [] := by
  rfl

/-- It suffices that the second member has a projection marker. -/
theorem disabled :
    scan [ask (.markers (request true) (marks true false))] = .refused 0 .impredicativeProjection := by
  rfl

def fieldRequest : Test :=
  .term (.typing 0 (.lam (.sort .zero) (.proj `Box 0 (.bvar 0))) (.sort .zero))

def withBox : Theory :=
  { Theory.empty with index := fun n => if n == `Box then some (marks false true) else none }

theorem missing_field :
    scan [ask fieldRequest] = .refused 0 .unavailableProjection := by
  rfl

/-- Enabling a projection permits search. It does not answer the typing question. -/
theorem permission_only :
    scan [(withBox,fieldRequest)] = .remaining [(withBox,fieldRequest)] := by
  have access : withBox.allow Features.projections `Box = true := by
    simp [Theory.allow,withBox,marks]
  simp only [scan,fieldRequest,inspect,subject,Theory.permitted,access]
  rfl

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicArticle.Inspection.Controls
