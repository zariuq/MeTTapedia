module

public import Mettapedia.OSLF.Syntax.JudgmentPredicateEvidence
public import Mettapedia.OSLF.Syntax.JudgmentPredicateGrounding
public import Mettapedia.OSLF.Syntax.RuleAvailabilityControls

/-!
# Controls for judgment predicates

One parameter can make a firing unavailable in the empty context.
Another parameter can distinguish two proofs of the same step. A
substitution that identifies their values keeps the claim and loses
that distinction.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.JudgmentPredicates.Controls

open _root_.CategoryTheory
open ContextualRootEvents RuleAvailability.Controls IntrinsicScopedConditionalPresheaf
open Mettapedia.GSLT.Topos

abbrev raw := BindingCloneAlgebra.terms sig
abbrev programsAt := semanticPrograms raw .process
abbrev closed := stage raw []

/-- The subject enters two fields that bind their own keys. Only the
second field uses the subject, so swapping the two fields changes it. -/
def twoKeys : Template raw .key [([.key], .key), ([.key], .key)] :=
  .cons (.var .zero) (.cons (.var (.succ .zero)) .nil)

theorem avoids_capture :
    (observe twoKeys).app (stage raw [.key]) (.var .zero) ≠
      FreeBindingTerms.FamilyArgs.cons (.var .zero) (.cons (.var .zero) .nil) := by
  intro captured
  have computed := observe_apply twoKeys (stage raw [.key]) (.var .zero)
  have impossible := computed.symm.trans captured
  change FreeBindingTerms.FamilyArgs.cons (S := sig) (F := Term sig)
      (Γ := [Kind.key]) (bs := [Kind.key])
      (Term.var (S := sig) (Γ := [Kind.key, Kind.key]) .zero)
      (.cons (bs := [Kind.key]) (Term.var (.succ .zero)) .nil) = _ at impossible
  cases impossible

abbrev needsKey := Unused.extend base [.key]
abbrev query := Rewrite.template (s := Kind.process) needsKey (.var .zero) (.op .finish .nil)
abbrev project := Rewrite.endpoints needsKey
abbrev canFinish := holds query (Subfunctor.range project)

theorem missing_key : missingSort catalogue = some Kind.key := by decide

theorem uniform_test_fails : allGround catalogue = false := by decide

/-- There is no closed instance with the required key. -/
theorem unavailable : start ∉ canFinish.obj closed := by
  intro member
  obtain ⟨e⟩ := (mem_iff_evidence project query (X := closed) start).mp member
  have event : Event needsKey start finish :=
    Rewrite.events (s := Kind.process) needsKey (.var .zero) (.op .finish .nil) start e
  exact no_closed_step ((Event.closed_iff_rootStep (rule := needsKey) start finish).mp ⟨event⟩)

def openKey : closed ⟶ stage raw [.key] :=
  Quiver.Hom.op (show (stage raw [.key]).unop ⟶ closed.unop from fun i => Fin.elim0 i)

/-- The same endpoints, now with the key variable as a witness. -/
def underBinder : Evidence project query (X := stage raw [.key]) (programsAt.map openKey start) :=
  (Rewrite.events (s := Kind.process) needsKey (.var .zero) (.op .finish .nil)
    (Γ := [.key]) (.op .start .nil)).symm
      (Unused.recover base [.key] (Event.map (S := sig) (Γ := []) (Δ := [.key])
        (fun _ i => nomatch i) direct) (fun _ i => .var i))

theorem not_future_absence : start ∉ (canFinish ⇨ ⊥).obj closed := by
  intro absent
  have empty := (negative_iff_no_future_evidence project query (X := closed) start).mp absent
  exact (empty _ openKey).false underBinder

abbrev spare := Unused.extend base [.process]
abbrev sameStep := Rewrite.template (s := Kind.process) spare (.var .zero) (.op .finish .nil)
abbrev sameEndpoints := Rewrite.endpoints spare
abbrev two := stage raw [.process, .process]
abbrev one := stage raw [.process]
abbrev first : Term sig [.process, .process] .process := .var .zero
abbrev second : Term sig [.process, .process] .process := .var (.succ .zero)
abbrev here : Term sig [.process, .process] .process := .op .start .nil

def choose (v : Term sig [.process, .process] .process) :
    Evidence sameEndpoints sameStep (X := two) here :=
  (Rewrite.events (s := Kind.process) spare (.var .zero) (.op .finish .nil) here).symm
    (Unused.recover base [.process] (Event.map (S := sig) (Γ := []) (Δ := [.process, .process])
       (fun _ i => nomatch i) direct)
       (supply (A := raw) v))

def contract : two ⟶ one :=
  Quiver.Hom.op (show one.unop ⟶ two.unop from
    fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Term.var .zero
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        exact Term.var .zero)

private theorem same_assignment (u v : Instance spare [.process])
    (h : u.close .process .zero = v.close .process .zero) : u = v := by
  have bodies : u.body = v.body := by
    funext i
    exact Fin.elim0 i
  have env : u.close = v.close := by
    funext a i
    cases i with
    | zero => exact h
    | succ j => cases j
  cases u
  cases v
  cases bodies
  cases env
  rfl

theorem two_proofs_become_one :
    choose first ≠ choose second ∧
      (choose first).map contract = (choose second).map contract := by
  constructor
  · intro equal
    have impossible : first = second :=
      congrArg (fun e : Evidence sameEndpoints sameStep (X := two) here =>
        (show Instance spare [.process, .process] from e.val).close .process .zero) equal
    cases impossible
  · apply Subtype.ext
    -- The two assignments now both return the one surviving variable.
    apply same_assignment
    rfl

end Mettapedia.OSLF.Binding.JudgmentPredicates.Controls
