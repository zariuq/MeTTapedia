module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AppliedWitnessControls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TheoremFile

/-!
# The public theorem questions for a rigid application

The two questions ask whether the statement is a proposition and
whether this particular term proves it. Both tests together reduce to
the two comparisons of universe vectors. The file result keeps the
questions before and after the submission, at their own environments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation

open Mettapedia.Languages.Lean.Spec
open InstanceObservation (Entry Equivalent universeOne)
open Revision (Theory)
open EqualityRecursion (relation)
open PublicArticle
open Lean4Lean (VLevel)
open _root_.Lean (Name)

abbrev carrierOf (a : Name) := InstanceObservation.ground a

def testPair (α : AxiomPolicy) (name : Name) (U : Nat) (A x y : Expr) :=
  ordinary α (.constant (.thmInfo name U (relation one A x y)
    (EqualityRecursion.reflexive one A x)))

variable {t : Theory} {U : Nat} {a i c : Name} {ls ms xs ys : List VLevel} {α : AxiomPolicy}
    (file : InstanceObservation.File α t) (safe : α.allowUnsafe = false)
    (domain : Entry t a universeOne) (mono : domain.info.uvars = 0)
    (fn : Entry t c (InstanceObservation.arrow a)) (arg : Entry t i (carrierOf a))
    (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U) (len : ls.length = fn.info.uvars)
    (first : ∀ l ∈ xs, l.WF U) (second : ∀ l ∈ ys, l.WF U) (num : xs.length = arg.info.uvars)

section

include file safe domain mono fn arg left right len first second num

theorem pair_iff (name : Name) :
    (∀ q ∈ testPair α name U (carrierOf a) (call c ls i xs) (call c ms i ys), q.holds t) ↔
      Equivalent ls ms ∧ Equivalent xs ys := by
  rw [testPair, TheoremProposals.questions]
  have reflects := call_witness (P := fun _ => False) file safe .nil .initial domain fn arg mono
    left right len first second num
  refine ⟨fun h => reflects.mp h.2, fun both => ⟨?_,reflects.mpr both⟩⟩
  have term := InstanceObservation.apply_same (Γ := []) fn arg left right len first second num both.1 both.2
  exact EqualityRecursion.compare_indices file.fragment.extendsEq (u := one) trivial
    (carrier_formed domain mono) (term.trans term.symm) (term.symm.trans term)

end

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Articles (Policy publishing)
open ThreeFamilies (Symbol)
open MixedArticleAgreement (Action publications)
open OriginalArticle (Steps)
open SelectedSpine (Host)
open Execution (Checks)

noncomputable section

variable {N : Type} [DecidableEq N] {M : Places N} {f : Symbol → N} {refer : N → Name}
    {p : Policy} {ss : Steps N p} {actions : List Action} {before after : Tests} {name : Name}

include file safe domain mono fn arg left right len first second num

/-- No assumption that the other questions have succeeded is needed.
In particular, an instance mismatch excludes acceptance on every host. -/
theorem article
    (parsed : PublicArticle.File M f refer α p [] .empty ss actions
      (before ++ (testPair α name U (carrierOf a) (call c ls i xs) (call c ms i ys)).map (t,·) ++ after))
    (free : RawPublications.Fits .empty actions)
    (allowed : ProjectionUniverses.checked .empty (publications actions) = true) (F : Host N) :
    Checks F p [] ss ↔ (publishing N p).Scoped [] ss ∧ Satisfied before ∧
      (Equivalent ls ms ∧ Equivalent xs ys) ∧ Satisfied after := by
  rw [parsed.selected safe free allowed F, List.append_assoc]
  have split (p q : Tests) : Satisfied (p ++ q) ↔ Satisfied p ∧ Satisfied q :=
    List.forall_mem_append
  rw [split, batch, pair_iff file safe domain mono fn arg left right len first second num]

end

open InstanceObservation.Examples (full third function datum applied)

namespace Controls

theorem left_and_right (name : Name) (f x : Bool) :
    (∀ q ∈ testPair {} name 0 carrier (applied original original) (applied (edited f) (edited x)),
      q.holds full) ↔ f = false ∧ x = false := by
  have wf (b : Bool) : ∀ l ∈ edited b, l.WF 0 := by cases b <;> decide +kernel
  have old : ∀ l ∈ original, l.WF 0 := by decide +kernel
  rw [pair_iff third.1 rfl InstanceObservation.Examples.domain rfl function datum
    old (wf _) rfl old (wf _) rfl]
  cases f <;> cases x <;> simp only [same,different,Bool.true_eq_false,and_self,and_false,false_and]

end Controls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityObservation
