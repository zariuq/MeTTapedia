module

public import Mettapedia.GSLT.Compilation.EvaluationWireTraces
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Batteries.Tactic.OpenPrivate
public meta import Mettapedia.GSLT.Compilation.EvaluationWirePaths
public meta import Mettapedia.GSLT.Compilation.EvaluationWireFiring

/-! # The constructor must survive entry into a shared argument list

Two constructors choose different operands of the same list. Both must
allow the descent into their list field. Once there, a policy that sees
only the current node and its children has lost the constructor. An
observer of the chosen operand separates these two behaviours.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RulePositions (Policy probe ContextStep context_exact)
open EvaluationMetagraphValues (tag)
open Control.AuthoredEvaluation (Machine)

/-- Permission to reach some operand of either constructor is permission
to enter its list. Below that point the two probes are identical at all
operand routes, including for policies that inspect every sibling. -/
theorem shared_spine_permission (policy : Policy) (left right : String) (xs : List Pattern) (i j : Nat)
    (ps qs : Path) (a b : Tree)
    (l : probe policy (wire (.apply left xs)) (route (i::ps)) = some a)
    (r : probe policy (wire (.apply right xs)) (route (j::qs)) = some b) :
    probe policy (wire (.apply left xs)) (route (j::qs)) = some b ∧
    probe policy (wire (.apply right xs)) (route (i::ps)) = some a := by
  let atList (h : String) := policy (tag "ap") [text h,spine xs] 1
  let below (k : Nat) (path : Path) := probe policy (spine xs) (itemPort k ++ route path)
  change (if atList left then below i ps else none) = some a at l
  change (if atList right then below j qs else none) = some b at r
  change (if atList left then below j qs else none) = some b ∧ (if atList right then below i ps else none) = some a
  cases hl : atList left <;> cases hr : atList right <;> simp_all only [Bool.false_eq_true,ite_true,ite_false,
    reduceCtorEq,and_self]

namespace OppositeOrders
open scoped LanguageDef.ModuleSource.Commands LanguageDef.ModuleSource.ComputedViews
#module_file "../../../../../metta/gslt/examples/evaluation/PortOrders.module"

protected def lang : LanguageDef.Source := module_language_view% PortOrders.language.toOption
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.OppositeOrders (lang)
open Mettapedia.GSLT.Control.AuthoredEvaluation (model)
protected def order : Control.AuthoredEvaluation.Spec :=
  ⟨["Done"],[⟨"LeftFirst",[0,1]⟩,⟨"RightFirst",[1,0]⟩]⟩
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.OppositeOrders (order)
def machine : Machine := model lang order (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def work := Pattern.apply "Work" []
def done_ := Pattern.apply "Done" []
def two (head : String) := Pattern.apply head [work,work]

protected def destinations (head : String) (p : Path) :=
  (results machine RelationEnv.empty (wire (two head)) p).map (fun ans => readWire ans.2)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths.OppositeOrders (destinations)

#guard destinations "LeftFirst" [0] = [some (.apply "LeftFirst" [done_,work])]
#guard destinations "LeftFirst" [1] = []
#guard destinations "RightFirst" [0] = []
#guard destinations "RightFirst" [1] = [some (.apply "RightFirst" [work,done_])]

/-- Even these two reachable ground inputs preclude a representation by
one node-local port policy over the packed syntax. The stored leaf at
both requested ports is Work. -/
theorem no_local_policy :
    ¬ ∃ policy : Policy, ∀ h ∈ ["LeftFirst","RightFirst"], ∀ k ∈ [0,1],
      (probe policy (wire (two h)) (route [k]) = some (wire work) ↔
        (destinations h [k]).isEmpty = false) := by
  rintro ⟨policy,agree⟩
  have left := (agree "LeftFirst" (by simp) 0 (by simp)).mpr (by decide +kernel)
  have right := (agree "RightFirst" (by simp) 1 (by simp)).mpr (by decide +kernel)
  have crossed := (shared_spine_permission policy "LeftFirst" "RightFirst" [work,work] 0 1 [] [] _ _ left right).1
  have extra := (agree "LeftFirst" (by simp) 1 (by simp)).mp crossed
  have missing : (destinations "LeftFirst" [1]).isEmpty = true := by decide +kernel
  simp [missing] at extra

end OppositeOrders
end Mettapedia.GSLT.Compilation.EvaluationWirePaths
