module

public import Mettapedia.Languages.MeTTa.PeTTa.ActivationDispatch
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingDecides

/-!
# Meeting an expression destination without retaining a constructed root

A firing supplies the children of an ordinary expression in its own scope.
If the destination has resolved to another expression, the unifier only needs
the paired children. The root is unnecessary even when children are open.
Read the coordinates in the entrance bindings, then thread the solution of
each pair into the next. Neither an unbound destination nor a list requiring
a change of representation is an ordinary pair of expression spines.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ActivationMeet

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame (readThrough)
open Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision (subst_expression)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Unifying (Unified unifyTerms unifyLists resolve applySubst_expression)

abbrev Environment := Mettapedia.Languages.MeTTa.SubstitutionAlgebra.Subst

/-- Only the child reads retain the activation. Each pair uses the same
two-sided unifier as a complete expression, including its occurs check. -/
def meet (ρ : Environment) (epoch : Nat) (bindings : Subst) (fuel : Nat)
    (destination source : List Atom) : Unified :=
  match fuel with
  | 0 => .exhausted
  | n + 1 => unifyLists (unifyTerms n) bindings destination
      (source.map (fun x => applySubst bindings (readThrough ρ epoch x)))

theorem meet_exact (ρ : Environment) (epoch : Nat) (bindings : Subst)
    (fuel : Nat) (target : Atom) (destination source : List Atom)
    (resolved : resolve bindings target = .expression destination) :
    meet ρ epoch bindings fuel destination source =
      unifyTerms fuel bindings target (readThrough ρ epoch (.expression source)) := by
  cases fuel with
  | zero => rfl
  | succ n =>
    have items : readThrough ρ epoch (.expression source) =
        .expression (source.map (readThrough ρ epoch)) := by
      exact subst_expression _ _
    rw [items, unifyTerms, resolved]
    simp only [resolve, applySubst_expression, List.map_map, Function.comp_def, meet]

/-- Matching both coordinates independently would accept these two
individually successful matches. The shared slot makes the pair fail. -/
theorem repeated_slot :
    unifyTerms 2 [] (.var "x") (.symbol "a") = .ok [("x", .symbol "a")] ∧
    unifyTerms 2 [] (.var "x") (.symbol "b") = .ok [("x", .symbol "b")] ∧
    unifyLists (unifyTerms 2) [] [.var "x", .var "x"] [.symbol "a", .symbol "b"] =
      .clash := by decide

/-- An open destination can retain the complete constructed value. -/
theorem escaping_root :
    unifyTerms 2 [] (.var "out") (.expression [.symbol "a"]) =
      .ok [("out", .expression [.symbol "a"])] ∧
    unifyTerms 2 [] (.var "out") (.expression [.var "out"]) = .clash := by decide

end Mettapedia.Languages.MeTTa.PeTTa.ActivationMeet
