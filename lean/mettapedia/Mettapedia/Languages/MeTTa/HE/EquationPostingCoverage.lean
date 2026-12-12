module

public import Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier
public import Mettapedia.Languages.MeTTa.HE.FirstSuccessSourceApplicability
public import Mettapedia.Util.StableCandidatePostings

/-! # A posting miss is not a completed HE frontier
A literal disagreement rules out a unifier. Whether the reference checked
search finished discovering that fact is a second, observable question. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.HE.EquationPostingCoverage
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Steps (EquationWork)
open CheckedEquationFrontier
open QueryBindingProjection.AliasReadout (unifyReadouts)

private theorem empty_acc (xs ys : List Atom) (d : Nat) :
    matchAtomsList xs ys [] d = [] := by
  induction d generalizing xs ys with
  | zero => rfl
  | succ d ih => cases xs <;> cases ys <;> simp [matchAtomsList,ih]

private theorem symbols_miss (a b : String) (different : a ≠ b) (d : Nat) :
    matchAtoms (.symbol a) (.symbol b) d = [] := by
  cases d <;> simp [matchAtoms,getMetaType,different]

/-- Even arbitrary open or deeply nested suffixes cannot undo the failed
first-operand match. This does not assert that every budget is covered. -/
theorem first_operand_miss (qh ph : Atom) (a b : String) (qt pt : List Atom)
    (different : a ≠ b) (d : Nat) :
    matchAtoms (.expression (qh :: .symbol a :: qt)) (.expression (ph :: .symbol b :: pt)) d = [] := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [matchAtoms]
    change (List.filter _ (if (qh :: .symbol a :: qt).length == (ph :: .symbol b :: pt).length then
      matchAtomsList (qh :: .symbol a :: qt) (ph :: .symbol b :: pt) [Bindings.empty] d else [])) = []
    split <;> try rfl
    cases d with
    | zero => rfl
    | succ d =>
      simp only [matchAtomsList]
      cases d with
      | zero => rfl
      | succ d =>
        have zero (bs : List Bindings) : bs.flatMap (fun _ => ([] : List Bindings)) = [] :=
          List.flatMap_eq_nil_iff.mpr (by simp)
        simp [matchAtomsList,symbols_miss a b different,zero,empty_acc]

theorem candidate_on_miss (q p : Atom) (env : Bindings) (d i : Nat) (l r body : Atom)
    (miss : matchAtoms q p d = []) :
    candidate q env d i l r p body =
      if matchCovered d (.atoms q p) then some [] else none := by
  simp [candidate,unifyMatchesCovered,unifyReadouts,miss]

/-- A negative certificate is about the raw pair. Fresh incoming bindings
do not invalidate it: no merge can be reached. -/
theorem reusable_negative (q p : Atom) (base extra : Nat)
    (covered : matchCovered base (.atoms q p) = true) (absent : matchAtoms q p base = [])
    (env : Bindings) (i : Nat) (l r body : Atom) :
    candidate q env (base+extra) i l r p body = some [] := by
  have stable := matchCovered_stable base extra (.atoms q p) covered
  change matchAtoms q p (base+extra) = matchAtoms q p base at stable
  rw [candidate_on_miss _ _ _ _ _ _ _ _ (stable.trans absent)]
  simp [matchCovered_mono base extra (.atoms q p) covered]

def unary (head arg : String) : Atom := .expression [.symbol head,.symbol arg]

open Mettapedia.Machines.ReadOnlyQuery

private theorem symbols_covered (xs ys : List String) (acc : List Bindings) :
    matchCovered (xs.length+1) (.lists (xs.map Atom.symbol) (ys.map Atom.symbol) acc) = true := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> simp [matchCovered,depthCovered,MatchDepth.body,run]
  | cons x xs ih =>
    cases ys with
    | nil => simp [matchCovered,depthCovered,MatchDepth.body,run]
    | cons y ys =>
      let d := xs.length+1
      have headReady : matchCovered d (.atoms (.symbol x) (.symbol y)) = true := by
        dsimp [d]
        by_cases eq : x=y <;>
          simp [matchCovered,depthCovered,MatchDepth.body,MatchDepth.rawAtoms,getMetaType,Atom.symbolType,run_map,run,eq]
      have mergeReady (b : Bindings) := FirstSuccessSourceApplicability.merge_empty_covered b xs.length
      have merged (b : Bindings) : mergeBindings b Bindings.empty d = [b] := by simp [d,mergeBindings,Bindings.empty]
      have matched : matchAtoms (.symbol x) (.symbol y) d = if x=y then [Bindings.empty] else [] := by
        by_cases eq : x=y <;> simp [d,matchAtoms,getMetaType,eq]
        rfl
      have tailReady := ih ys
      change matchCovered (d+1) _ = true
      rw [matchCovered,depthCovered]
      simp only [List.map_cons,MatchDepth.body,run_bind,run,run_flatTraverse,evalMatch,matched]
      unfold matchCovered at headReady tailReady mergeReady
      by_cases eq : x=y
      · subst y
        simp [headReady,tailReady,mergeReady,merged,run_flatTraverse_reads,flatTraverse,run_bind,run_map,run,d]
      · simp [eq,headReady,tailReady,run_flatTraverse_reads,flatTraverse,run,d]

/-- A flat symbol call of width m needs at most m+2 levels to classify
another flat call, regardless of spellings, suffix mismatch, or bindings. -/
theorem flat_covered (xs ys : List String) :
    matchCovered (xs.length+2) (.atoms (.expression (xs.map .symbol)) (.expression (ys.map .symbol))) = true := by
  by_cases eq : xs.length = ys.length
  · simpa [matchCovered,depthCovered,MatchDepth.body,MatchDepth.rawAtoms,getMetaType,Atom.expressionType,run_map,run,eq]
      using symbols_covered xs ys [Bindings.empty]
  · simp [matchCovered,depthCovered,MatchDepth.body,MatchDepth.rawAtoms,getMetaType,Atom.expressionType,run_map,run,eq]

def q := unary "f" "a"
def p := unary "f" "b"
def eqn : Atom := .expression [.symbol "=",p,.symbol "out"]

theorem budget_control :
    scan (fun _ x => x) ⟨[eqn]⟩ q Bindings.empty 0 = none ∧
    scan (fun _ x => x) ⟨[]⟩ q Bindings.empty 0 = some [] ∧
    scan (fun _ x => x) ⟨[eqn]⟩ q Bindings.empty 8 = some [] := ⟨rfl,rfl,rfl⟩

end Mettapedia.Languages.MeTTa.HE.EquationPostingCoverage

