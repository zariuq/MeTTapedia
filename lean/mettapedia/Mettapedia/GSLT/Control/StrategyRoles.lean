module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StrategySyntax
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-!
# Resolving a strategy name at a particular use

A single theory can have both an evaluator and a search plan named
"Answers". A comparison word names a rewrite. A constructor field with
the spelling "earlier" remains an ordinary field. Resolution precedes
the scope and admission checks of the respective interpreters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyRoles

open Mettapedia.OSLF.MeTTaIL.Syntax
open AuthoredEvaluation.Named LanguageDef.ModuleSource

inductive Role where
  | evaluation | comparison | search
  deriving DecidableEq, BEq, Repr

def orientation (grammar : LanguageDef.Source)
    (row : String × List (LocalStrategy.Item String String)) : Option String := do
  let (key,[.field order none]) := row | none
  guard (!grammar.terms.any (·.label == key))
  guard (grammar.rewrites.any (·.name == key))
  guard (order == "earlier" || order == "later")
  return order

def classify (grammar : LanguageDef.Source) (b : StrategyBlock) : Role :=
  match b.directives with
  | .questions _ => .search
  | .words .normalForm (x::xs) none =>
    match orientation grammar x with
    | some order =>
      if xs.all (fun r => orientation grammar r == some order) then .comparison else .evaluation
    | none => .evaluation
  | _ => .evaluation

def forRole (grammar : LanguageDef.Source) (role : Role) (bs : List StrategyBlock) :=
  bs.filter fun b => decide (classify grammar b = role)

def select (grammar : LanguageDef.Source) (role : Role) (bs : List StrategyBlock) (target key : String) :=
  selectStrategy (forRole grammar role bs) target key

variable (l : LanguageDef.Source) (r : Role) (bs : List StrategyBlock)

theorem chosen_iff (target key : String) (b : StrategyBlock) :
    select l r bs target key = .ok b ↔
      bs.filter (fun x => (x.target == target && x.label == key) && decide (classify l x = r)) = [b] := by
  unfold select selectStrategy matching forRole
  rw [List.filter_filter]
  generalize bs.filter _ = result
  rcases result with _ | ⟨x, _ | ⟨y,ys⟩⟩ <;> simp

theorem append_other (others : List StrategyBlock)
    (different : ∀ b ∈ others, classify l b ≠ r) :
    forRole l r (bs ++ others) = forRole l r bs := by
  have none : others.filter (fun b => decide (classify l b = r)) = [] := by
    exact List.filter_eq_nil_iff.mpr (fun x h => by simp [different x h])
  simp only [forRole,List.filter_append,none,List.append_nil]

theorem search_iff (b : StrategyBlock) :
    classify l b = .search ↔ ∃ p, b.directives = .questions p := by
  unfold classify
  cases b.directives with
  | questions p => simp
  | words finish rows fallback =>
    cases finish <;> cases rows <;> cases fallback <;> simp
    split
    · split <;> decide
    · decide
  | _ => simp

/-- Only the search reading can expose the declarations of a query. -/
def plan (grammar : LanguageDef.Source) (blocks : List StrategyBlock) (target key : String) :
    Except StrategyError QuestionPlan := do
  let b ← select grammar .search blocks target key
  let .questions p := b.directives | .error (.missing target key)
  return p

theorem plan_iff (target key : String) (p : QuestionPlan) :
    plan l bs target key = .ok p ↔
      ∃ b, select l .search bs target key = .ok b ∧ b.directives = .questions p := by
  cases h : select l .search bs target key with
  | error why => simp [plan,h,bind,Except.bind]
  | ok b =>
    cases e : b.directives <;>
      simp [plan,h,e,bind,Except.bind,pure,Except.pure]


/-- Rewrites may have different right sides without changing the use
of a declaration. For classification only the two namespaces matter. -/
theorem classify_names (l' : LanguageDef.Source)
    (terms : l'.terms.map (·.label) = l.terms.map (·.label))
    (rules : l'.rewrites.map (·.name) = l.rewrites.map (·.name))
    (b : StrategyBlock) : classify l' b = classify l b := by
  have knownTerm (key : String) : l'.terms.any (·.label == key) = l.terms.any (·.label == key) := by
    simpa [List.any_map,Function.comp_def] using
      congrArg (fun names => names.any (· == key)) terms
  have knownRule (key : String) : l'.rewrites.any (·.name == key) = l.rewrites.any (·.name == key) := by
    simpa [List.any_map,Function.comp_def] using
      congrArg (fun names => names.any (· == key)) rules
  have order : orientation l' = orientation l := by
    funext row
    simp only [orientation,knownTerm,knownRule]
  simp only [classify,order]

theorem rename (f : String → String) {l' : LanguageDef.Source}
    (roles : ∀ b ∈ bs, classify l' b = classify l b) :
    forRole l' r (bs.map (StrategyBlock.renameTheory f)) =
      (forRole l r bs).map (StrategyBlock.renameTheory f) := by
  have named (b : StrategyBlock) : classify l' (b.renameTheory f) = classify l' b := by cases b <;> rfl
  induction bs with
  | nil => rfl
  | cons b tail ih =>
    have onTail := ih (fun x mem => roles x (List.mem_cons_of_mem _ mem))
    unfold forRole at *
    simp only [List.map_cons,List.filter_cons,named,roles b List.mem_cons_self,onTail]
    split <;> rfl

end Mettapedia.GSLT.Control.StrategyRoles
