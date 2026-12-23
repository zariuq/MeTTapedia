module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OpenSearch

/-!
# Finite images of a rule with no written route

The receiving declarations propose intermediate terms. Every segment
has its own derivation in the same telescope. Equations can be used in
both directions. A proper action requires a nonempty route, with the
original endpoint type at each intermediate position.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual (Program)

variable {m : Nat} {B : Program} {Δ : Context m}
    {inputs : List (Goal B.root.judgments m)}

inductive Expansion (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) :
    Endpoint m → Endpoint m → Prop where
  | one {x y : Endpoint m} (step : RuleTree B Δ inputs (.step x y)) : Expansion B Δ inputs x y
  | more {x y z : Endpoint m} (step : RuleTree B Δ inputs (.step x y))
      (first : x.type = y.type) (last : x.type = z.type) (tail : Expansion B Δ inputs y z) :
      Expansion B Δ inputs x z

theorem Expansion.append {x y z : Endpoint m} (d : Expansion B Δ inputs y z)
    (earlier : RulePath B Δ inputs x y) : RulePath B Δ inputs x z := by
  induction d with
  | one step => exact .step earlier step
  | more step _ _ _ ih => exact ih (.step earlier step)

namespace OpenSearch

/-- Only use a proposed intermediate term if the first segment closes.
Do not revisit the same question down a branch. A final step may return
to the start, even in a one-state system. -/
def walk {α : Type} [DecidableEq α] (edge : α → α → Bool)
    (via : α → α → Bool) (interior : List α) (target : α) : Nat → List α → α → Bool
  | 0,_,x => edge x target
  | k+1,seen,x => edge x target || interior.any fun y =>
    via x y && decide (y ∉ x :: seen) && edge x y && walk edge via interior target k (x :: seen) y

theorem walk_induction {α : Type} [DecidableEq α] {edge via : α → α → Bool}
    {interior : List α} {x target : α} {k : Nat} {seen : List α} {P : α → Prop}
    (hit : walk edge via interior target k seen x)
    (last : ∀ a, edge a target → P a)
    (more : ∀ a b, via a b → edge a b → P b → P a) : P x := by
  induction k generalizing seen x with
  | zero => exact last x hit
  | succ k ih =>
    rw [walk,Bool.or_eq_true] at hit
    rcases hit with direct | step
    · exact last x direct
    obtain ⟨y,_,used⟩ := List.any_eq_true.mp step
    simp only [Bool.and_eq_true] at used
    exact more x y used.1.1.1 used.1.2 (ih used.2)

/-- There is no assumption that the first assignment guessed for a rule
is sufficient. The available endpoints grow with the ordinary search. -/
def conclusions (B : Program) (inputs : List (Goal B.root.judgments m)) (k : Nat) :=
  inputs ++ (choices B m k).map fun u => (B.root.atIndex u.1).conclusion.atSub u.2

def stepRoute (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m))
    (k : Nat) (x y : Endpoint m) : Bool :=
  let interior := (conclusions B inputs k).filterMap fun
    | .step _ z => some z
    | _ => none
  walk (fun u v => search B Δ inputs k (.step u v))
    (fun u v => decide (u.type = v.type ∧ u.type = y.type)) interior.eraseDups y k [] x

theorem stepRoute_sound {k : Nat} {x y : Endpoint m} (ok : stepRoute B Δ inputs k x y) :
    Expansion B Δ inputs x y := by
  refine walk_induction (P := fun u => Expansion B Δ inputs u y) ok
    (fun _ last => .one (tree (sound last))) ?_
  intro u v types first rest
  obtain ⟨l,r⟩ := of_decide_eq_true types
  exact .more (tree (sound first)) l r rest

def law (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m))
    (k : Nat) (a x y : Term m) : Bool :=
  search B Δ inputs k (.equation a x y) || search B Δ inputs k (.equation a y x) ||
    (decide (x = y) &&
      (resolveChecks B.root.entry ((Goal.equation a x x : Goal B.root.judgments m).requirements Δ) k).isSome)

theorem law_sound {k : Nat} {a x y : Term m} (hit : law B Δ inputs k a x y) :
    RuleTree B Δ inputs (.equation a x y) := by
  simp only [law,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with (direct | reverse) | ⟨rfl,typed⟩
  · exact tree (sound direct)
  · exact .reverse (tree (sound reverse))
  · obtain ⟨e,found⟩ := Option.isSome_iff_exists.mp typed
    exact .identical _ _ ((replay_iff ..).mp ⟨e,resolves _ _ found⟩)

def conversion (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m))
    (k : Nat) (a x y : Term m) : Bool :=
  let ends := (conclusions B inputs k).flatMap fun
    | .equation t u v => if t = a then [u,v] else []
    | _ => []
  walk (law B Δ inputs k a) (fun _ _ => true) ends.eraseDups y k [] x

theorem conversion_sound {k : Nat} {a x y : Term m} (ok : conversion B Δ inputs k a x y) :
    RuleTree B Δ inputs (.equation a x y) :=
  walk_induction (P := fun u => RuleTree B Δ inputs (.equation a u y)) ok
    (fun _ h => law_sound h) (fun _ _ _ h tail => .compose (law_sound h) tail)

def inferred (B : Program) (Δ : Context m) (inputs : List (Goal B.root.judgments m)) (k : Nat) :
    Goal B.root.judgments m → Bool
  | .step x y => stepRoute B Δ inputs k x y
  | .equation a x y => conversion B Δ inputs k a x y
  | q => search B Δ inputs k q

theorem inferred_sound {k : Nat} {g : Goal B.root.judgments m} (ok : inferred B Δ inputs k g) :
    RuleTree B Δ inputs g ∨ ∃ x y, g = .step x y ∧ Expansion B Δ inputs x y := by
  cases g with
  | step x y => exact .inr ⟨_,_,rfl,stepRoute_sound ok⟩
  | equation => exact .inl (conversion_sound ok)
  | _ => exact .inl (tree (sound ok))

#print axioms inferred_sound

end OpenSearch
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
