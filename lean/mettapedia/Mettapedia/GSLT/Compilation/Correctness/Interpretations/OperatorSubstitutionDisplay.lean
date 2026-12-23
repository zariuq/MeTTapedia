module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionSpines
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionLiterals

/-!
# Direct constructor displays

A constructor can overload its printed form to pack the displayed
arguments into a collection or to select a width-specific declaration.
For a direct display neither convention changes the selected head.
The condition is local to the heads used by the operands and image.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open SourceOperands (carrier)
open Substitution (liftBVars liftBVarsList_eq_map)
open CoreReduction (wrapBinders)

variable {T : Motion.Theory} {p q : Pattern} {flag : Bool}

/-- The declaration takes its displayed fields directly. -/
structure Direct (T : Motion.Theory) (label : String) : Prop where
  unpacked : carrier T label = none
  fixed : ∀ shape, constructor T.entry (IndCompiler.Contextual.Blocks.code label shape) = none

/-- Substitution nodes can occur in an authored image. The simplified
expression has none, including inside the bodies of binders. -/
inductive Display (T : Motion.Theory) (allowSubst : Bool) : Pattern → Prop where
  | index (i : Nat) : Display T allowSubst (.bvar i)
  | leaf (x : String) : Display T allowSubst (.fvar x)
  | head {op : String} {xs : List Pattern} (ordinary : op = Pattern.evalHead ∨ Direct T op)
      (each : ∀ x ∈ xs, Display T allowSubst x) : Display T allowSubst (.apply op xs)
  | bind {hint : Option String} {p : Pattern} (body : Display T allowSubst p) :
      Display T allowSubst (.lambda hint p)
  | block {count : Nat} {hints : List String} {p : Pattern} (body : Display T allowSubst p) :
      Display T allowSubst (.multiLambda count hints p)
  | replace {p q : Pattern} (enabled : allowSubst) (body : Display T allowSubst p)
      (arg : Display T allowSubst q) : Display T allowSubst (.subst p q)

theorem Display.wrap (d : Display T flag p) (count : Nat) :
    Display T flag (wrapBinders count p) := by
  induction count with
  | zero => exact d
  | succ k ih => exact .bind ih

theorem Display.shift (d : Display T flag p) (i n : Nat) : Display T flag (liftBVars i n p) := by
  induction d generalizing i with
  | index => simp only [liftBVars]; split <;> exact .index _
  | leaf => exact .leaf _
  | head ordinary _ ih =>
    rw [liftBVars,liftBVarsList_eq_map]
    refine .head ordinary ?_
    intro x h
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp h
    exact ih _ mem _
  | bind _ ih => exact .bind (ih _)
  | block _ ih => exact .block (ih _)
  | replace yes _ _ left right => exact .replace yes (left _) (right _)

private theorem displayLift {s : ContextSubstitution.Assignment}
    (h : ∀ i, Display T flag (s i)) (n i : Nat) : Display T flag (lift n s i) := by
  unfold lift
  split
  · exact .index _
  · exact (h _).shift _ _

theorem Display.substitution (d : Display T flag p) {s : ContextSubstitution.Assignment}
    (h : ∀ i, Display T flag (s i)) : Display T flag (substitute s p) := by
  induction d generalizing s with
  | index => exact h _
  | leaf => exact .leaf _
  | head ordinary _ ih =>
    rw [substitute,substituteList_eq_map]
    refine .head ordinary ?_
    intro x mem
    obtain ⟨y,inside,rfl⟩ := List.mem_map.mp mem
    exact ih _ inside h
  | bind _ ih => exact .bind (ih (displayLift h 1))
  | block _ ih => exact .block (ih (displayLift h _))
  | replace yes _ _ left right => exact .replace yes (left (displayLift h 1)) (right h)

theorem Display.instantiate (body : Display T flag p) (arg : Display T flag q) :
    Display T flag (Substitution.instantiateBVar q p) := by
  rw [← ContextSubstitution.substitute_single_eq_instantiateBVar]
  apply body.substitution
  intro i
  cases i with
  | zero => exact arg
  | succ => exact .index _

theorem Display.consume (fn : Display T flag p) (arg : Display T flag q) :
    Display T flag (OperatorSubstitution.consume p q) := by
  by_cases lam : ∃ h u, p = .lambda h u
  · obtain ⟨h,u,rfl⟩ := lam
    cases fn with
    | bind body => exact body.instantiate arg
  have pair : Display T flag (.apply Pattern.evalHead [p,q]) :=
    .head (.inl rfl) (by simp [fn,arg])
  cases p with
  | lambda hint body => exact (lam ⟨_,_,rfl⟩).elim
  | apply op xs =>
    rw [OperatorSubstitution.consume]
    split
    · cases fn with
      | head ok each => exact .head ok (List.forall_mem_append.mpr ⟨each,by simp [arg]⟩)
    · exact pair
  | _ => exact pair

private theorem displayConsumeAll {xs : List Pattern} (fn : Display T false p)
    (args : ∀ x ∈ xs, Display T false x) :
    Display T false (xs.foldl consume p) := by
  induction xs generalizing p with
  | nil => exact fn
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp args
    exact ih (fn.consume first) rest

theorem allSpines_map (xs : List Pattern) : allSpines xs = xs.map applySpines := by
  induction xs <;> simp_all [allSpines]

theorem Display.spines (d : Display T true p) : Display T false (applySpines p) := by
  induction d with
  | index => exact .index _
  | leaf => exact .leaf _
  | @head op xs ordinary _ ih =>
    have args : ∀ x ∈ allSpines xs, Display T false x := by
      rw [allSpines_map]
      intro x mem
      obtain ⟨a,yes,rfl⟩ := List.mem_map.mp mem
      exact ih a yes
    rw [applySpines]
    cases fields : allSpines xs with
    | nil => exact .head ordinary (by simp)
    | cons g rest =>
      rw [fields] at args
      dsimp only
      split
      · exact displayConsumeAll (List.forall_mem_cons.mp args).1 (List.forall_mem_cons.mp args).2
      · exact .head ordinary args
  | bind _ ih => exact .bind ih
  | block _ ih => exact .block ih
  | replace _ _ _ left right => exact left.instantiate right

theorem Display.built {op : Rule} {xs : List Pattern} (d : Display T true op.image)
    (arity : xs.length = op.arity) (actual : ∀ x ∈ xs, Display T true x) :
    Display T false (applySpines (build [op] op.symbol xs)) := by
  simp only [build,Control.OperatorTemplates.lookup,List.find?_cons,arity,beq_self_eq_true,
    Bool.and_true]
  apply Display.spines
  apply d.substitution
  intro i
  unfold Control.OperatorTemplates.slots
  cases found : xs[i]? with
  | none => exact .index _
  | some x => exact actual x (List.mem_of_getElem? found)

#print axioms Display.built

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
