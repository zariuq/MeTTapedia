module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes
public import Mettapedia.OSLF.MeTTaIL.NamedResolution

/-!
# Parameters with a value for each member

A test on a collection asks the same question about every member. A
parameter that stands only inside one test has a value for each member. A
parameter that also stands elsewhere has one value for all of them.

The telescope of the rule holds the values of the first kind in a vector,
one entry for each member. For a test inside a test it is a vector of
vectors.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.LocalReplies

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern TypeExpr)
open ParametricDecode (Goal Hypothesis)

mutual

/-- Combine a premise with the results for the premises inside it. The
recursion is structural, so the kernel can evaluate it. -/
def fold {R : Type} (f : Hypothesis TypeExpr → List R → R) : Hypothesis TypeExpr → R
  | .call c => f (.call c) []
  | .fresh x a ps => f (.fresh x a ps) (folds f ps)
  | .assuming c ps => f (.assuming c ps) (folds f ps)
  | .proving k bs ends a b => f (.proving k bs ends a b) []
  | .absent x t => f (.absent x t) []
  | .each xs x p => f (.each xs x p) [fold f p]
termination_by structural p => p

def folds {R : Type} (f : Hypothesis TypeExpr → List R → R) : List (Hypothesis TypeExpr) → List R
  | [] => []
  | p :: ps => fold f p :: folds f ps
termination_by structural ps => ps

end

/-! ### A collection in the scope of another test

A test on the members of a body opens the binders around the body as slots. The
collection of a test inside it is applied to some of these slots. Its name
carries their numbers, unless they are the first ones in order. -/

/-- The collection `x` at these slots. No source identifier has this spelling. -/
def atSlots (x : String) (slots : List Nat) : String :=
  if slots = List.range slots.length then x else
    String.ofList ('$' :: '$' :: '@' ::
      (slots.flatMap fun i => List.replicate i '|' ++ [',']) ++ ':' :: x.toList)

def readSlots (i : Nat) (slots : List Nat) : List Char → Option (String × List Nat)
  | '|' :: cs => readSlots (i+1) slots cs
  | ',' :: cs => readSlots 0 (slots ++ [i]) cs
  | ':' :: cs => some (String.ofList cs,slots)
  | _ => none

/-- The name of a collection and the slots that its name carries. -/
def slotsOf (x : String) : String × List Nat :=
  match x.toList with
  | '$' :: '$' :: '@' :: cs => (readSlots 0 [] cs).getD (x,[])
  | _ => (x,[])

theorem readSlots_replicate (i k : Nat) (slots : List Nat) (cs : List Char) :
    readSlots i slots (List.replicate k '|' ++ cs) = readSlots (i+k) slots cs := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,readSlots,ih]
    exact congrArg (readSlots · slots cs) (by omega)

theorem readSlots_written (x : String) (is slots : List Nat) :
    readSlots 0 slots ((is.flatMap fun i => List.replicate i '|' ++ [',']) ++ ':' :: x.toList) =
      some (x,slots ++ is) := by
  induction is generalizing slots with
  | nil => simp [readSlots]
  | cons i is ih =>
    rw [List.flatMap_cons,List.append_assoc,List.append_assoc,readSlots_replicate,Nat.zero_add,
      List.singleton_append,readSlots,ih,List.append_assoc,List.singleton_append]

/-- The name gives back the collection and its slots. -/
theorem slotsOf_atSlots {x : String} (source : slotsOf x = (x,[])) (slots : List Nat) :
    slotsOf (atSlots x slots) =
      (x,if slots = List.range slots.length then [] else slots) := by
  unfold atSlots
  split
  · exact source
  · unfold slotsOf
    simp only [String.toList_ofList,List.cons_append,readSlots_written,List.nil_append,
      Option.getD_some]

/-! ### The names in a premise -/

/-- The names that stand free in a pattern. A binder hides its own name. -/
def free (t : Pattern) : List String := (CoreReduction.bindNames [] t).freeFvarNames

def names : Hypothesis TypeExpr → List String := fold fun p inner =>
  match p with
  | .call c => c.args.flatMap free
  | .fresh x _ _ => inner.flatten.filter (· != x)
  | .assuming c _ => c.args.flatMap free ++ inner.flatten
  | .proving _ _ _ a b => free a ++ free b
  | .absent x t => x :: free t
  | .each xs x _ => (slotsOf xs).1 :: inner.flatten.filter (· != x)

/-- The parameters of the body of a test. The collection and the member are
not among them. -/
def inside (xs x : String) (p : Hypothesis TypeExpr) : List String :=
  ((names p).filter fun y => y != (slotsOf xs).1 && y != x).eraseDups

mutual

/-- The number of tests around all places of `y` in a premise. -/
def depth (y : String) : Hypothesis TypeExpr → Nat
  | .each xs x p => if (inside xs x p).contains y then depth y p + 1 else 0
  | .fresh _ _ ps => depths y ps
  | .assuming c ps => if (c.args.flatMap free).contains y then 0 else depths y ps
  | _ => 0
termination_by structural p => p

/-- A name in two premises has the same value in both. -/
def depths (y : String) : List (Hypothesis TypeExpr) → Nat
  | [] => 0
  | p :: ps =>
    if !(names p).contains y then depths y ps
    else if ps.any fun q => (names q).contains y then 0
    else depth y p
termination_by structural ps => ps

end

/-- The number of tests with a value of `y` for each of their members. A
name in the conclusion has one value. -/
def level (goal : Goal) (ps : List (Hypothesis TypeExpr)) (y : String) : Nat :=
  let shown := match goal with
    | .judgment c => c.args.flatMap free
    | .rewriting a b | .equation a b => free a ++ free b
  if shown.contains y then 0 else depths y ps

/-- One vector for each test around the parameter. -/
def vectors : Nat → InductiveSyntax.Term → InductiveSyntax.Term
  | 0,a => a
  | n+1,a => .app (.name (JudgmentTelescopes.collTypeName .vec)) (vectors n a)

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.LocalReplies
