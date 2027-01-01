module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedFamilies
public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchRoutes
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The installed batch declarations as a family of rewrite rules

Read the required ordinals from both installations once. The common
representation below relates each rule to its parameters without
unfolding the module parser in the induction on a collection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Family (Pair Series Whole)
open Substitution (liftBVars liftBVars_zero)

abbrev Leg := Option Phase

def rel : Leg → String
  | none => "marked"
  | some _ => "approved"

def beginEach (leg : Leg) (xs : Pattern) : Pattern :=
  match leg with
  | none => .apply "Sweep" [xs]
  | some .back => .apply "Pending" [xs]
  | _ => .apply "Inspect" [a,xs]

def endEach (leg : Leg) (xs : Pattern) : Pattern :=
  match leg with
  | none => .apply "Finished" [xs]
  | some .front => .apply "Pending" [xs]
  | _ => .apply "Good" [xs]

def beginLeaf (leg : Leg) (x : Pattern) : Pattern :=
  match leg with
  | none => .apply "Step" [x]
  | some .back => .apply "Middle" [x]
  | _ => .apply "Pair" [x,x]

def endLeaf (leg : Leg) (x : Pattern) : Pattern :=
  match leg with
  | none => .apply "Return" [x]
  | some .front => .apply "Middle" [x]
  | _ => .apply "Result" [x]

def ask (leg : Leg) (x : String) := Premise.relationQuery (rel leg) [.fvar x]
def move (leg : Leg) := Premise.congruence (beginLeaf leg (.fvar "x")) (endLeaf leg (.fvar "x"))

def outer (leg : Leg) := match leg with
  | none => "Each"
  | some .direct => "Every"
  | some .front => "Front"
  | some .back => "Back"

def inner (leg : Leg) := match leg with
  | none => "Leaf"
  | some .direct => "PairLeaf"
  | some .front => "First"
  | some .back => "Last"

def rule (leg : Leg) : RewriteRule :=
  ⟨outer leg,[("xs",.collection .vec (.base "T"))],
    [.forAll "xs" "x" (ask leg "x"),.forAll "xs" "x" (.forAll "xs" "y" (ask leg "y")),
      .forAll "xs" "x" (move leg)],beginEach leg (.fvar "xs"),endEach leg (.fvar "xs"),none⟩

def stepRule (leg : Leg) : RewriteRule :=
  ⟨inner leg,[("x",.base "T")],[],beginLeaf leg (.fvar "x"),endLeaf leg (.fvar "x"),none⟩

def body : BindingField.Schema := ⟨"Body","Box",[("S",.base "T"),("U",.base "T")],0⟩

def selected (l k : LanguageDef.Source) := [l.rewrites[0]?,l.rewrites[2]?,l.rewrites[3]?,
  k.rewrites[0]?,k.rewrites[2]?,k.rewrites[3]?,k.rewrites[4]?,k.rewrites[5]?,
  k.rewrites[6]?,k.rewrites[7]?]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed_rules :
    selected input.definition output.definition =
      [some body.written,some (stepRule none),some (rule none),some body.written,
       some (rule (some .direct)),some (stepRule (some .direct)),
       some (rule (some .front)),some (stepRule (some .front)),
       some (rule (some .back)),some (stepRule (some .back))] := by
  apply Option.some.inj
  rw [← pair_eq selected]
  kernel_reflexivity

theorem source_rules :
    input.definition.rewrites[0]? = some body.written ∧
    input.definition.rewrites[2]? = some (stepRule none) ∧
    input.definition.rewrites[3]? = some (rule none) := by
  have eq := installed_rules
  simp only [selected,List.cons.injEq] at eq
  exact ⟨eq.1,eq.2.1,eq.2.2.1⟩

theorem target_rules (leg : Phase) :
    output.definition.rewrites[(image leg).plan.site 0]? = some body.written ∧
    output.definition.rewrites[(image leg).plan.site 2]? = some (stepRule (some leg)) ∧
    output.definition.rewrites[(image leg).plan.site 3]? = some (rule (some leg)) := by
  have eq := installed_rules
  simp only [selected,List.cons.injEq] at eq
  obtain ⟨_,_,_,box,direct,leaf,front,first,back,last,_⟩ := eq
  cases leg
  · exact ⟨box,leaf,direct⟩
  · exact ⟨box,first,front⟩
  · exact ⟨box,last,back⟩

#print axioms installed_rules
#print axioms source_rules
#print axioms target_rules

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch.Uniform
