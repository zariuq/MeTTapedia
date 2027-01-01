module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementExecution
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementLaws
public import Mettapedia.GSLT.Compilation.Correctness.OperatorCongruence

/-!
# Transport of a conditional equation instance

Both orientations use the same call machinery as a rewrite. A source
instance provides the actual matching assignment and the ordered proof
of each condition. The target computes its own bindings in field order
and replays the transported calls against the preceding equation level.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Program

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match Engine
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} {r : Image old new} {l k : Syntax.LanguageDef.Source}
  (g : Program r l k) {env other : RelationEnv} (provider : Supplies r.action env other)
  {T U : Setoid Pattern} (le : Preserves r.action T U)

open EquationClosure (Theory Instance Edge level)
open ScopedEquationExecution (Orientation orientedRule)

def eligible (e : Equation) :=
  accepts (orientedRule e .forward) && accepts (orientedRule e .reverse)

def equation (r : Image old new) (e : Equation) : Equation :=
  let t := r.clause (ReplacementOccurrences.asRule e)
  .mk t.name t.typeContext t.premises t.left t.right t.bindings

theorem form {e : Equation} (ok : eligible e) (dir : Orientation) :
    accepts (orientedRule e dir) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases dir <;> assumption

theorem oriented (r : Image old new) {e : Equation} (ok : eligible e) (dir : Orientation) :
    orientedRule (equation r e) dir = r.clause (orientedRule e dir) := by
  have empty : e.bindings = none := (shape (form ok .forward)).1
  cases dir <;>
    simp [equation,ReplacementOccurrences.asRule,Image.clause,orientedRule,empty]

theorem plainEquation (r : Image old new) {e : Equation} (ok : eligible e) :
    (equation r e).bindings = none := by
  exact clause_bindings r (form ok .forward)

theorem instance_iff {e : Equation} {d : Orientation} (empty : e.bindings = none) (n : Nat)
    {x y : Pattern} :
    Instance .schematic env l T e d n x y ↔
      let q := orientedRule e d
      ∃ first ∈ Inputs.schematic.matchLeft q x, ∃ ds last,
        Inputs.PremisesValid .schematic env l (Inputs.schematic.start q) first q.premises ds last
          (.equational T) ∧ ruleReduct? q last .schematic = some y := by
  have a : (orientedRule e d).bindings = none := by cases d <;> simp [orientedRule,empty]
  have no : dependencySites (orientedRule e d) = [] := by simp [dependencySites,a]
  simp only [Instance,LanguageDef.EquationSemantics.readsRaw_of_none empty,ite_true,EquationClosure.usable,true_and,
    Inputs.matchLeft,Inputs.equality,Inputs.leftValue,a,EquationClosure.ordinary,
    ruleReduct?,Inputs.sites,no,EquationClosure.instantiate]

theorem order {e : Equation} (empty : e.bindings = none) (xs : DeclarationOrder.Context)
    {dir : Orientation} {n : Nat} {x y : Pattern}
    (seen : Instance .schematic env l T e dir n x y) :
    Instance .schematic env l T (DeclarationOrder.atLaw e xs) dir n x y := by
  apply (instance_iff (e := DeclarationOrder.atLaw e xs) empty n).mpr
  have shifted : orientedRule (DeclarationOrder.atLaw e xs) dir =
      DeclarationOrder.atRule (orientedRule e dir) xs := by cases dir <;> rfl
  have no : (orientedRule e dir).bindings = none := by cases dir <;> simp [orientedRule,empty]
  simp only [shifted,DeclarationOrder.left no,DeclarationOrder.incoming no,DeclarationOrder.right no]
  exact (instance_iff empty n).mp seen

include g provider le in
theorem enabled {e : Equation} {dir : Orientation} (good : eligible e) {n : Nat} {x y : Pattern}
    (seen : Instance .schematic env l T e dir n x y) :
    Instance .schematic other k U (equation r e) dir n (term r.action x) (term r.action y) := by
  have shapeAt := form good dir
  have no : e.bindings = none := (shape (form good .forward)).1
  obtain ⟨bs,hit,ds,result,valid,out⟩ := (instance_iff no n).mp seen
  obtain ⟨cs,input,a⟩ := head r g.named shapeAt hit
  rw [initial (shape shapeAt).1] at valid
  obtain ⟨es,actual,_,done,after⟩ :=
    g.ports provider le (frames r g.named shapeAt) a _ (shape shapeAt).2.2 _ valid
  apply (instance_iff (plainEquation r good) n).mpr
  rw [oriented r good]
  refine ⟨cs,input,es,actual,?_,finish r g.named shapeAt done out⟩
  rw [initial (clause_bindings r shapeAt)]
  exact after

#print axioms enabled

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Program
