module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionMap
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawApplications
public import Mettapedia.GSLT.LanguageDef.ScopedMatchingMaps

/-!
# Reading scoped formation terms commutes with symbol transport
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Judgments (Declaration Inference Call Blocks)

namespace Transport

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern mapTypeExpr mapTypeContext)

open Judgments.Meaning (Assign)
open Mettapedia.GSLT.LanguageDef.ScopedMatchingMaps (mapPattern_substitute)
open Mettapedia.GSLT.LanguageDef.StructuralRenamingSemantics (mapPattern_instantiateBVar)
open CoreReduction (bindNames)
open IncomingNames (abstractOver applyTo)
open Patterns (term terms ren build)

variable (s t : LanguageDefSymbolMap)

def assignment (a : Assign Pattern) : Assign Pattern :=
  fun x => (a x).map (Prod.map id (mapPattern s))

theorem assignment_id (a : Assign Pattern) : assignment .id a = a := by
  funext x
  cases h : a x <;> simp [assignment,h,Prod.map]

theorem assignment_comp (a : Assign Pattern) :
    assignment (s.comp t) a = assignment t (assignment s a) := by
  funext x
  cases h : a x <;> simp [assignment,h,Prod.map]

theorem rename (f : Nat → Nat) (x : Pattern) :
    mapPattern s (ren f x) = ren f (mapPattern s x) := mapPattern_substitute s x _

theorem abstracted (k : Nat) (p : Pattern) :
    mapPattern s (abstractOver k p) = abstractOver k (mapPattern s p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [abstractOver,mapPattern,ih]

theorem opened (p : Pattern) (xs : List Pattern) :
    applyTo (mapPattern s p) (xs.map (mapPattern s)) = (applyTo p xs).map (mapPattern s) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases p <;> try rfl
    rw [mapPattern,List.map_cons,applyTo,applyTo,← mapPattern_instantiateBVar,ih]

theorem lexical (scope : List (Option String)) (p : Pattern) :
    bindNames scope (mapPattern s p) = mapPattern s (bindNames scope p) := by
  induction p using Pattern.inductionOn generalizing scope with
  | hbvar => rfl
  | hfvar x =>
    simp only [mapPattern,bindNames]
    split <;> rfl
  | happly op xs ih =>
    simp only [mapPattern,bindNames,LanguageDef.mapPatternList_eq_map,
      CoreReduction.bindNamesList_eq_map,List.map_map]
    exact congrArg (Pattern.apply _) (List.map_congr_left fun p hp => ih p hp scope)
  | hcollection k xs tail ih =>
    simp only [mapPattern,bindNames,LanguageDef.mapPatternList_eq_map,
      CoreReduction.bindNamesList_eq_map,List.map_map]
    exact congrArg (fun ys => Pattern.collection k ys tail)
      (List.map_congr_left fun p hp => ih p hp scope)
  | hlambda _ _ ih => simp only [mapPattern,bindNames,ih]
  | hmultiLambda _ _ _ ih => simp only [mapPattern,bindNames,CoreReduction.opened,ih]
  | hsubst _ _ ih ir => simp only [mapPattern,bindNames,ih,ir]

theorem construct (ok : Operations s) (op : String) (ps : List Pattern) :
    build (s.constructor op) (ps.map (mapPattern s)) =
      (build op ps).map (mapPattern s) := by
  have roles := ok op
  unfold build
  simp only [roles.1,roles.2.1,roles.2.2]
  split
  · cases ps with
    | nil => rfl
    | cons p ps => exact opened s p ps
  · split
    · rfl
    · simp [mapPattern]

mutual
theorem term_image (ok : Operations s) (a : Assign Pattern) (d : Nat) (p : Pattern) :
    term d (assignment s a) (mapPattern s p) = (term d a p).map (mapPattern s) := by
  cases p with
  | bvar i => by_cases h : i < d <;> simp [term,mapPattern,h]
  | fvar x =>
    simp only [term,mapPattern,Patterns.use,assignment]
    cases a x <;> simp [rename,abstracted]
  | apply op xs =>
    rw [mapPattern,LanguageDef.mapPatternList_eq_map,term,term,terms_image ok a d xs]
    cases terms d a xs with
    | none => rfl
    | some ys => exact construct s ok op ys
  | lambda x b =>
    rw [mapPattern,term,term,term_image ok a (1+d) b]
    cases term (1+d) a b <;> rfl
  | multiLambda k ns b =>
    rw [mapPattern,term,term,term_image ok a (k+d) b]
    cases term (k+d) a b <;> simp [abstracted]
  | subst b v =>
    rw [mapPattern,term,term,term_image ok a (1+d) b,term_image ok a d v]
    cases term (1+d) a b <;> cases term d a v <;> simp [mapPattern_instantiateBVar]
  | collection k xs tail =>
    cases tail with
    | none =>
      rw [mapPattern,LanguageDef.mapPatternList_eq_map,term,term,terms_image ok a d xs]
      cases terms d a xs <;> simp [mapPattern]
    | some => rfl
termination_by sizeOf p

theorem terms_image (ok : Operations s) (a : Assign Pattern) (d : Nat) (ps : List Pattern) :
    terms d (assignment s a) (ps.map (mapPattern s)) =
      (terms d a ps).map (List.map (mapPattern s)) := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    rw [List.map_cons,terms,terms,term_image ok a d p,terms_image ok a d ps]
    cases term d a p <;> cases terms d a ps <;> rfl
termination_by sizeOf ps
end

theorem read (ok : Operations s) (A : TypeExpr) (scope : List String) (a : Assign Pattern)
    (p : Pattern) :
    Patterns.read (mapTypeExpr s A) scope (assignment s a) (mapPattern s p) =
      (Patterns.read A scope a p).map (mapPattern s) := by
  unfold Patterns.read
  rw [lexical,term_image s ok]

#print axioms assignment_comp
#print axioms lexical
#print axioms read

end Transport

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
