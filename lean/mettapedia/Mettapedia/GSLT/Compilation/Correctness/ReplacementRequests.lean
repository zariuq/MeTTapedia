module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementLookup
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementFields

/-!
# Request instantiation through reordered fields

The operands may contain binders, explicit substitutions, or collection
remainders. The assignment is shared between fields. Its order can
change, but each used binding keeps its capture depth. Both the actual
answer and the inability to move a captured value out of scope commute
with the interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term application args)

theorem asFields (p : Pattern) (bs : Bindings) (d : Nat) (xs : List Pattern) :
    applyBindingsMovedList? p bs d xs = xs.mapM (applyBindingsMoved? p bs d) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [applyBindingsMovedList?,List.mapM_cons,ih]
    cases applyBindingsMoved? p bs d x <;> cases xs.mapM (applyBindingsMoved? p bs d) <;> rfl

namespace Assignment

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {bs cs : Bindings} (h : Assignment r.action bs cs)
  {u v : Pattern} (place : ∀ x ∈ bs.map Prod.fst, captureDepth x 0 u = captureDepth x 0 v)

include named h place

private theorem remainder (d : Nat) (k : CollType) (tail : Option String) :
    restSpliceMoved? v cs d k tail =
      (restSpliceMoved? u bs d k tail).map fun p => (p.1.map (term r.action),p.2) := by
  cases tail with
  | none => rfl
  | some x =>
    rw [restSpliceMoved?,restSpliceMoved?,h.entry]
    cases found : bs.find? (·.1 == x) with
    | none => rfl
    | some pair =>
      have key := place x (List.mem_map.mpr ⟨pair,List.mem_of_find?_eq_some found,
        beq_iff_eq.mp (List.find?_some (p := fun z : String × Pattern => z.1 == x) found)⟩)
      obtain ⟨a,t⟩ := pair
      cases t with
      | apply c xs =>
        simp only [Option.map_some,r.acts named]
        rfl
      | collection z xs rest =>
        cases rest with
        | some => rfl
        | none =>
          simp only [Option.map_some,term,args,key]
          split
          · cases level : captureDepth x 0 v with
            | none => rfl
            | some c =>
              have same := reorder.underMap xs (term r.action) (term r.action)
                (moveBVars c d) (moveBVars c d) (fun y _ => r.movement named _ _ y)
              dsimp only
              rw [same]
              simp only [Option.map_map]
              rfl
          · rfl
      | _ => rfl

theorem moved (d : Nat) (p : Pattern) :
    applyBindingsMoved? v cs d (term r.action p) =
      (applyBindingsMoved? u bs d p).map (term r.action) := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar => rfl
  | hfvar x =>
    rw [term,applyBindingsMoved?,applyBindingsMoved?,h.entry]
    cases found : bs.find? (·.1 == x) with
    | none => rfl
    | some pair =>
      have key := place x (List.mem_map.mpr ⟨pair,List.mem_of_find?_eq_some found,
        beq_iff_eq.mp (List.find?_some (p := fun z : String × Pattern => z.1 == x) found)⟩)
      simp only [Option.map_some,key]
      cases captureDepth x 0 v with
      | none => rfl
      | some => exact r.movement named _ _ _
  | happly op xs ih =>
    rw [r.acts named,applyBindingsMoved?,applyBindingsMoved?,asFields,asFields]
    have order : (indices old new op xs.length).Perm (List.range (xs.map (term r.action)).length) :=
      by rw [List.length_map]; exact positions named _ _
    have reads := reorder.underMap xs (term r.action) (term r.action)
      (applyBindingsMoved? u bs d) (applyBindingsMoved? v cs d) (fun x mem => ih x mem d)
    rw [reorder.read _ _ _ order,reads]
    cases answer : xs.mapM (applyBindingsMoved? u bs d) with
    | none => rfl
    | some actual =>
      have length := (List.mapM_eq_some_iff_forall₂.mp answer).length_eq
      simp only [Option.map_some,r.acts named,length]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [term,applyBindingsMoved?,ih,Option.map_map,Function.comp_def]
  | hsubst a b left right =>
    rw [term,applyBindingsMoved?,applyBindingsMoved?,right,left]
    cases applyBindingsMoved? u bs d b <;> cases applyBindingsMoved? u bs (d+1) a <;>
      simp [application]
  | hcollection k xs tail ih =>
    rw [term,args,applyBindingsMoved?,applyBindingsMoved?,asFields,asFields]
    have reads := reorder.underMap xs (term r.action) (term r.action)
      (applyBindingsMoved? u bs d) (applyBindingsMoved? v cs d) (fun x mem => ih x mem d)
    rw [reads,remainder r named h place]
    cases xs.mapM (applyBindingsMoved? u bs d) <;> cases restSpliceMoved? u bs d k tail <;>
      simp [term]

#print axioms moved

end Assignment
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
