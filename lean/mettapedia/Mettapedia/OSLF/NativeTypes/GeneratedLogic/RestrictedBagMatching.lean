module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagInstances
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagAtoms

/-!
# Nonlinear joins over the rigid name sort

An input part is linear, but different parts may demand the same
name. The test applies at arbitrary argument positions. For example a
returned loan can be the first argument of one constructor and the
second argument of another. Other captures can contain abstractions
with arbitrary display names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match MatchSpec ReferenceStep
open ReferenceStep.RigidArguments (Same Safe unmarked rigid)
open ScopedBags.Frames (bag)

structure Row (language : LanguageDef.Source) (b : Block) (carrier : GrammarRule)
    (r : RewriteRule) (inputs outputs : List Pattern) (rest : String) : Prop extends
    ScopedBags.Reaction language carrier b.unit b.restrict r inputs outputs rest where
  category : carrier.category = b.proc
  inputsSorted : Terms language b r true 0 inputs
  outputsSorted : Terms language b r false 0 outputs
  stamped : declares r rest = some (.collection .hashBag (.base b.proc))
  root : captures r rest = some 0
  notTested : relevant r rest = false
  linear : ∀ p ∈ inputs, p.freeFvarNames.Nodup
  unique : (unmarked (relevant r) (Pattern.freeFvarNamesList inputs ++ [rest])).Nodup

def action (language : LanguageDef.Source) (b : Block) (carrier : GrammarRule) (r : RewriteRule) : Bool :=
  match r.left,r.right with
  | .collection .hashBag ins (some rest),.collection .hashBag outs _ =>
    ScopedBags.action language carrier b.unit b.restrict r && carrier.category == b.proc &&
    terms language b r true 0 ins && terms language b r false 0 outs &&
    declares r rest == some (.collection .hashBag (.base b.proc)) && captures r rest == some 0 &&
    !relevant r rest && ins.all (fun p => decide p.freeFvarNames.Nodup) &&
    decide (unmarked (relevant r) (Pattern.freeFvarNamesList ins ++ [rest])).Nodup
  | _,_ => false

variable {language : LanguageDef.Source} {b : Block} {r : RewriteRule} {carrier : GrammarRule}
    {free : FreeTypeContext} {bound : List TypeExpr} {p t : Pattern}
    {ps ts : List Pattern} {rest : String} {inputs outputs : List Pattern}

theorem checked (ok : action language b carrier r) :
    ∃ ins outs rest, Row language b carrier r ins outs rest := by
  unfold action at ok
  split at ok
  · rename_i ins name outs tail left right
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨base,cat⟩,lhs⟩,rhs⟩,stamp⟩,root⟩,no⟩,lin⟩,unique⟩ := ok
    obtain ⟨ps,qs,x,row⟩ := ScopedBags.action_checked base
    cases row.left.symm.trans left
    cases row.right.symm.trans right
    exact ⟨_,_,_,row,cat,checked_terms lhs,checked_terms rhs,stamp,root,no,lin,unique⟩
  · contradiction

theorem Row.atomic (row : Row language b carrier r inputs outputs rest) :
    ∀ p ∈ inputs, Atom language b p := by
  simpa only [Atom,← row.category] using row.heads

private theorem safe (t : Pattern) : Safe (fun _ => false) t := by
  induction t using Pattern.inductionOn with
  | hbvar _ | hfvar _ => trivial
  | happly _ _ ih => exact ⟨by simp [RigidArguments.First],RigidArguments.each_iff.mpr ih⟩
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih
  | hsubst _ _ ij ik => exact ⟨ij,ik⟩
  | hcollection _ _ _ ih => exact RigidArguments.each_iff.mpr ih

variable [laws : BlockLanguage language b]
include laws

theorem single_input (rigidNames : rigid language [b.name])
    (input : Shape language b r true 0 (.base b.proc) p) (linear : p.freeFvarNames.Nodup)
    (typed : HasType language free bound t (.base b.proc)) (obj : isObjectPattern t)
    (path : List ℕ) :
    Same (fun _ => false) (relevant r) p.freeFvarNames
      (matchPatternReading Frame.agrees identityReading path 0 p t)
      (matchPatternReading (· == ·) identityReading path 0 p t) := by
  have one := LinearReading.term Frame.agrees (· == ·) identityReading path 0 p t linear
  refine ⟨one.agree,?_,fun bs hit => (one.keys bs hit).filter _⟩
  intro bs hit pair mem
  rw [matchPatternReading_identity,matchPattern_iff_matchRel] at hit
  refine ⟨safe _,fun tested => ?_⟩
  obtain ⟨_,value⟩ := (input.offers (c := .sorted free bound) hit typed pair mem).2 tested
  obtain ⟨_,object⟩ := (input.offers (c := .object) hit obj pair mem).2 tested
  exact (RigidArguments.typed rigidNames value object).2 (by simp [RigidArguments.inSorts])

theorem bag_inputs (rigidNames : rigid language [b.name]) (no : relevant r rest = false)
    (schema : Terms language b r true 0 ps) (linear : ∀ p ∈ ps, p.freeFvarNames.Nodup)
    (unique : (unmarked (relevant r) (Pattern.freeFvarNamesList ps ++ [rest])).Nodup)
    (typed : Members language b free bound ts)
    (obj : ∀ t ∈ ts, isObjectPattern t = true) (i : ℕ) :
    Same (fun _ => false) (relevant r) (Pattern.freeFvarNamesList ps ++ [rest])
      (matchBagReading Frame.agrees identityReading [] 0 i ps (some rest) .hashBag ts)
      (matchBagReading (· == ·) identityReading [] 0 i ps (some rest) .hashBag ts) := by
  induction ps generalizing ts i with
  | nil => exact RigidArguments.single (safe (bag ts)) (by simp [no])
  | cons p ps ih =>
    cases schema with
    | cons h more =>
      simp only [matchBagReading,Pattern.freeFvarNamesList,List.append_assoc] at unique ⊢
      apply Same.flat
      rintro ⟨t,j⟩ mem
      have inside : t ∈ ts := by
        obtain ⟨_,_,eq⟩ := List.mem_zipIdx mem
        rw [eq]
        exact List.getElem_mem _
      refine Same.join unique (single_input rigidNames h (linear _ List.mem_cons_self)
        (typed _ inside) (obj _ inside) _) ?_
      rw [RigidArguments.unmarked_append] at unique
      exact ih more (fun _ m => linear _ (List.mem_cons_of_mem _ m)) unique.of_append_right
        (fun _ m => typed _ (List.mem_of_mem_eraseIdx m))
        (fun _ m => obj _ (List.mem_of_mem_eraseIdx m)) _

theorem Row.literal (row : Row language b carrier r inputs outputs rest)
    (rigidNames : rigid language [b.name]) (typed : Members language b free bound ts)
    (obj : ∀ t ∈ ts, isObjectPattern t = true) :
    Inputs.schematic.matchLeft r (bag ts) = matchPattern r.left (bag ts) := by
  rw [Fixed.at_capture row.capture,← matchPatternReading_identity [] 0,row.left]
  exact (bag_inputs rigidNames row.notTested row.inputsSorted row.linear row.unique typed obj 0).agree

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
