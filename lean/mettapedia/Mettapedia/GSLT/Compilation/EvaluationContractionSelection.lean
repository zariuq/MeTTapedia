module

public import Mettapedia.GSLT.Compilation.EvaluationControlSelection
import Mathlib.Data.List.Nodup

/-! # Exact contraction from all applicable rule rows

The guest scan keeps all rules that may match the given constructor head,
with their original indices. The target scan keeps all rules that may
match the corresponding Reduce control. Equal ordered tables of operational
fields certify the result for every operand vector and every continuation.
Multiple rules can produce the same result.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (isMatchCorrectAux)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)

def checkFlat (r : RewriteRule) :=
  r.bindings.isNone && r.premises.isEmpty && isMatchCorrectAux r.left && isMatchCorrectAux r.right &&
    (freeVars r.right).all (fun x => (freeVars r.left).contains x)

private theorem flat_of_check {r : RewriteRule} (ok : checkFlat r = true) : FlatRule r := by
  simp only [checkFlat,Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff,List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨decl,ps⟩,left⟩,right⟩,names⟩ := ok
  exact ⟨decl,ps,left,right,fun {_} mem => names _ mem⟩

def guestRows (guest : LanguageDef.Source) (head : String) : List (RewriteRule × Nat) :=
  guest.rewrites.zipIdx.filter (fun row => possibleHead head row.1.left)

def targetRows (target : LanguageDef.Source) (n : Layout) (sort head : String) :=
  target.rewrites.filter (fun r => (ControlShape.first (n.reduce sort) head).admits r.left)

def liftRow (n : Layout) (sort : String) (p : RewriteRule × Nat) :=
  contractionRule n p.1 p.2 sort (n.wrapperName p.1)

/-- The comparison keeps rule order, duplicate rows and the direction of
every rewrite. The result relation below forgets derivation multiplicity. -/
def checkedTable (n : Layout) (guest target : LanguageDef.Source) (sort head : String)
    (eligible : RewriteRule → Nat → Bool) : Bool :=
  let source := guestRows guest head
  source.all (fun e => eligible e.1 e.2) &&
    (targetRows target n sort head).map operationalRow ==
      source.map (fun p => operationalRow (liftRow n sort p))

def contractionTable (n : Layout) (guest target : LanguageDef.Source) (sort head : String) : Bool :=
  checkedTable n guest target sort head (fun r _ => checkFlat r)

theorem flat_at_head {n : Layout} {guest target : LanguageDef.Source} {sort head : String}
    (checked : contractionTable n guest target sort head = true) {r : RewriteRule} (inGuest : r ∈ guest.rewrites)
    (possible : possibleHead head r.left = true) : FlatRule r := by
  obtain ⟨index,one⟩ := List.getElem?_of_mem inGuest
  have inside : (r,index) ∈ guestRows guest head :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr one,possible⟩
  exact flat_of_check (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 (r,index) inside)

/-- The full reference step of the emitted language is the full reference
step of the guest here, with exactly the same outer continuation. Rows with
other heads may use declarations or premises outside the checked fragment. -/
theorem checkedTable_step_iff {n : Layout} {guest target : LanguageDef.Source} {sort head : String} {eligible : RewriteRule → Nat → Bool}
    (checked : checkedTable n guest target sort head eligible = true)
    (law : ∀ r i, eligible r i = true → r.premises = [] ∧ ∀ s k out,
      Fires (contractionRule n r i sort (n.wrapperName r)) (.apply (n.reduce sort) [s,k]) out ↔
      ∃ t, Fires r s t ∧ out = .apply (n.eval sort) [t,k])
    (targetEnv guestEnv : RelationEnv) (fields : List Pattern) (k out : Pattern) :
    Fixed.Step targetEnv target (.apply (n.reduce sort) [.apply head fields,k]) out ↔
      ∃ t, Fixed.Step guestEnv guest (.apply head fields) t ∧ out = .apply (n.eval sort) [t,k] := by
  simp only [checkedTable,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at checked
  obtain ⟨flat,table⟩ := checked
  constructor
  · rintro ⟨_,valid⟩
    cases valid with
    | rule found matched passed reduced =>
      rename_i idx actual initial final ws
      have actualIn : actual ∈ targetRows target n sort head := List.mem_filter.mpr
        ⟨List.mem_iff_getElem?.mpr ⟨idx,found⟩,(ControlShape.first (n.reduce sort) head).admits_of_match _ _ _ matched⟩
      have projected := List.mem_map_of_mem (f := operationalRow) actualIn
      rw [table] at projected
      obtain ⟨pair,member,same⟩ := List.mem_map.mp projected
      obtain ⟨plain,h⟩ := law _ _ (flat pair member)
      have empty : actual.premises = [] := (congrArg RewriteRule.premises same).symm.trans plain
      rw [empty] at passed; cases passed
      have fired : Fires actual (.apply (n.reduce sort) [.apply head fields,k]) out :=
        ⟨empty,_,matched,reduced⟩
      have lifted := (same_firing same _ _).mpr fired
      obtain ⟨t,takes,answer⟩ := (h _ k out).mp lifted
      exact ⟨t,takes.step guestEnv (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp member).1),answer⟩
  · rintro ⟨t,⟨_,valid⟩,rfl⟩
    cases valid with
    | rule found matched passed reduced =>
      rename_i idx r initial final ws
      have member : (r,idx) ∈ guestRows guest head := List.mem_filter.mpr
        ⟨List.mk_mem_zipIdx_iff_getElem?.mpr found,possibleHead_of_matchRule matched⟩
      obtain ⟨plain,h⟩ := law _ _ (flat _ member)
      rw [plain] at passed; cases passed
      have guestFire : Fires r (.apply head fields) t := ⟨plain,_,matched,reduced⟩
      have built := (h (.apply head fields) k (.apply (n.eval sort) [t,k])).mpr
        ⟨t,guestFire,rfl⟩
      have projected := List.mem_map_of_mem (f := fun p => operationalRow (liftRow n sort p)) member
      rw [←table] at projected
      obtain ⟨actual,inside,same⟩ := List.mem_map.mp projected
      exact ((same_firing same _ _).mpr built).step targetEnv (List.mem_filter.mp inside).1

theorem step_contract_iff {n : Layout} {guest target : LanguageDef.Source} {sort head : String}
    (checked : contractionTable n guest target sort head = true) (targetEnv guestEnv : RelationEnv)
    (fields : List Pattern) (k out : Pattern) :
    Fixed.Step targetEnv target (.apply (n.reduce sort) [.apply head fields,k]) out ↔
      ∃ t, Fixed.Step guestEnv guest (.apply head fields) t ∧ out = .apply (n.eval sort) [t,k] := by
  exact checkedTable_step_iff checked (fun r i ok =>
    ⟨(flat_of_check ok).plain,contraction_fires_iff n (flat_of_check ok) i sort⟩) targetEnv guestEnv fields k out

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Administration
