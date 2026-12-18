module

public import Mettapedia.OSLF.MeTTaIL.ConditionalEquations

/-!
# Binding positions at an open constructor head

The matcher merges the tail into the binding of the first argument.
This fixes the order of its returned entries. Pairing each parameter
with the actual value at its position determines that list up to
permutation, including when several positions hold the same value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParameterBindings

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EquationClosure (ordinary)
open Substitution (liftBVars_zero)

def collect : List String → List Pattern → Bindings
  | x :: xs, t :: ts => (collect xs ts).reverse ++ [(x,t)]
  | _,_ => []

theorem paired (names : List String) (xs : List Pattern) :
    (collect names xs).Perm (names.zip xs) := by
  induction names generalizing xs with
  | nil => simp [collect]
  | cons x names ih =>
    cases xs with
    | nil => simp [collect]
    | cons t xs =>
      rw [collect,List.zip_cons_cons]
      exact List.perm_append_comm.trans
        (List.Perm.cons _ ((List.reverse_perm _).trans (ih xs)))

theorem keys (names : List String) (xs : List Pattern) (len : xs.length = names.length) :
    ((collect names xs).map Prod.fst).Perm names := by
  have p := (paired names xs).map Prod.fst
  rwa [List.map_fst_zip len.ge] at p

theorem mapped (f : Pattern → Pattern) (names : List String) (xs : List Pattern) :
    collect names (xs.map f) = (collect names xs).map fun entry => (entry.1,f entry.2) := by
  induction names generalizing xs with
  | nil => simp [collect]
  | cons x names ih =>
    cases xs with
    | nil => simp [collect]
    | cons t xs => simp only [List.map_cons,collect,ih,List.map_reverse,List.map_append,List.map_nil]

theorem separate (agree : Pattern → Pattern → Bool) (a b : Bindings) (ok : (a.map Prod.fst ++ b.map Prod.fst).Nodup) :
    mergeBindingsWith agree a b = some (b.reverse ++ a) := by
  induction b generalizing a with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    have after : (x :: (a.map Prod.fst ++ tail.map Prod.fst)).Nodup :=
      List.perm_middle.nodup_iff.mp ok
    have no : a.find? (·.1 == x) = none := by
      refine List.find?_eq_none.mpr fun t member eq => (List.nodup_cons.mp after).1 ?_
      exact List.mem_append_left _ (List.mem_map.mpr ⟨t,member,beq_iff_eq.mp eq⟩)
    simp only [mergeBindingsWith,List.foldlM_cons,no,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact ih ((x,v)::a) after

private theorem argument_reader (site : Pattern) (root : binderFree site = true) :
    ∀ x path v, readBinding (Inputs.atBinding site) x path 0 v = [[(x,v)]] := by
  intro x path v
  have n : (captureDepth x 0 site).getD 0 = 0 := by
    cases h : captureDepth x 0 site with
    | none => rfl
    | some d => exact captureDepth_of_binderFree x 0 site root d h
  simp [readBinding,Inputs.atBinding,moveBVars,n,liftBVars_zero]

theorem fields (site : Pattern) (root : binderFree site = true)
    (names : List String) (args : List Pattern) (unique : names.Nodup)
    (arity : args.length = names.length) (i : Nat) :
    matchArgsReading Frame.agrees (Inputs.atBinding site) [] 0 i
        (names.map Pattern.fvar) args = [collect names args] := by
  induction names generalizing args i with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp arity
    rfl
  | cons x names ih =>
    cases args with
    | nil => cases arity
    | cons t ts =>
      have read := ih ts (List.nodup_cons.mp unique).2 (Nat.succ.inj arity) (i+1)
      have good : (x :: (collect names ts).map Prod.fst).Nodup :=
        (List.Perm.cons x (keys names ts (Nat.succ.inj arity))).nodup_iff.mpr unique
      have merge := separate Frame.agrees [(x,t)] (collect names ts) good
      simp only [List.map_cons,matchArgsReading,matchPatternReading,
        argument_reader site root,read,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.filterMap_cons,List.filterMap_nil,merge,collect]

theorem head (op : String) (names : List String) (xs : List Pattern)
    (unique : names.Nodup) (arity : xs.length = names.length) :
    ordinary .schematic (.apply op (names.map .fvar)) (.apply op xs) = [collect names xs] := by
  have free : binderFree (.apply op (names.map .fvar)) = true := by
    apply ReferenceStep.binderFreeList_of_mem
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    rfl
  simp [ordinary,matchPatternReading,arity,fields _ free names xs unique arity]

#print axioms paired
#print axioms head

end Mettapedia.GSLT.Compilation.Correctness.ParameterBindings
