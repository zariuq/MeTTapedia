module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.TelescopePermutation
public import Mathlib.Data.List.Nodup

/-!
# Inferring telescope permutations from formal names

Source fields are written left to right. Inside their telescope the
most recent field is variable zero. The checked permutation therefore
compares the two reversed lists of names. A replacement must have
distinct field names, complete inverse maps and the same dependent
telescope and result under those maps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (DeclarationSpine)

variable {H : Type} {p q r : Profile H} {n m : Nat}

namespace TelescopePermutation

def Matches (xs ys : List String) (f : Fin n ≃ Fin m) :=
  xs.length = n ∧ ys.length = m ∧ xs.Nodup ∧ ys.Nodup ∧
  ∀ i, xs.reverse[i.val]? = ys.reverse[(f i).val]?

theorem Matches.inverse {xs ys} {f : Fin n ≃ Fin m} (valid : Matches xs ys f) :
    Matches ys xs f.symm := by
  obtain ⟨lx,ly,ax,ay,same⟩ := valid
  refine ⟨ly,lx,ay,ax,fun j => ?_⟩
  have move := same (f.symm j)
  rw [f.apply_symm_apply] at move
  exact move.symm

def positions (n m : Nat) (xs ys : List String) : Option (Ren n m) :=
  if size : xs.reverse.length = n then
    let atName := fun i : Fin n => ys.reverse.idxOf (xs.reverse.get (i.cast size.symm))
    if valid : ∀ i, atName i < m then
      some (fun i => ⟨atName i,valid i⟩)
    else none
  else none

theorem positions_match {xs ys} {f : Fin n ≃ Fin m} (h : Matches xs ys f) :
    positions n m xs ys = some (f : Ren n m) := by
  obtain ⟨a,b,_,distinct,same⟩ := h
  have len : xs.reverse.length = n := by simp [a]
  have yes (i : Fin n) : ys.reverse.idxOf (xs.reverse.get (i.cast len.symm)) = (f i).val := by
    have lhs : i.val < xs.reverse.length := by simp [a]
    have rhs : (f i).val < ys.reverse.length := by simp [b]
    have field := same i
    rw [List.getElem?_eq_getElem lhs,List.getElem?_eq_getElem rhs,Option.some.injEq] at field
    simp only [List.get_eq_getElem,Fin.val_cast,field,(List.nodup_reverse.mpr distinct).idxOf_getElem]
  have inside (i : Fin n) : ys.reverse.idxOf (xs.reverse.get (i.cast len.symm)) < m := by
    rw [yes]
    exact (f i).isLt
  unfold positions
  rw [dite_eq_left len]
  dsimp only
  rw [dite_eq_left inside]
  exact congrArg some (funext fun i => Fin.ext (yes i))

def permutation (n m : Nat) (xs ys : List String) : Option (Fin n ≃ Fin m) := do
  let f ← positions n m xs ys
  let g ← positions m n ys xs
  if valid : (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j) then
    let e : Fin n ≃ Fin m := ⟨f,g,valid.1,valid.2⟩
    if xs.Nodup ∧ ys.Nodup ∧ xs.length = n ∧ ys.length = m ∧
        ∀ i, xs.reverse[i.val]? = ys.reverse[(f i).val]? then some e else none
  else none

theorem permutation_iff (xs ys : List String) (f : Fin n ≃ Fin m) :
    permutation n m xs ys = some f ↔ Matches xs ys f := by
  constructor
  · intro formed
    simp only [permutation,Bind.bind,Option.bind_eq_some_iff] at formed
    obtain ⟨a,_,b,_,h⟩ := formed
    split at h
    · split at h
      · rename_i check
        obtain ⟨dx,dy,lx,ly,move⟩ := check
        cases h
        exact ⟨lx,ly,dx,dy,move⟩
      · contradiction
    · contradiction
  · intro h
    unfold permutation
    rw [positions_match h,positions_match h.inverse]
    simp only [Bind.bind,Option.bind_some]
    obtain ⟨lx,ly,dx,dy,same⟩ := h
    have both : (∀ i, f.symm (f i) = i) ∧ (∀ j, f (f.symm j) = j) := ⟨f.left_inv,f.right_inv⟩
    rw [dite_eq_left both]
    have layout : xs.Nodup ∧ ys.Nodup ∧ xs.length = n ∧ ys.length = m ∧
        ∀ i, xs.reverse[i.val]? = ys.reverse[(f i).val]? := ⟨dx,dy,lx,ly,same⟩
    rw [ite_eq_left layout]
    rfl

variable [DecidableEq H]

def named (p q : Profile H) (xs ys : List String) : Option (TelescopePermutation p q) := do
  let f ← permutation p.arity q.arity xs ys
  if valid : (∀ i, q.arguments.lookup (f i) = rename f (p.arguments.lookup i)) ∧
      rename f p.result = q.result then
    some ⟨f,valid.1,valid.2⟩
  else none

theorem named_iff (xs ys : List String) (f : TelescopePermutation p q) :
    named p q xs ys = some f ↔ Matches xs ys f.slots := by
  constructor
  · intro formed
    simp only [named,Bind.bind,Option.bind_eq_some_iff] at formed
    obtain ⟨e,permuted,h⟩ := formed
    split at h
    · cases h
      exact (permutation_iff ..).mp permuted
    · contradiction
  · intro matched
    unfold named
    rw [(permutation_iff ..).mpr matched]
    simp only [Bind.bind,Option.bind_some]
    split
    · rfl
    · rename_i no
      exact (no ⟨f.fields,f.result⟩).elim

end TelescopePermutation

end Mettapedia.GSLT.LanguageDef.DependentSignatures

#print axioms Mettapedia.GSLT.LanguageDef.DependentSignatures.TelescopePermutation.named_iff
