module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagLanguage
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagAtoms

/-!
# Canonical parts of an atomic reaction

An argument of data sort can carry higher-order data. If its reachable
sorts exclude processes, a parallel law cannot change it. This applies
below an arbitrary number of local name binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open ScopedBags (atomic atomLabel dataClosed dataArguments dataType)

variable {language : LanguageDef.Source} {b : Block}
    {free : FreeTypeContext} {bound : List TypeExpr} {term : Pattern}

abbrev Atom (language : LanguageDef.Source) (b : Block) :=
  atomic language b.proc b.unit b.restrict

theorem atom_decomposes (ordinary : b.emptyUnits = []) (hit : Atom language b term) :
    decompose b term = Prenex.atom term := by
  cases term with
  | apply f xs =>
    simp only [Atom,atomic,atomLabel,Bool.and_eq_true,bne_iff_ne] at hit
    exact decompose_atom (by simp [hit.1.1]) (by simp [hit.1.2]) (by simp) (by simp [ordinary])
  | _ => contradiction

theorem atom_rename (hit : Atom language b term) (ρ : ℕ → ℕ) :
    Atom language b (rename ρ term) := by
  cases term with
  | apply f xs =>
    rw [rename_apply]
    exact hit
  | _ => contradiction

variable [laws : BlockLanguage language b]

omit laws in
private theorem fixed_args {params : List TermParam} {xs : List Pattern}
    (typed : ArgumentsHaveTypes language free bound xs params)
    (objects : ∀ p ∈ xs, isObjectPattern p = true)
    (small : dataArguments b.proc params)
    (children : ∀ p ∈ xs, ∀ {ty}, HasType language free bound p ty → isObjectPattern p = true →
      dataType b.proc ty → ∀ fuel, canonArgument (canonWith b fuel) p = p)
    (fuel : ℕ) : xs.map (canonArgument (canonWith b fuel)) = xs := by
  induction xs generalizing params with
  | nil => rfl
  | cons p ps ih =>
    cases typed with
    | cons _ expected argTyped rest =>
      simp only [dataArguments,List.all_cons,Bool.and_eq_true,expected,Option.any_some] at small
      rw [List.map_cons,children p (by simp) argTyped (objects p (by simp)) small.1]
      exact congrArg (p :: ·) (ih rest (fun q mem => objects q (by simp [mem])) small.2
        (fun q mem => children q (by simp [mem])))

include laws

theorem data_fixed (ordinary : b.multisets = []) (closed : dataClosed language b.proc) {ty : TypeExpr}
    (typed : HasType language free bound term ty) (object : isObjectPattern term = true)
    (small : dataType b.proc ty) :
    ∀ fuel, canonWith b fuel term = term ∧ canonArgument (canonWith b fuel) term = term := by
  induction term using Pattern.inductionOn generalizing bound ty with
  | hbvar _ | hfvar _ => exact fun n => ⟨canonWith_inert n trivial,rfl⟩
  | happly f xs ih =>
    obtain ⟨r,member,rfl,_,rfl,args⟩ := hasType_apply_inversion typed
    have other : r.category ≠ b.proc := by simpa [dataType] using small
    have data : dataArguments b.proc r.params := by
      have row := List.all_eq_true.mp closed r member
      simp only [Bool.or_eq_true,beq_iff_eq] at row
      exact row.resolve_left other
    have unchanged : ∀ fuel, canonWith b fuel (.apply r.label xs) = .apply r.label xs := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ fuel =>
        rw [canonWith_atom fuel (decompose_other typed other)]
        cases fuel with
        | zero => rfl
        | succ k =>
          have fixed := fixed_args args ((BagForms.objectList_iff _).mp object) data
            (fun p mem {_} t obj sm n => (ih p mem t obj sm n).2) k
          simp [canonComponentWith,ordinary,fixed]
    exact fun n => ⟨unchanged n,unchanged n⟩
  | hlambda a p ih =>
    cases typed with
    | lambda body =>
      intro fuel
      refine ⟨?_,congrArg (Pattern.lambda a) (ih body object small fuel).1⟩
      cases fuel with
      | zero => rfl
      | succ n =>
        rw [canonWith_atom n (by simp [decompose])]
        cases n with
        | zero => rfl
        | succ k => exact congrArg (Pattern.lambda a) (ih body object small k).1
  | hmultiLambda arity labels p ih =>
    cases typed with
    | multiLambda body =>
      intro fuel
      suffices canonWith b fuel (.multiLambda arity labels p) = .multiLambda arity labels p from ⟨this,this⟩
      cases fuel with
      | zero => rfl
      | succ n =>
        rw [canonWith_atom n (by simp [decompose])]
        cases n with
        | zero => rfl
        | succ k => exact congrArg (Pattern.multiLambda arity labels) (ih body object small k).1
  | hsubst => contradiction
  | hcollection k xs rest _ =>
    cases typed with
    | collection => contradiction
    | collectionConstructor member shape =>
      have cat := (laws.bare_shape member shape).2.2
      simp [dataType,cat] at small

theorem atom_fixed (ordinary : b.multisets = []) (closed : dataClosed language b.proc)
    (hit : Atom language b term)
    (typed : HasType language free bound term (.base b.proc))
    (object : isObjectPattern term = true) (fuel : ℕ) :
    canonComponentWith b (fuel + 1) term = term := by
  cases term with
  | apply f xs =>
    obtain ⟨r,member,label,_,_,args⟩ := hasType_apply_inversion typed
    simp only [Atom,atomic,atomLabel,Bool.and_eq_true] at hit
    have small : dataArguments b.proc r.params := by
      simpa [label] using List.all_eq_true.mp hit.2 r member
    have fixed := fixed_args args ((BagForms.objectList_iff _).mp object) small
      (fun p _ {_} t obj sm n => (data_fixed ordinary closed t obj sm n).2) fuel
    simp [canonComponentWith,ordinary,fixed]
  | _ => contradiction

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
