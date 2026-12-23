module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionRelations
public import Mettapedia.GSLT.Compilation.Correctness.DependentMapCheck

/-!
# Fair comparison of scoped terms

Normalization is a useful first choice. A finite bound on it can miss
a chain in which a computation exposes a collection law, another law
changes the intermediate term, and computation resumes. Enumerate the
finite trees of the relation itself as well. This gives a common bound
for any finite set of comparisons without a normalization hypothesis.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit unfoldCollLit_iff)
open DependentJudgments.Listing (heads roots)
open DependentFormation.Standard (decoder)
open StructuralConversionCode (Code)
open Enumeration (conversions terms)

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y

variable {T U : Theory} {n : Nat} {x y : Term n}

inductive Choice where
  | compute (index : Nat)
  | same
  | via (index : Nat) (left right : Choice)
  | reverse (other : Choice)
  | app (head arg : Choice)
  | lam (body : Choice)
  | collection
  | reduce (site : Nat) (tail : Choice)

open Mettapedia.Computability.PrefixEnumeration

def options (rest : Reader Choice) : List (Reader Choice) :=
  [value Choice.compute ⋆ number, value Choice.same, value Choice.via ⋆ number ⋆ rest ⋆ rest,
   value Choice.reverse ⋆ rest, value Choice.app ⋆ rest ⋆ rest, value Choice.lam ⋆ rest,
   value Choice.collection, value Choice.reduce ⋆ number ⋆ rest]

def trees : Mettapedia.Computability.PrefixEnumeration.Family Choice
  | 0,_ => none
  | n+1,word => branch (options (trees n)) word

def alternatives : Enumeration Choice where
  read := trees
  complete c := by
    have split (n) : trees (n+1) = branch (options (trees n)) := rfl
    induction c with
    | compute i => exact offers.select split 0 ((offers.single _).app (offers.numbered i))
    | same => exact offers.select split 1 (offers.single _)
    | via i _ _ l r =>
      exact offers.select split 2 ((((offers.single _).app (offers.numbered i)).app l).app r)
    | reverse _ h => exact offers.select split 3 ((offers.single _).app h)
    | app _ _ l r => exact offers.select split 4 (((offers.single _).app l).app r)
    | lam _ h => exact offers.select split 5 ((offers.single _).app h)
    | collection => exact offers.select split 6 (offers.single _)
    | reduce i _ h => exact offers.select split 7 (((offers.single _).app (offers.numbered i)).app h)

def Choice.tryAt (T : Theory) : Choice → {n : Nat} → (x y : Term n) →
    Option (PLift (Related T x y))
  | .compute i, n, x, y => do
    let proof ← (conversions heads roots n).atRank i
    if ok : Code.check Tower.rules.headEq decoder.decode proof x y then
      return ⟨.computation (Code.check_sound decoder ok)⟩
    else none
  | .same, _, x, y => if eq : x = y then some ⟨eq ▸ Related.same (T := T) x⟩ else none
  | .via i l r, n, x, y => do
    let z ← (terms heads n).atRank i
    return ⟨.trans (← l.tryAt T x z).down (← r.tryAt T z y).down⟩
  | .reverse r, _, x, y => do return ⟨.symm (← r.tryAt T y x).down⟩
  | .app l r, _, .app f x, .app g y => do
    return ⟨.app (← l.tryAt T f g).down (← r.tryAt T x y).down⟩
  | .lam r, _, .lam x, .lam y => do return ⟨.lam (← r.tryAt T x y).down⟩
  | .collection, _, x, y => members? T x y
  | .reduce i rest, _, x, y => do
    let row ← (declared T).attach[i]?
    match seen : reduceCarrier T row.val x with
    | none => none
    | some z => return ⟨.collapse row.property seen (← rest.tryAt T z y).down⟩
  | _,_,_,_ => none
termination_by structural c _ _ _ => c

theorem Related.choice (h : Related T x y) : ∃ c : Choice, (c.tryAt T x y).isSome := by
  induction h with
  | @computation m a b conv =>
    obtain ⟨proof,ok⟩ := (Code.conversion_iff_checked decoder).mp conv
    obtain ⟨i,found⟩ := (conversions heads roots m).reaches proof
    exact ⟨.compute i,by simp [Choice.tryAt,found,ok]⟩
  | same => exact ⟨.same,by simp [Choice.tryAt]⟩
  | @trans m a b c _ _ l r =>
    obtain ⟨i,seen⟩ := (terms heads m).reaches b
    obtain ⟨first,f⟩ := l
    obtain ⟨last,g⟩ := r
    exact ⟨.via i first last,by simp [Choice.tryAt,seen,Option.isSome_bind,f,g]⟩
  | symm _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.reverse p,by simp [Choice.tryAt,Option.isSome_bind,h]⟩
  | app _ _ l r =>
    obtain ⟨f,first⟩ := l
    obtain ⟨a,arg⟩ := r
    exact ⟨.app f a,by simp [Choice.tryAt,Option.isSome_bind,first,arg]⟩
  | lam _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.lam p,by simp [Choice.tryAt,Option.isSome_bind,h]⟩
  | @bag m a xs ys perm =>
    refine ⟨.collection,?_⟩
    rw [Choice.tryAt,members?]
    have l := (unfoldCollLit_iff (k := .hashBag) (A := a) (xs := xs)).mpr rfl
    have r := (unfoldCollLit_iff (k := .hashBag) (A := a) (xs := ys)).mpr rfl
    split <;> (try split) <;> first | rfl | grind
  | @set m a xs ys mem =>
    have sub : xs ⊆ ys := fun u hu => (mem u).mp hu
    have sup : ys ⊆ xs := fun u hu => (mem u).mpr hu
    refine ⟨.collection,?_⟩
    rw [Choice.tryAt,members?]
    have l := (unfoldCollLit_iff (k := .hashSet) (A := a) (xs := xs)).mpr rfl
    have r := (unfoldCollLit_iff (k := .hashSet) (A := a) (xs := ys)).mpr rfl
    split <;> (try split) <;> first | rfl | grind
  | @collapse m row mem a b z one _ ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨i,found⟩ := List.mem_iff_get.mp
      (show (⟨row,mem⟩ : {r // r ∈ declared T}) ∈ (declared T).attach from List.mem_attach ..)
    have key : (declared T).attach[i.val]? = some ⟨row,mem⟩ := by
      rw [List.getElem?_eq_getElem i.isLt,← found]
      rfl
    refine ⟨.reduce i.val p,?_⟩
    rw [Choice.tryAt,key]
    simp only [bind,Option.bind]
    split
    · simp_all
    · rename_i d hd
      cases Option.some.inj (one.symm.trans hd)
      obtain ⟨step,there⟩ := Option.isSome_iff_exists.mp h
      rw [there]
      rfl

def compared (T : Theory) (k : Nat) (x y : Term n) : Option (PLift (Related T x y)) :=
  compare T k x y <|> (List.range k).findSome? fun i => do
    let c ← alternatives.atRank i
    c.tryAt T x y

theorem direct {k : Nat} (ok : (compare T k x y).isSome) : (compared T k x y).isSome := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
  simp [compared,h]

theorem Related.eventually (r : Related T x y) : ∃ k, ∀ n ≥ k, (compared T n x y).isSome := by
  obtain ⟨c,hit⟩ := r.choice
  obtain ⟨i,found⟩ := alternatives.reaches c
  refine ⟨i + 1,fun k h => ?_⟩
  by_contra absent
  have empty := Option.isNone_iff_eq_none.mp (by simpa using absent :
    (compared T k x y).isNone = true)
  unfold compared at empty
  cases eq : compare T k x y with
  | some p => rw [eq] at empty; contradiction
  | none =>
    rw [eq] at empty
    have bad := List.findSome?_eq_none_iff.mp empty i (List.mem_range.mpr h)
    simp only [found,bind,Option.bind] at bad
    rw [bad] at hit
    contradiction

theorem related_iff : Related T x y ↔ ∃ k, (compared T k x y).isSome := by
  constructor
  · intro r
    obtain ⟨k,yes⟩ := r.eventually
    exact ⟨k,yes k le_rfl⟩
  · rintro ⟨_,h⟩
    obtain ⟨v,_⟩ := Option.isSome_iff_exists.mp h
    exact v.down

theorem simultaneous {ps : List (Term n × Term n)} (h : ∀ p ∈ ps, Related T p.1 p.2) :
    ∃ k, ∀ j ≥ k, ∀ p ∈ ps, (compared T j p.1 p.2).isSome := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨k,first⟩ := (h p List.mem_cons_self).eventually
    obtain ⟨l,rest⟩ := ih fun q mem => h q (List.mem_cons_of_mem _ mem)
    refine ⟨max k l,fun j le q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact first j (le_trans (le_max_left ..) le)
    · exact rest j (le_trans (le_max_right ..) le) q later

#print axioms related_iff
#print axioms simultaneous

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
