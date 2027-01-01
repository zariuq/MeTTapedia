module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagCongruence
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagFrames

/-!
# Presenting a bag redex below restrictions

The single-component case matters. A bare process can be presented as a
bag of one occurrence for a reaction. An outer restriction can instead
carry a scoped call into its body. The heads consumed by a reaction
are separate from the restriction head, so the two choices agree on
which presentations can move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef.BagNormalForm
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical
  (sortLex sortLex_perm sortLex_eq_of_perm)
open Frames (bag)

variable (unit restrict : String)

/-- Expose each leading restriction and one bag at the reaction site. -/
def view : Pattern → Pattern
  | .apply l [.lambda none t] =>
    if l = restrict then scope l (view t) else bag [.apply l [.lambda none t]]
  | .apply l [] => if l = unit then bag [] else bag [.apply l []]
  | .collection .hashBag xs none => bag xs
  | p => bag [p]

def present (p : Pattern) := view unit restrict (normalize unit p)

theorem present_scope (p : Pattern) :
    present unit restrict (scope restrict p) = scope restrict (present unit restrict p) := by
  simp only [present,scope,normalize,normalizeList,view,↓reduceIte]

theorem normalized_scope (p : Pattern) :
    normalize unit (scope restrict p) = scope restrict (normalize unit p) := by
  simp [scope,normalize,normalizeList]

def parts (xs : List Pattern) : List Pattern := bagContents unit (xs.map (normalize unit))

theorem parts_append (xs ys : List Pattern) :
    parts unit (xs ++ ys) = parts unit xs ++ parts unit ys := by
  simp [parts]

theorem parts_perm {xs ys : List Pattern} (perm : xs.Perm ys) : (parts unit xs).Perm (parts unit ys) :=
  ((perm.map (normalize unit)).flatMap_right splice).filter _

theorem normalize_bag (xs : List Pattern) :
    normalize unit (bag xs) = collapse unit (sortLex (parts unit xs)) := by
  simp [normalize,normalizeList_map,parts]

def Ready (p : Pattern) : Prop :=
  p ≠ .apply unit [] ∧ ¬ IsBagNode p ∧ normalize unit p = p

private theorem ready_of_not_bag {p q : Pattern} (plain : ¬ IsBagNode (normalize unit p))
    (member : q ∈ parts unit [p]) : Ready unit q := by
  simp only [parts,List.map_cons,List.map_nil,bagContents,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,splice_of_not_bag plain,List.mem_filter,List.mem_singleton,decide_eq_true_eq] at member
  obtain ⟨rfl,ne⟩ := member
  exact ⟨ne,plain,normalize_idempotent ..⟩

private theorem parts_from_children {xs : List Pattern}
    (each : ∀ p ∈ xs, ∀ q ∈ parts unit [p], Ready unit q) :
    ∀ q ∈ parts unit xs, Ready unit q := by
  induction xs with
  | nil => simp [parts]
  | cons p xs ih =>
    rw [show p :: xs = [p] ++ xs from rfl,parts_append]
    intro q member
    rcases List.mem_append.mp member with hit | rest
    · exact each p List.mem_cons_self q hit
    · exact ih (fun y m => each y (List.mem_cons_of_mem _ m)) q rest

theorem ready (p : Pattern) : ∀ q ∈ parts unit [p], Ready unit q := by
  induction p using Pattern.inductionOn with
  | hcollection k xs tail ih =>
    by_cases closed : k = .hashBag ∧ tail = none
    · obtain ⟨rfl,rfl⟩ := closed
      have all := parts_from_children unit ih
      have sorted : ∀ q ∈ sortLex (parts unit xs), Ready unit q :=
        fun q m => all q ((sortLex_perm _).subset m)
      change ∀ q ∈ bagContents unit [normalize unit (bag xs)], Ready unit q
      rw [normalize_bag,bagContents_collapse (fun x mem =>
        ⟨(sorted x mem).1,(sorted x mem).2.1⟩)]
      exact sorted
    · intro q m
      apply ready_of_not_bag unit _ m
      simp only [normalize,closed,↓reduceIte,IsBagNode]
      rintro ⟨ys,eq⟩
      exact closed ⟨(Pattern.collection.inj eq).1,(Pattern.collection.inj eq).2.2⟩
  | _ =>
    intro q m
    apply ready_of_not_bag unit _ m
    simp [IsBagNode,normalize]

theorem parts_fixed {xs : List Pattern} (each : ∀ x ∈ xs, Ready unit x) : parts unit xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ok := each x List.mem_cons_self
    have single : parts unit [x] = [x] := by
      simp [parts,ok.2.2,bagContents,splice_of_not_bag ok.2.1,ok.1]
    rw [show x :: xs = [x] ++ xs from rfl,parts_append,single,
      ih (fun y mem => each y (List.mem_cons_of_mem _ mem))]

/-- Replacing the remainder by its components, in any order, does not
change the result class. -/
theorem reassemble {old new : List Pattern} (perm : new.Perm (parts unit old)) (built : List Pattern) :
    normalize unit (bag (built ++ new)) = normalize unit (bag (built ++ old)) := by
  have good : ∀ x ∈ new, Ready unit x :=
    fun x hx => parts_from_children unit (fun p _ => ready unit p) x (perm.subset hx)
  rw [normalize_bag,normalize_bag,parts_append,parts_append,parts_fixed unit good,
    sortLex_eq_of_perm (List.Perm.append_left _ perm)]

private theorem view_atom {f : String} {xs : List Pattern} (nonzero : f ≠ unit) (ordinary : f ≠ restrict) :
    view unit restrict (.apply f xs) = bag [.apply f xs] := by
  unfold view
  split <;> simp_all

private theorem view_picked {f : String} {args xs : List Pattern}
    (nonzero : f ≠ unit) (ordinary : f ≠ restrict) (member : Pattern.apply f args ∈ xs) :
    view unit restrict (collapse unit xs) = bag xs := by
  match xs with
  | [] => contradiction
  | [q] =>
    obtain rfl := List.mem_singleton.mp member
    exact view_atom unit restrict nonzero ordinary
  | _ :: _ :: _ => rfl

variable {unit restrict} {language : LanguageDef.Source} {carrier : GrammarRule}
    {bound : List TypeExpr}

theorem Grammar.picked (g : Grammar language carrier unit) (closed : dataClosed language carrier.category)
    {xs chosen leftover : List Pattern} (valid : Good language carrier bound (bag xs))
    (division : xs.Perm (chosen ++ leftover)) (somePick : chosen ≠ [])
    (atoms : ∀ p ∈ chosen, atomic language carrier.category unit restrict p) :
    ∃ ys, present unit restrict (bag xs) = bag ys ∧ ys.Perm (chosen ++ parts unit leftover) := by
  have plain (p) (member : p ∈ chosen) : Ready unit p := by
    have good := (g.good_bag.mp valid).2 p (division.symm.subset (List.mem_append_left _ member))
    have test := atoms p member
    have fixed := g.atom_fixed closed test good
    cases p with
    | apply f args =>
      simp only [atomic,atomLabel,Bool.and_eq_true,bne_iff_ne] at test
      exact ⟨by simp [test.1.1],by simp [IsBagNode],fixed⟩
    | _ => contradiction
  have permutation := (sortLex_perm _).trans (parts_perm unit division)
  rw [parts_append,parts_fixed unit plain] at permutation
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil chosen somePick
  have h := permutation.symm.subset (List.mem_append_left _ hq)
  have shape := atoms q hq
  refine ⟨_,?_,permutation⟩
  rw [present,normalize_bag]
  cases q with
  | apply f args =>
    simp only [atomic,atomLabel,Bool.and_eq_true,bne_iff_ne] at shape
    exact view_picked unit restrict shape.1.1 shape.1.2 h
  | _ => contradiction

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags
