module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
public import Mettapedia.OSLF.Framework.RedexPosition

/-! # Nested collection positions on existing Pattern syntax
Ordered constructors and vectors expose operand numbers. A closed bag or
set exposes members by their canonical value. Concrete port numbers below
are local to the selected representative; they are not member identities
stable across edits. Addressability alone is not evaluator permission. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionRoutes
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon BagStep canon_iff)
open Mettapedia.OSLF.Framework.RedexPosition (Position children childAt subtermAt plug)
inductive Selector where
  | field (index : Nat)
  | member (value : Pattern)
  deriving DecidableEq

def permitted : Pattern → Selector → Nat → Pattern → Bool
  | .collection .hashBag _ none,.member key,_,v => decide (canon v = canon key)
  | .collection .hashSet xs none,.member key,_,v =>
    decide (canon v = canon key) && (xs.countP (fun x => decide (canon x = canon key)) == 1)
  | .collection .hashBag _ _,_,_,_
  | .collection .hashSet _ _,_,_,_ => false
  | _,.field k,i,_ => k == i
  | _,.member _,_,_ => false

/-- Direct physical positions on one representative. A set member with
several raw representatives cannot be edited by replacing just one copy.
Logical queries use the canonical set; a raw set-class update can instead
be issued at the containing set. Bags never collapse those positions. -/
def scan (p : Pattern) : List Selector → List Position
  | [] => [[]]
  | s::ss => (List.range (children p).length).flatMap fun i =>
      match childAt p i with
      | none => []
      | some v => if permitted p s i v then (scan v ss).map (i::·) else []

inductive Selects : Pattern → List Selector → Position → Pattern → Prop where
  | here : Selects p [] [] p
  | descend : childAt p i = some v → permitted p s i v = true → Selects v ss ks u →
      Selects p (s::ss) (i::ks) u

theorem selects_reads (h : Selects p ss route x) : subtermAt p route = some x := by
  induction h with
  | here => rfl
  | descend ok _ _ ih => simp [subtermAt,ok,ih]

theorem scan_iff (p : Pattern) (ss : List Selector) (ks : Position) :
    ks ∈ scan p ss ↔ ∃ v, Selects p ss ks v := by
  induction ss generalizing p ks with
  | nil =>
    constructor
    · intro h; obtain rfl := List.mem_singleton.mp h; exact ⟨_,.here⟩
    · rintro ⟨_,h⟩; cases h; exact .head _
  | cons s ss ih =>
    rw [scan,List.mem_flatMap]
    constructor
    · rintro ⟨i,_,hit⟩
      cases atI : childAt p i with
      | none => simp [atI] at hit
      | some v =>
        cases ok : permitted p s i v <;> simp [atI,ok] at hit
        obtain ⟨k,inside,rfl⟩ := hit
        obtain ⟨u,h⟩ := (ih ..).mp inside
        exact ⟨u,.descend atI ok h⟩
    · rintro ⟨v,h⟩; cases h with
      | @descend _ i _ _ _ _ _ atI ok down =>
        refine ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp atI).choose,?_⟩
        simp [atI,ok,(ih ..).mpr ⟨_,down⟩]

theorem scan_nodup (p : Pattern) (ss : List Selector) : (scan p ss).Nodup := by
  induction ss generalizing p with
  | nil => simp [scan]
  | cons s ss ih =>
    rw [scan,List.nodup_flatMap]
    constructor
    · intro i _
      cases h : childAt p i with
      | none => simp
      | some v =>
        have nd : ((scan v ss).map (i::·)).Nodup := (ih v).map fun _ _ h => (List.cons.inj h).2
        cases ok : permitted p s i v <;> simp [ok,nd]
    · apply List.Pairwise.imp _ List.nodup_range
      intro i j ne path hi hj
      cases x : childAt p i <;> cases y : childAt p j <;> simp [x,y] at hi hj
      obtain ⟨_,u,_,rfl⟩ := hi
      obtain ⟨_,v,_,eq⟩ := hj
      exact ne (List.cons.inj eq).1.symm

/-- Observe canonical result values once per allowed choice. The focused
rule may yield several outputs; their multiplicities are retained. -/
def edits (rule : Pattern → List Pattern) (p : Pattern) (ss : List Selector) :=
  let t := canon p
  (scan t ss).flatMap fun ks => match subtermAt t ks with
    | none => []
    | some v => (rule v).filterMap fun u => (plug t ks u).map canon

theorem edits_invariant {p q : Pattern} (eq : Relation.EqvGen BagStep p q) (rule) (ss) :
    edits rule p ss = edits rule q ss := by unfold edits; rw [(canon_iff ..).mpr eq]

theorem edits_exact (rule : Pattern → List Pattern) (p : Pattern) (ss : List Selector) (target : Pattern) :
    target ∈ edits rule p ss ↔ ∃ (ks : Position) (v u r : Pattern),
      Selects (canon p) ss ks v ∧ u ∈ rule v ∧ plug (canon p) ks u = some r ∧ canon r = target := by
  unfold edits; rw [List.mem_flatMap]
  constructor
  · rintro ⟨ks,mem,hit⟩
    obtain ⟨v,good⟩ := (scan_iff ..).mp mem
    rw [selects_reads good] at hit
    obtain ⟨u,legal,pub⟩ := List.mem_filterMap.mp hit
    obtain ⟨r,rep,eq⟩ := Option.map_eq_some_iff.mp pub
    exact ⟨ks,v,u,r,good,legal,rep,eq⟩
  · rintro ⟨ks,v,u,r,good,h,rep,rfl⟩
    exact ⟨ks,(scan_iff ..).mpr ⟨v,good⟩,by simp only [selects_reads good]; apply List.mem_filterMap.mpr; exact ⟨u,h,by simp [rep]⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionRoutes
