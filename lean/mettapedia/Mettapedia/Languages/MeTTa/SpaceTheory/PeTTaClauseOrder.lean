module

public import Mettapedia.Languages.MeTTa.PeTTa.ValuePatternWitness
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaAddressedEquationBranch
public import Mettapedia.Util.StableCandidatePostings

/-! # Check a proposed order of stored PeTTa heads once per catalogue
An inversion matters exactly when one argument vector selects both
occurrences. A failed check supplies that vector. The observer retains
the original declarations and bindings, not just printed bodies; the
entry semantics is the one-way PeTTa value matcher, not guest execution
of callable patterns or arbitrary open two-way heads. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics
open PeTTaStoredApplication (Slot Hit named declarations select hits activate)
open ValuePatternLanguage (overlap Both overlap_sound overlap_complete)

structure Conflict where
  first : Nat
  later : Nat
  arguments : List Atom
  deriving Repr, DecidableEq

abbrev Descriptor := Nat × List Atom
def descriptor (s : Slot) : Descriptor := (s.1,s.2.arguments)
def compareHeads (a b : Descriptor) : Option Conflict :=
  if a.1 < b.1 then none else (overlap a.2 b.2).map (fun vs => ⟨a.1,b.1,vs⟩)
def clash (a b : Slot) := compareHeads (descriptor a) (descriptor b)

def scan (compare_ : Descriptor → Descriptor → Option Conflict) : List Descriptor → Option Conflict
  | [] => none
  | a::rest => (rest.findSome? (compare_ a)).orElse fun _ => scan compare_ rest

def analyse := scan compareHeads

theorem scan_clean (compare_ : Descriptor → Descriptor → Option Conflict) (word : List Descriptor) :
    scan compare_ word=none ↔ word.Pairwise (fun a b => compare_ a b=none) := by
  induction word with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [scan,List.pairwise_cons,← ih,← List.findSome?_eq_none_iff]
    cases rest.findSome? (compare_ a) <;> simp

def diagnose (p : List Slot) := analyse (p.map descriptor)

private theorem diagnose_cons (a : Slot) (rest : List Slot) :
    diagnose (a::rest) = (rest.findSome? (clash a)).orElse fun _ => diagnose rest := by
  simp only [diagnose,List.map_cons,analyse,scan,List.findSome?_map]; rfl

theorem cited {s : Slot} {vs : List Atom} {h : Hit} (ok : select vs s=some h) :
    h.id=s.1 ∧ matchValue.matchValues [] s.2.arguments vs=some h.bindings := by
  obtain ⟨b,good,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,good⟩

private theorem clean_pair (a b : Slot) : clash a b=none ↔
    ∀ vs (x : Hit), select vs a=some x → ∀ y, select vs b=some y → x.id<y.id := by
  by_cases ordered : a.1 < b.1
  · simp only [clash,compareHeads,descriptor,ordered,ite_true,true_iff]
    intro vs x l y r; rw [(cited l).1,(cited r).1]; exact ordered
  · constructor
    · intro clean vs x l y r
      obtain ⟨v,hv⟩ := overlap_complete (vs:=vs)
        (show Both a.2.arguments b.2.arguments vs from ⟨⟨_,(cited l).2⟩,⟨_,(cited r).2⟩⟩)
      simp [clash,compareHeads,descriptor,ordered,hv] at clean
    · intro safe
      cases h : overlap a.2.arguments b.2.arguments with
      | none => simp [clash,compareHeads,descriptor,ordered,h]
      | some vs =>
        obtain ⟨⟨x,l⟩,⟨y,r⟩⟩ := overlap_sound h
        exact (ordered (safe vs ⟨a.1,a.2,x⟩ (by simp [select,l]) ⟨b.1,b.2,y⟩ (by simp [select,r]))).elim

theorem diagnosis (p : List Slot) :
    diagnose p=none ↔ p.Pairwise (fun a b => clash a b=none) := by
  exact (scan_clean compareHeads _).trans List.pairwise_map

abbrev Earlier (a b : Hit) := a.id < b.id

theorem all_inputs (p : List Slot) :
    diagnose p=none ↔ ∀ vs, (p.filterMap (select vs)).Pairwise Earlier := by
  rw [diagnosis]
  constructor
  · intro pairs vs
    exact pairs.filterMap _ (fun a b clean x l y r => (clean_pair a b).mp clean vs x l y r)
  · intro every
    apply List.pairwise_of_forall_sublist
    intro a b pair; apply (clean_pair a b).mpr
    intro vs x hx y hy
    have inOrder := (List.pairwise_filterMap.mp (every vs)).forall_sublist pair
    exact inOrder x hx y hy

theorem named_order (atoms : List Atom) (head : String) :
    (named atoms head).Pairwise (fun a b => a.1 < b.1) := by
  apply List.Pairwise.filter
  apply (Mettapedia.Util.StableCandidatePostings.ordinal_order atoms).filterMap
  intro a b earlier x hx y hy
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact earlier

private theorem source_order (as : List Atom) (h : String) (vs : List Atom) :
    (hits as h vs).Pairwise Earlier :=
  (named_order as h).filterMap _ (fun _ _ lt _ a _ b => by rw [Earlier,(cited a).1,(cited b).1]; exact lt)

/-- Exact for a permutation of this head's original occurrences.
Equal-looking RHSs and distinct successful bindings remain distinct. -/
theorem catalogue_iff (as : List Atom) (h : String) (p : List Slot) (checkedOrigins : p.Perm (named as h)) :
    diagnose p=none ↔ ∀ vs, p.filterMap (select vs)=hits as h vs := by
  rw [all_inputs]; constructor
  · intro order vs
    exact (checkedOrigins.filterMap (select vs)).eq_of_pairwise
      (fun a b _ _ l r => False.elim (Nat.lt_asymm l r)) (order vs) (source_order as h vs)
  · intro same vs; rw [same]; exact source_order as h vs

private theorem clash_witness {a b : Slot} {c : Conflict} (hit : clash a b=some c) :
    c.first=a.1 ∧ c.later=b.1 ∧ b.1≤a.1 ∧ Both a.2.arguments b.2.arguments c.arguments := by
  unfold clash compareHeads at hit; split at hit
  · cases hit
  · rename_i disorder
    obtain ⟨vs,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨rfl,rfl,Nat.le_of_not_gt disorder,overlap_sound h⟩

theorem conflict_pair {p : List Slot} {c} (bad : diagnose p=some c) :
    ∃ a b, [a,b].Sublist p ∧ c.first=a.1 ∧ c.later=b.1 ∧ b.1≤a.1 ∧ Both a.2.arguments b.2.arguments c.arguments := by
  induction p with
  | nil => cases bad
  | cons a rest ih =>
    cases h : rest.findSome? (clash a) with
    | none =>
      obtain ⟨x,y,pair,proof⟩ := ih (by simpa [diagnose_cons,h] using bad)
      exact ⟨x,y,pair.cons a,proof⟩
    | some w =>
      have eq : w=c := by simpa [diagnose_cons,h] using bad
      obtain ⟨b,mem,hit⟩ := List.exists_of_findSome?_eq_some h
      exact ⟨a,b,(List.singleton_sublist.mpr mem).cons_cons _,eq ▸ clash_witness hit⟩

theorem conflict_observable {as h p} {c : Conflict} (bad : diagnose p=some c) :
    p.filterMap (select c.arguments) ≠ hits as h c.arguments := by
  intro same
  obtain ⟨a,b,pair,_,_,inv,⟨x,hx⟩,⟨y,hy⟩⟩ := conflict_pair bad
  have observed := (List.pairwise_filterMap.mp (same ▸ source_order as h c.arguments)).forall_sublist pair
  have lt := observed ⟨a.1,a.2,x⟩ (by simp [select,hx]) ⟨b.1,b.2,y⟩ (by simp [select,hy])
  exact Nat.not_lt_of_ge inv lt

theorem conflict_ground {p : List Slot} {c : Conflict} (bad : diagnose p=some c) :
    Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (.expression c.arguments)=true := by
  induction p with
  | nil => cases bad
  | cons a rest ih =>
    cases h : rest.findSome? (clash a) with
    | none => exact ih (by simpa [diagnose_cons,h] using bad)
    | some w =>
      have eq : w=c := by simpa [diagnose_cons,h] using bad
      obtain ⟨b,_,hit⟩ := List.exists_of_findSome?_eq_some h
      unfold clash compareHeads at hit; split at hit
      · cases hit
      · obtain ⟨vs,shared,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact eq ▸ ValuePatternLanguage.witness_ground shared

theorem ground_catalogue_iff (as : List Atom) (h : String) (p : List Slot) (origins : p.Perm (named as h)) :
    diagnose p=none ↔ ∀ vs, Mettapedia.Languages.ProcessCalculi.MORK.isGroundAtom (.expression vs)=true →
      p.filterMap (select vs)=hits as h vs := by
  constructor
  · intro ok vs _; exact (catalogue_iff as h p origins).mp ok vs
  · intro agree
    cases bad : diagnose p with
    | none => rfl
    | some c => exact (conflict_observable bad (agree c.arguments (conflict_ground bad))).elim

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder

