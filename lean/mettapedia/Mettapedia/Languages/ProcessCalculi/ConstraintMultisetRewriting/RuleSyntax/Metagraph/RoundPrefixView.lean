module

meta import Mettapedia.Tools.ExposedRepr
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundCheck
public import Mettapedia.Util.ListBuckets

/-! # Entry selections and current observations inside a serial round
A selected port names an original occurrence. A later make, even of the
same value, cannot resurrect that selection. Guards see all still-present
occurrences plus the makes of the preceding prefix. They resolve the
surviving raw values under the current solution, not an earlier solution. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixView
variable {I A : Type} [DecidableEq I]

abbrev Entries (I A : Type) := List (I × A)

structure Live (I A : Type) where
  original : Entries I A
  born : List A
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixView.Live

structure Delta (I A : Type) where
  gone : Finset I
  made : List A
  deriving DecidableEq

structure Firing (I A : Type) where
  takes : List I
  reads : List I
  makes : List A
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixView.Firing

def keep (gone : Finset I) (xs : Entries I A) := xs.filter fun x => decide (x.1 ∉ gone)

def materialize (base : Entries I A) (d : Delta I A) : Live I A := ⟨keep d.gone base,d.made⟩

def empty : Delta I A := ⟨∅,[]⟩

theorem entry (base : Entries I A) : materialize base empty = ⟨base,[]⟩ := by
  simp [materialize,empty,keep]

def selectable (f : Firing I A) (present : I → Bool) :=
  decide f.takes.Nodup && (f.takes++f.reads).all present && f.reads.all (fun i => decide (i ∉ f.takes))

def fullPresent (live : Live I A) (i : I) := decide (i ∈ live.original.map Prod.fst)
def prefixPresent (base : Entries I A) (d : Delta I A) (i : I) := decide (i ∈ base.map Prod.fst ∧ i ∉ d.gone)

theorem present_exact (base : Entries I A) (d : Delta I A) (i : I) :
    fullPresent (materialize base d) i = prefixPresent base d i := by
  have rel : i ∈ (materialize base d).original.map Prod.fst ↔ i ∈ base.map Prod.fst ∧ i ∉ d.gone := by
    simp only [materialize,keep,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨⟨j,a⟩,⟨found,active⟩,rfl⟩; exact ⟨⟨_,found,rfl⟩,of_decide_eq_true active⟩
    · rintro ⟨⟨⟨j,a⟩,found,rfl⟩,active⟩; exact ⟨_,⟨found,decide_eq_true active⟩,rfl⟩
  unfold fullPresent prefixPresent; exact decide_eq_decide.mpr rel

def fullWrite (live : Live I A) (f : Firing I A) : Live I A := ⟨keep f.takes.toFinset live.original,live.born++f.makes⟩
def prefixWrite (d : Delta I A) (f : Firing I A) : Delta I A := ⟨d.gone ∪ f.takes.toFinset,d.made++f.makes⟩

theorem write_exact (base : Entries I A) (d : Delta I A) (f : Firing I A) :
    materialize base (prefixWrite d f) = fullWrite (materialize base d) f := by
  unfold materialize fullWrite prefixWrite; congr 1; unfold keep; rw [List.filter_filter]
  apply List.filter_congr; intro x _; apply Bool.eq_iff_iff.mpr; simp [and_comm]

/-- Comparison is on full tagged matches, even if a particular guard only
uses their number. Right tags number makes in prefix order, before filtering. -/
def scan (q : A → Bool) (live : Live I A) : List ((I ⊕ Nat) × A) :=
  (live.original.filter (fun x => q x.2)).map (fun x => (Sum.inl x.1,x.2)) ++
    (live.born.zipIdx.filter (fun x => q x.1)).map (fun x => (Sum.inr x.2,x.1))

/-- Slot zero is the fallback bucket for atoms with no static key. Slots
one through n contain occurrences with a known key; collisions are allowed. -/
def slot {n : Nat} (key : A → Option (Fin n)) (x : I × A) : Nat :=
  ((key x.2).map (fun k => k.val+1)).getD 0

def prepare {n : Nat} (key : A → Option (Fin n)) (base : Entries I A) :=
  Mettapedia.Util.ListBuckets.build (slot (I := I) key) (n+1) base

def bucket (table : Array (List (I × A))) (i : Nat) := table[i]?.getD []

omit [DecidableEq I] in
theorem bucket_exact {n : Nat} (key : A → Option (Fin n)) (base : Entries I A) (i : Fin (n+1)) :
    bucket (prepare key base) i = base.filter (fun x => slot key x == i.val) := by
  simp [bucket,prepare,Mettapedia.Util.ListBuckets.build_eq,i.isLt]

def probe {n : Nat} (table : Array (List (I × A))) (k : Fin n) (q : A → Bool) (d : Delta I A) :=
  scan q (⟨keep d.gone (bucket table (k.val+1) ++ bucket table 0),d.made⟩ : Live I A)

/-- A matching original occurrence must be in the requested bucket or
in the fallback bucket. The final match is always checked. -/
def Covers {n : Nat} (key : A → Option (Fin n)) (k : Fin n) (q : A → Bool) (base : Entries I A) : Prop :=
  ∀ x ∈ base, q x.2 = true → key x.2 = some k ∨ key x.2 = none

private theorem split_hits {n : Nat} (key : A → Option (Fin n)) (k : Fin n) (q : A → Bool) (base : Entries I A)
    (cover : Covers key k q base) (gone : Finset I) :
    ((keep gone ((base.filter (fun x => slot key x == k.val+1)) ++ base.filter (fun x => slot key x == 0))).filter
      (fun x => q x.2)).Perm ((keep gone base).filter (fun x => q x.2)) := by
  let hit := fun (x : I × A) => decide (x.1 ∉ gone) && q x.2
  have two : ((base.filter hit).filter (fun x => slot key x == k.val+1) ++
      (base.filter hit).filter (fun x => !(slot key x == k.val+1))).Perm (base.filter hit) := List.filter_append_perm _ _
  have loose : (base.filter hit).filter (fun x => slot key x == 0) =
      (base.filter hit).filter (fun x => !(slot key x == k.val+1)) := by
    apply List.filter_congr
    intro x h
    obtain ⟨hx,pass⟩ := List.mem_filter.mp h
    rcases cover x hx (Bool.and_eq_true_iff.mp pass).2 with tag|no
    · simp [slot,tag]
    · simp [slot,no]
  rw [← loose] at two
  simpa only [keep,List.filter_append,List.filter_filter,hit,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm] using two

theorem probe_exact {n : Nat} (key : A → Option (Fin n)) (base : Entries I A) (k : Fin n) (q : A → Bool)
    (d : Delta I A) (cover : Covers key k q base) :
    (probe (prepare key base) k q d).Perm (scan q (materialize base d)) := by
  unfold probe scan materialize
  rw [bucket_exact key base ⟨k.val+1,by omega⟩,bucket_exact key base ⟨0,by omega⟩]
  exact ((split_hits key k q base cover d.gone).map _).append_right _

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixView
