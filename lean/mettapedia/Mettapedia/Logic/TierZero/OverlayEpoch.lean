module

public import Mettapedia.Logic.TierZero.DependencyPublication

/-! # Validating a read through a finite overlay chain

Each dependency contributes its prefix stamp and, for full reads, its module
stamp. A relevant write takes its stamp from the shared supply. Consequently
the maximum over all captured dependencies detects any intervening write,
including one which restores the previous rows. Zero denotes the empty
footprint; the all-ones machine word is reserved for invalid chains. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.OverlayEpoch

structure Snapshot (I V : Type*) where
  latest : Nat
  entry : I → Nat × V
  issued : ∀ i, (entry i).1 ≤ latest

def high (s : Snapshot I V) (ports : List I) : Nat :=
  ports.foldr (fun i m => max (s.entry i).1 m) 0

def update (s : Snapshot I V) (changes : I → Option V) : Snapshot I V where
  latest := s.latest+1
  entry i := match changes i with
    | none => s.entry i
    | some v => (s.latest+1,v)
  issued i := by cases changes i <;> simp; exact (s.issued i).trans (Nat.le_succ _)

theorem high_bounded (s : Snapshot I V) (ks : List I) : high s ks ≤ s.latest := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons i is ih => exact max_le (s.issued i) ih

theorem member_le_high (s : Snapshot I V) {i : I} (ks : List I) (mem : i ∈ ks) :
    (s.entry i).1 ≤ high s ks := by
  induction ks with
  | nil => simp at mem
  | cons k ks ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact le_max_left ..
    · exact (ih m).trans (le_max_right ..)

theorem high_ext (s t : Snapshot I V) (ks : List I) (same : ∀ i ∈ ks, (s.entry i).1 = (t.entry i).1) :
    high s ks = high t ks := by
  induction ks with
  | nil => rfl
  | cons i is ih =>
    change max _ (high s is) = max _ (high t is)
    rw [same i List.mem_cons_self,ih (fun _ m => same _ (List.mem_cons_of_mem _ m))]

/-- Every allocated epoch fits strictly below the sentinel used by native readers. -/
def Writes (s t : Snapshot I V) := s.latest+1 < 2^64-1 ∧ ∃ edits, t = update s edits

private theorem update_cut (s : Snapshot I V) (ks : List I) (edits : I → Option V) :
    (∀ i ∈ ks, s.entry i = (update s edits).entry i) ∨ high s ks < high (update s edits) ks := by
  classical
  by_cases dirty : ∃ i ∈ ks, (edits i).isSome
  · obtain ⟨i,mem,hit⟩ := dirty
    cases h : edits i with
    | none => simp [h] at hit
    | some v =>
      right
      have m := member_le_high (update s edits) ks mem
      have raised : s.latest + 1 ≤ high (update s edits) ks := by
        calc _ = ((update s edits).entry i).1 := by simp [update,h]
             _ ≤ _ := m
      exact lt_of_le_of_lt (high_bounded s ks) raised
  · left
    intro i mem
    cases h : edits i with
    | none => simp [update,h]
    | some v => exact (dirty ⟨i,mem,by simp [h]⟩).elim

theorem history_cut (s t : Snapshot I V) (ks : List I) (h : Relation.ReflTransGen Writes s t) :
    (∀ i ∈ ks, s.entry i = t.entry i) ∨ high s ks < high t ks := by
  induction h with
  | refl => exact .inl (by simp)
  | @tail mid last _ step ih =>
    obtain ⟨_,edits,rfl⟩ := step
    rcases update_cut mid ks edits with all | raised
    · rcases ih with prev | lt
      · exact .inl (fun i m => (prev i m).trans (all i m))
      · exact .inr (lt_of_lt_of_eq lt (high_ext mid (update mid edits) ks (fun i m => congrArg Prod.fst (all i m))))
    · rcases ih with prev | lt
      · exact .inr (lt_of_eq_of_lt (high_ext s mid ks (fun i m => congrArg Prod.fst (prev i m))) raised)
      · exact .inr (lt.trans raised)

def observe (s : Snapshot I V) (ks : List I) : Option UInt64 :=
  if high s ks < 2^64-1 then some (UInt64.ofNat (high s ks)) else none

/-- At successful, bounded cuts, agreement of the physical word is equivalent
to agreement at every observed port, including the value at that port. -/
theorem word_iff_footprint (s t : Snapshot I V) (ks : List I)
    (h : Relation.ReflTransGen Writes s t) (valid : s.latest < 2^64-1) :
    observe s ks = observe t ks ↔ ∀ i ∈ ks, s.entry i = t.entry i := by
  constructor
  · intro eq
    rcases history_cut s t ks h with yes | lt
    · exact yes
    · have a := (high_bounded s ks).trans_lt valid
      by_cases b : high t ks < 2^64-1
      · unfold observe at eq
        rw [ite_eq_left a,ite_eq_left b] at eq
        have v := congrArg UInt64.toNat (Option.some.inj eq)
        have av : high s ks < UInt64.size := by change high s ks < 2^64; omega
        have bv : high t ks < UInt64.size := by change high t ks < 2^64; omega
        rw [UInt64.toNat_ofNat_of_lt' av,UInt64.toNat_ofNat_of_lt' bv] at v
        omega
      · unfold observe at eq
        rw [ite_eq_left a,ite_eq_right b] at eq
        contradiction
  · intro agreed
    rw [observe,observe,high_ext s t ks (fun i m => congrArg Prod.fst (agreed i m))]

/-- With separate local counters, a larger unchanged stamp can hide a write. -/
theorem local_counters_miss_write : max 5 0 = max 5 1 ∧ (0 : Nat) ≠ 1 := by decide

#print axioms word_iff_footprint

end Mettapedia.Logic.TierZero.OverlayEpoch
