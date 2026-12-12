module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAgreement
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment

/-! # Batch oracle for incremental callable-head comparison
The oracle collects the complete constraints and constructs permutations
by swaps. It does not access either incremental dictionary. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaFrameAlignmentReference
open Mettapedia.Logic.LP
open Mettapedia.Util.IncrementalNameAlignment
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Languages.MeTTa.PeTTa
open ClauseHeadFrameAlignment
open IntrinsicTypeFacts (TypeTerm signature)
variable {C : Type} [DecidableEq C]

def possible (rules : Links Nat) : Bool :=
  let ds := rules.eraseDups
  (NameAlignment.align ∅ (ds.map Prod.fst) (ds.map Prod.snd)).isSome

theorem possible_iff (rules : Links Nat) :
    possible rules = true ↔ ∃ p : Equiv.Perm Nat, Obeys p rules := by
  rw [possible,NameAlignment.exact_alignment]
  apply exists_congr
  intro p
  simp only [NameAlignment.Fixes,Finset.notMem_empty,false_implies,implies_true,and_true,List.map_map,List.map_inj_left]
  constructor
  · intro h a b mem; exact h (a,b) (List.mem_eraseDups.mpr mem)
  · intro h; rintro ⟨a,b⟩ mem; exact h a b (List.mem_eraseDups.mp mem)

def constraints : List (Packet C) → List (Packet C) → Option (Links Nat × Links Nat)
  | [],[] => some ([],[])
  | a::xs,b::ys => do
    if a.terms.label ≠ b.terms.label then none else
    let ns ← IncrementalVariantMatching.requirements a.terms.fields b.terms.fields
    let cs ← groupLinks [a.lineage] [b.lineage]
    let (vs,ks) ← constraints xs ys
    return (ns++vs,cs++ks)
  | _,_ => none

theorem collected_iff (v k : Equiv.Perm Nat) (xs ys : List (Packet C)) :
    List.Forall₂ (same v k) xs ys ↔ ∃ ns cs, constraints xs ys = some (ns,cs) ∧ Obeys v ns ∧ Obeys k cs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [constraints,Obeys]
  | cons a xs ih =>
    cases ys with
    | nil => simp [constraints]
    | cons b ys =>
      rw [List.forall₂_cons,ih ys]
      constructor
      · rintro ⟨⟨⟨label,trees⟩,frames⟩,rest⟩
        obtain ⟨vs,ks,tail,hv,hk⟩ := rest
        obtain ⟨ns,n⟩ := Option.isSome_iff_exists.mp (trees ▸ IncrementalVariantMatching.collect_of_action a.terms.fields v)
        have g := group_collects k [a.lineage]
        rw [List.map_cons,List.map_nil,frames] at g
        obtain ⟨cs,c⟩ := Option.isSome_iff_exists.mp g
        exact ⟨ns++vs,cs++ks,by simp [constraints,label,n,c,tail],
          (obey_append ..).mpr ⟨(IncrementalVariantMatching.forces _ _ _ n v).mpr trees,hv⟩,
          (obey_append ..).mpr ⟨(group_forces c k).mpr (by simp [frames]),hk⟩⟩
      · rintro ⟨ns,cs,ok,hv,hk⟩
        by_cases label : a.terms.label = b.terms.label
        · cases n : IncrementalVariantMatching.requirements a.terms.fields b.terms.fields <;>
            cases c : groupLinks [a.lineage] [b.lineage] <;> cases t : constraints xs ys <;>
            simp [constraints,label,n,c,t] at ok
          obtain ⟨rfl,rfl⟩ := ok
          obtain ⟨nv,vs⟩ := (obey_append ..).mp hv
          obtain ⟨nc,ks⟩ := (obey_append ..).mp hk
          exact ⟨⟨⟨label,(IncrementalVariantMatching.forces _ _ _ n v).mp nv⟩,by simpa using (group_forces c k).mp nc⟩,
            ⟨_,_,rfl,vs,ks⟩⟩
        · simp [constraints,label] at ok

def reference (vs cs : Links Nat) (xs ys : List (Packet C)) : Bool :=
  match constraints xs ys with
  | none => false
  | some (ns,ks) => possible (vs++ns) && possible (cs++ks)

theorem differential {s : State} {vs cs : Links Nat} (old : Known s vs cs) (xs ys : List (Packet C)) :
    (scan s xs ys).isSome = reference vs cs xs ys := by
  apply Bool.eq_iff_iff.mpr
  rw [scan_iff old]
  cases h : constraints xs ys with
  | none =>
    simp [reference,h]
    intro v k _ _ same_
    obtain ⟨_,_,bad,_,_⟩ := (collected_iff ..).mp same_
    rw [h] at bad; cases bad
  | some pair =>
    rcases pair with ⟨ns,ks⟩
    simp only [reference,h,Bool.and_eq_true,possible_iff,obey_append]
    constructor
    · rintro ⟨v,k,a,b,agree⟩
      obtain ⟨_,_,also,c,d⟩ := (collected_iff ..).mp agree
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (also.symm.trans h))
      exact ⟨⟨v,a,c⟩,⟨k,b,d⟩⟩
    · rintro ⟨⟨v,a,c⟩,⟨k,b,d⟩⟩
      exact ⟨v,k,a,b,(collected_iff ..).mpr ⟨_,_,h,c,d⟩⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaFrameAlignmentReference

