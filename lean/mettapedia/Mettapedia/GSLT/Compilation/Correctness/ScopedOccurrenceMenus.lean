module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality
public import Mettapedia.GSLT.Control.StagedOccurrenceMenus

/-!
# Finite menus for the public scoped step

A premise-only input can first be supplied at a level greater than
the depth of the eventual derivation. Accumulate discoveries by level
and retain the first copy of each full witness. Different proofs of
the same transition remain available to history-sensitive policies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences

open Quiver
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open HistoryResolver ScopedSearch

structure Subject (l : LanguageDef.Source) (env : Engine.RelationEnv := .empty) where
  term : Pattern

instance {l : LanguageDef.Source} {env : Engine.RelationEnv} : Quiver (Subject l env) where
  Hom s t := {w : Witness // StepValid env l s.term w t.term}

local instance : DecidableEq Witness := witnessEq

variable {l : LanguageDef.Source} {env : Engine.RelationEnv}

def byLevel (hints : List Pattern) (s : Subject l env) (n : Nat) : List (Witness × Pattern) :=
  ((List.range (n + 1)).flatMap fun k => steps env l k s.term hints).eraseDups

theorem mem_byLevel {hints} {s : Subject l env} {n w t} :
    (w,t) ∈ byLevel hints s n ↔ ∃ k ≤ n, (w,t) ∈ steps env l k s.term hints := by
  simp only [byLevel, List.mem_eraseDups, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff]

theorem once (hints : List Pattern) (s : Subject l env) (n : Nat) : (byLevel hints s n).Nodup :=
  List.nodup_eraseDups _

theorem valid {hints} {s : Subject l env} {n w t} (seen : (w,t) ∈ byLevel hints s n) :
    StepValid env l s.term w t := by
  obtain ⟨k,_,found⟩ := mem_byLevel.mp seen
  exact steps_sound env l found

def menu (hints : List Pattern) (n : Nat) : Menu (Subject l env) := fun s =>
  (byLevel hints s n).attach.map fun ⟨⟨w,t⟩, seen⟩ => ⟨⟨t⟩, ⟨w, valid seen⟩⟩

theorem offered {hints : List Pattern} (n : Nat) {s t : Subject l env} (e : s ⟶ t) :
    ⟨t,e⟩ ∈ menu hints n s ↔ (Subtype.val e,t.term) ∈ byLevel hints s n := by
  constructor
  · intro found
    obtain ⟨⟨⟨w, result⟩, seen⟩, _, issued⟩ := List.mem_map.mp found
    cases issued
    exact seen
  · rcases t with ⟨t⟩
    rcases e with ⟨w, _⟩
    intro bound
    let entry : {a // a ∈ byLevel hints s n} := ⟨(w,t), bound⟩
    exact List.mem_map.mpr ⟨entry, List.mem_attach .., rfl⟩

theorem stable {hints : List Pattern} (s : Subject l env) {i j : Nat} (le : i ≤ j) :
    menu hints i s ⊆ menu hints j s := by
  rintro ⟨_, e⟩ seen
  obtain ⟨k,hk,hit⟩ := mem_byLevel.mp ((offered i e).mp seen)
  exact (offered j e).mpr (mem_byLevel.mpr ⟨k,hk.trans le,hit⟩)

theorem eventual (hints : List Pattern) {s t : Subject l env} (e : s ⟶ t) : ∃ n, ⟨t,e⟩ ∈ menu hints n s := by
  obtain ⟨k,hit⟩ := (step_iff env l hints).mp (Subtype.property e)
  exact ⟨k, (offered k e).mpr (mem_byLevel.mpr ⟨k,le_rfl,hit⟩)⟩

theorem exhausted {hints} {s t : Subject l env} {n : Nat} (done : completeAt env l n s.term hints)
    (e : s ⟶ t) : ⟨t,e⟩ ∈ menu hints n s :=
  (offered n e).mpr (mem_byLevel.mpr ⟨n,le_rfl,steps_complete env l done (Subtype.property e)⟩)

/-- A suspended enumeration retains its complete prefix. The indexing
prevents an answer from another environment or query being reused. -/
structure Cursor (hints : List Pattern) (s : Subject l env) where
  level : Nat
  rows : List (Witness × Pattern)
  history : rows = byLevel hints s level

namespace Cursor

variable {hints : List Pattern} {s : Subject l env} (c : Cursor hints s)

def start (hints : List Pattern) (s : Subject l env) : Cursor hints s :=
  ⟨0, byLevel hints s 0, rfl⟩

/-- Only the next bound is run. Old answers, including a proof also
found by a different proposal, are not published a second time. -/
def batch : List (Witness × Pattern) :=
  ((steps env l (c.level + 1) s.term hints).removeAll c.rows).eraseDups

theorem batch_iff {w t} :
    (w,t) ∈ c.batch ↔
      (w,t) ∈ steps env l (c.level + 1) s.term hints ∧ (w,t) ∉ c.rows := by
  simp [batch,List.removeAll]

theorem extend : c.rows ++ c.batch = byLevel hints s (c.level + 1) := by
  rw [byLevel, List.range_succ, List.flatMap_append, List.eraseDups_append]
  simp [batch,c.history,byLevel,List.removeAll]

def next : Cursor hints s :=
  ⟨c.level + 1, c.rows ++ c.batch, c.extend⟩

def resume : Nat → Cursor hints s
  | 0 => c
  | n+1 => (resume n).next

theorem resume_add (i j : Nat) : c.resume (i+j) = (c.resume i).resume j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,resume,ih,resume]

theorem level_resume (k : Nat) : (c.resume k).level = c.level + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [resume,next,ih,Nat.add_succ]

theorem resume_eq (k : Nat) : (c.resume k).rows = byLevel hints s (c.level+k) := by
  rw [(c.resume k).history, level_resume]

theorem resume_prefix (k : Nat) : c.rows <+: (c.resume k).rows := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih => exact ih.trans ⟨_,rfl⟩

theorem found {w t} :
    StepValid env l s.term w t ↔ ∃ k, (w,t) ∈ (c.resume k).rows := by
  constructor
  · intro step
    obtain ⟨k,seen⟩ := (step_iff env l hints).mp step
    exact ⟨k,by rw [resume_eq]; exact mem_byLevel.mpr ⟨k,by omega,seen⟩⟩
  · rintro ⟨k,seen⟩
    rw [resume_eq] at seen
    exact valid seen

/-- Completion is a certificate about all later bounds. An empty
batch alone supplies no such evidence. -/
theorem finished (done : completeAt env l c.level s.term hints) (k : Nat) :
    (c.resume k).rows = c.rows := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have empty : (c.resume k).batch = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨w,t⟩ hit
      obtain ⟨seen,missing⟩ := ((c.resume k).batch_iff).mp hit
      rw [ih,c.history] at missing
      exact missing (mem_byLevel.mpr ⟨_,le_rfl,steps_complete env l done (steps_sound env l seen)⟩)
    simp only [resume,next,empty,ih,List.append_nil]

#print axioms resume_add
#print axioms resume_prefix
#print axioms found
#print axioms finished

end Cursor

#print axioms valid
#print axioms stable
#print axioms eventual
#print axioms exhausted

end Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences
