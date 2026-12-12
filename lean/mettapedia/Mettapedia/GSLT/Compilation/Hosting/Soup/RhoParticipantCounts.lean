module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoRoundResidue
public import Mathlib.Data.Finset.Prod

/-! # Count compiled communication choices without identifying their outcomes

For a fixed closed redex the number of enabled participant pairs is the
product of the two source multiplicities. This is a count of choices at
entry, not a simultaneous round, a count of final states, or a probability. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation
open scoped Finset

def hits (s : State) (v : ReadValue) (p : Pattern) : Finset ℕ :=
  s.present.filter fun o => p = canonicalize (read (v o))

def pairs (s : State) (v : ReadValue) (r : GroundComm) : Finset (ℕ × ℕ) :=
  hits s v (input r.inputChannel r.body) ×ˢ hits s v (output r.outputChannel r.payload)

variable {s t : State} {P : RhoProcess} {v : ReadValue}

theorem selected_live {i j : ℕ} (sel : Selected s i j t) : i ∈ s.present ∧ j ∈ s.present := by
  obtain ⟨f,_,adm,eq,_⟩ := sel
  exact ⟨adm.2.1.taken_subset (List.mem_toFinset.mpr (eq ▸ List.mem_cons_self ..)),
    adm.2.1.taken_subset (List.mem_toFinset.mpr (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩

theorem selected_spent {i j : ℕ} (sel : Selected s i j t) : i ∉ t.present ∧ j ∉ t.present := by
  obtain ⟨f,_,adm,eq,rfl⟩ := sel
  have consumes : ∀ o ∈ f.selection.taken, o ∉ (f.result knowledge s).present := by
    intro o inside after_
    have old := adm.2.1.taken_subset (List.mem_toFinset.mpr inside)
    rw [result_present_eq] at after_
    rcases Finset.mem_union.mp after_ with kept | made_
    · exact (Finset.mem_sdiff.mp kept).2 (List.mem_toFinset.mpr inside)
    · exact Finset.disjoint_left.mp adm.2.1.fresh made_ old
  rw [eq] at consumes
  exact ⟨consumes _ (by simp), consumes _ (by simp)⟩

theorem competing {i j k : ℕ} (sel : Selected s i j t) :
    ¬ ∃ u, Selected t i k u := fun ⟨_,second⟩ => (selected_spent sel).1 (selected_live second).1

theorem hits_count (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (p : Pattern) : (hits s v p).card = (fromProcess P).1.count p := by
  rw [← rep.inventory_eq,inventory_heated rep.closed hot,Multiset.count_map]
  rfl

theorem pairs_count (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (r : GroundComm) : (pairs s v r).card =
      (fromProcess P).1.count (input r.inputChannel r.body) *
      (fromProcess P).1.count (output r.outputChannel r.payload) := by
  rw [pairs,Finset.card_product,hits_count rep hot,hits_count rep hot]

theorem pairs_ready (hot : ∀ o ∈ s.present, spine (v o) = 0) (r : GroundComm) (i j : ℕ) :
    (i,j) ∈ pairs s v r ↔ Ready s v ⟨i,j,r⟩ := by
  simp only [pairs,Finset.mem_product,hits,Finset.mem_filter]
  constructor
  · rintro ⟨⟨mi,ri⟩,mj,rj⟩
    refine ⟨mi,mj,?_,hot _ mi,hot _ mj,ri.symm,rj.symm⟩
    change i ≠ j
    rintro rfl
    have clash := ri.trans rj.symm
    simp [input,output] at clash
  · intro rd
    exact ⟨⟨rd.receiver_mem,rd.receiver_read.symm⟩,rd.sender_mem,rd.sender_read.symm⟩

theorem pairs_exact (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (r : GroundComm) (i j : ℕ) : (i,j) ∈ pairs s v r ↔
      (∃ t, Selected s i j t) ∧ canonicalize (read (v i)) = input r.inputChannel r.body ∧
        canonicalize (read (v j)) = output r.outputChannel r.payload := by
  constructor
  · intro h
    obtain rd := (pairs_ready hot r i j).mp h
    exact ⟨ready_fires rep rd,rd.receiver_read,rd.sender_read⟩
  · rintro ⟨⟨_,sel⟩,ri,rj⟩
    obtain ⟨mi,mj⟩ := selected_live sel
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mi,ri.symm⟩,Finset.mem_filter.mpr ⟨mj,rj.symm⟩⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
