module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofProfiles
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSupply

/-!
# Searching typed questions over arbitrary free assignments

A finite query reads a list of free names at their actual types.
It proposes a proof using the scoped search, reconstructs all local
formations and returns the proof at the original ambient context.
The context need not be finite, and the query need not know which
names will be inspected by the premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open scoped PatternEnumeration
open ContextualReduction (Judgment sourceDerivation)
open Control (SortedFrameSet SortedFramed)

namespace Question

variable (A : Stage) (j : Judgment) (x y : Pattern)

def restrict (keys : List String) : Question :=
  (profile j.free keys,j.ambient,j.input,j.output,x,y)

def answers (keys : List String) (depth level : Nat) :=
  (proofs A (restrict j x y keys) depth level).map (fun r => r.data.under j.free)

theorem generated (p : A.Visit) :
    (∃ keys depth level, p ∈ answers A j x y keys depth level) ↔
      p.question = j ∧ p.before = x ∧ p.after = y ∧ p.observed := by
  constructor
  · rintro ⟨keys,depth,level,found⟩
    obtain ⟨r,active,rfl⟩ := List.mem_map.mp found
    obtain ⟨w,_,typed⟩ := List.mem_flatMap.mp active
    obtain ⟨_,q,s,_,t⟩ :=
      (((restrict j x y keys).ask w).admitted r).mp ⟨level,typed⟩
    refine ⟨?_,s,t,?_⟩
    · change {r.data.question with free := j.free} = j
      rw [q]
      rfl
    · have eq : (r.data.under j.free).onNames keys = r.data := by
        unfold Stage.Visit.onNames Stage.Visit.under
        rw [q]
        simp only [ask,restrict,Record.Request.judgment,free_profile] at q ⊢
        rw [← q]
      exact (r.data.under j.free).lift (keys := keys) (eq.symm ▸ r.valid)
  · rintro ⟨rfl,rfl,rfl,active⟩
    obtain ⟨xs,ready⟩ := p.finite_iff.mp active
    let r : Record A := ⟨profile p.question.free xs,p.onNames xs,
      (free_profile ..).symm,ready xs (List.Subset.refl _)⟩
    obtain ⟨k,d,seen⟩ := covers r
    exact ⟨xs,d,k,List.mem_map.mpr ⟨r,seen d le_rfl,rfl⟩⟩

#print axioms generated

end Question

namespace Source

variable (d : Source) (j : Judgment) (x y : Pattern)

def solve (rank : Nat) : Option (Σ A : Stage, Stage.Visit A) := do
  let (s,keys,depth,level,i) ←
    (Encodable.decode rank : Option (Nat × List String × Nat × Nat × Nat))
  let A ← d.stage s
  let p ← (Question.answers A j x y keys depth level)[i]?
  return ⟨A,p⟩

theorem solve_iff {A : Stage} (p : A.Visit) :
    (∃ k, d.solve j x y k = some ⟨A,p⟩) ↔
      d.reads A ∧ p.question = j ∧ p.before = x ∧ p.after = y ∧ p.observed := by
  rw [← d.stage_iff,← Question.generated]
  constructor
  · rintro ⟨k,seen⟩
    unfold solve at seen
    obtain ⟨⟨s,keys,depth,level,i⟩,_,next⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨B,h,more⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨r,found,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact ⟨⟨_,h⟩,keys,depth,level,List.mem_of_getElem? found⟩
  · rintro ⟨⟨s,h⟩,keys,depth,level,mem⟩
    obtain ⟨i,len,found⟩ := List.mem_iff_getElem.mp mem
    exact ⟨Encodable.encode (s,keys,depth,level,i),by simp [solve,h,len,found]⟩

variable (A : Stage) (keep : ContextualReduction.Record A.entry.installation.receiver)

def yields (j : Judgment) (x y : Pattern) :=
  ∃ (k : Nat) (p : A.Visit), d.solve j x y k = some ⟨A,p⟩ ∧ keep j p.proof p.sites

theorem source_iff :
    d.yields A keep j x y ↔
      d.reads A ∧ sourceDerivation A.provider A.entry.installation.receiver
        A.entry.source keep j x y := by
  constructor
  · rintro ⟨k,p,seen,label⟩
    obtain ⟨typed,rfl,rfl,rfl,r,admitted,sites⟩ := (d.solve_iff ..).mp ⟨k,seen⟩
    exact ⟨typed,p.proof,r,admitted,by erw [sites];exact label⟩
  · rintro ⟨typed,w,r,admitted,label⟩
    let p : A.Visit := ⟨j,x,w,y,(TypedFirings.visits r).map
      (ModuleReplay.record A.entry.installation.receiver)⟩
    obtain ⟨k,found⟩ := (d.solve_iff j x y p).mpr ⟨typed,rfl,rfl,rfl,r,admitted,rfl⟩
    exact ⟨k,p,found,label⟩

theorem framed (frames : SortedFrameSet Judgment) (reading : d.reads A) :
    SortedFramed frames (d.yields A keep) j x y ↔
      SortedFramed frames (sourceDerivation A.provider A.entry.installation.receiver
        A.entry.source keep) j x y := by
  have eq : d.yields A keep = sourceDerivation A.provider A.entry.installation.receiver
      A.entry.source keep := by
    funext j x y
    exact propext ((d.source_iff j x y A keep).trans (and_iff_right reading))
  rw [eq]

#print axioms solve_iff
#print axioms source_iff
#print axioms framed

end Source
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
