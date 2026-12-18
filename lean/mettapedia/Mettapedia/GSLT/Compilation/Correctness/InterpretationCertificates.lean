module

public import Mettapedia.GSLT.Compilation.Correctness.OpenPresentationSearch
public import Mettapedia.GSLT.Compilation.Correctness.ComparisonOfInterpretations

/-!
# Certifying proposed interpretations of contextual languages

An interpretation provides one actual open proof in the target per
source rule. The input to each proof is the interpreted rule with its
original parameter frame. No specializations of the hypotheses are
installed. A certificate can reuse an earlier consequence in the same
graph as many times as it needs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ContextualEnumeration (Slots)
open ListedRepresentatives (ranks ranks_onto)
open TheoryMaps (JudgmentMap)

variable {A B : ContextualPresentation}

/-- Enumerate exactly once, in any chosen order. -/
structure Numbering (X : Type) where
  count : Nat
  item : Fin count ≃ X

/-- A proposed action independent of proof search. -/
structure Candidate (A B : ContextualPresentation) where
  forms : JudgmentMap A.arity B.arity
  assign : Assignment (forms.frame A.frame).arity B.frame.arity

def underlying (f : A ⟶ B) : Candidate A B := ⟨f.forms,f.assign⟩

theorem underlying_injective : Function.Injective (underlying (A := A) (B := B)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  cases h
  rfl

namespace Candidate

variable (f : Candidate A B)

/-- A role for each source site, retaining the entire source frame. -/
abbrev image (i : A.rules.Site) := f.forms.inference (A.rules.rule i)
abbrev localTheory (i : A.rules.Site) := ofTheory B.rules (f.image i).frame

theorem evidence_iff (i : A.rules.Site) :
    Open.Witness (f.localTheory i) (f.image i).premises (f.image i).conclusion ↔
      IndCompilation.OpenProof B.rules (f.image i) := by
  rw [Open.witness_iff]
  have hypotheses :
      (fun x : (f.localTheory i).Fact × Unit => x ∈ Open.inputs (f.localTheory i) (f.image i).premises) =
      fun x => x.1 ∈ (f.image i).premises := by
    funext x
    obtain ⟨x,⟨⟩⟩ := x
    simp [Open.inputs]
  exact Iff.of_eq (congrArg (fun context =>
    (f.localTheory i).stage.source.Derives context ((f.image i).conclusion,())) hypotheses)

variable (enumerate : ∀ i, Enumeration (f.localTheory i))

def checkAt (i : A.rules.Site) (n : Nat) : Bool :=
  (Encodable.decode n : Option PresentationSearch.Code).any
    ((enumerate i).check (f.image i).premises (f.image i).conclusion)

theorem checkAt_iff (i : A.rules.Site) :
    (∃ n, f.checkAt enumerate i n = true) ↔ IndCompilation.OpenProof B.rules (f.image i) := by
  rw [← evidence_iff, ← (enumerate i).certificate_iff]
  constructor
  · rintro ⟨n,ok⟩
    unfold checkAt at ok
    cases got : (Encodable.decode n : Option PresentationSearch.Code) with
    | none => rw [got] at ok; contradiction
    | some code => rw [got] at ok; exact ⟨code,ok⟩
  · rintro ⟨code,h⟩
    refine ⟨Encodable.encode code,?_⟩
    unfold checkAt
    rw [Encodable.encodek]
    exact h

/-- For infinitely many source sites the certificate bound can depend
on the site. This is a characterization of the whole interpretation. -/
theorem pointwise :
    (∀ i, ∃ n, f.checkAt enumerate i n = true) ↔
      ∃ g : A ⟶ B, underlying g = f := by
  constructor
  · intro proofs
    exact ⟨⟨f.forms,fun i => (f.checkAt_iff enumerate i).mp (proofs i),f.assign⟩,rfl⟩
  · rintro ⟨g,eq⟩ i
    apply (f.checkAt_iff enumerate i).mpr
    subst f
    exact g.proof i

variable (sites : Numbering A.rules.Site)

def check (n : Nat) : Bool :=
  (List.finRange sites.count).all fun j => f.checkAt enumerate (sites.item j) (ranks sites.count n j)

theorem verified {n : Nat} (hit : f.check enumerate sites n = true) (i : A.rules.Site) :
    IndCompilation.OpenProof B.rules (f.image i) := by
  apply (f.checkAt_iff enumerate i).mp
  obtain ⟨j,rfl⟩ := sites.item.surjective i
  exact ⟨ranks _ n j,List.all_eq_true.mp hit j (List.mem_finRange j)⟩

def certify (n : Nat) : Option (A ⟶ B) :=
  if verified : f.check enumerate sites n = true then
    some ⟨f.forms,f.verified enumerate sites verified,f.assign⟩
  else none

/-- A returned map contains a proof that every source rule is realized.
The proof graph can be reconstructed from the same natural number. -/
theorem certify_iff (g : A ⟶ B) :
    (∃ n, f.certify enumerate sites n = some g) ↔ underlying g = f := by
  constructor
  · rintro ⟨n,hit⟩
    unfold certify at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      rfl
    · contradiction
  · intro eq
    choose bounds enough using (f.pointwise enumerate).mpr ⟨g,eq⟩
    obtain ⟨n,numbers⟩ := ranks_onto sites.count (fun j => bounds (sites.item j))
    have hit : f.check enumerate sites n = true := by
      exact List.all_eq_true.mpr (fun j _ => by rw [numbers]; exact enough _)
    refine ⟨n,?_⟩
    unfold certify
    rw [dite_eq_left hit]
    exact congrArg some (underlying_injective eq.symm)

end Candidate

#print axioms Candidate.pointwise
#print axioms Candidate.certify_iff

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
