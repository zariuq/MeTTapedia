module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentComposition
public import Mettapedia.GSLT.Compilation.Correctness.ContextualBaseChange

/-!
# One open derivation for each interpreted inference

An open derivation in the rule's own frame specializes to any instance,
in any context of hypotheses. This is stable under further interpretation.
Admissibility restricted to closed consequences is weaker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompilation

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment generator)
open Hosting.Premises (ContextualInference)
open TheoryMaps (TheoryMap JudgmentMap)

variable {S T U : Signature} {X Y Z : Type}
  {a : X → List (MetaArity S)} {b : Y → List (MetaArity T)} {c : Z → List (MetaArity U)}
  {G : Presentation a} {H : Presentation b} {K : Presentation c}

/-- A derivation with exactly the rule's own premises available. -/
abbrev OpenProof (G : Presentation a) (r : ContextualInference a) :=
  Under G (fun x => x.1 ∈ r.premises) r.conclusion

theorem open_iff {r : ContextualInference a} : OpenProof G r ↔ DerivedRule G r := by
  constructor
  · intro proof B σ Γ children
    let map := source.map (ContextualBaseChange.reindex G σ)
    exact map.derives (Γ := fun x => x.1 ∈ r.premises) (Δ := Γ)
      (fun p member => children p.1 member) proof
  · intro rule
    have id : ∀ j : Judgment a r.frame, j.instantiate (generator r.frame.arity) = j :=
      ContextualBaseChange.identity
    have proof := rule r.frame (generator r.frame.arity) (fun x => x.1 ∈ r.premises)
      (fun p mem => by rw [id]; exact .hyp mem)
    rw [id] at proof
    exact proof

theorem at_site (G : Presentation a) (i : G.Site) : OpenProof G (G.rule i) :=
  open_iff.mpr (primitive G i)

/-- A proof of an inference in the source theory is transported with
its hypotheses under any interpretation of the primitive inferences. -/
theorem carried (f : JudgmentMap a b)
    (rules : ∀ i, OpenProof H (f.inference (G.rule i)))
    {r : ContextualInference a} (proof : OpenProof G r) :
    OpenProof H (f.inference r) := by
  let map := source.map (onRules (G := G) (H := H) f r.frame
    (fun i => open_iff.mp (rules i)))
  exact map.derives (Γ := fun x => x.1 ∈ r.premises) (Δ := fun x => x.1 ∈ (f.inference r).premises)
    (fun p member => .hyp (List.mem_map_of_mem member)) proof

theorem comp_proof (f : JudgmentMap a b) (g : JudgmentMap b c)
    (first : ∀ i, OpenProof H (f.inference (G.rule i)))
    (second : ∀ j, OpenProof K (g.inference (H.rule j))) (i : G.Site) :
    OpenProof K ((f.comp g).inference (G.rule i)) := by
  rw [← f.inference_comp g]
  exact carried g second (first i)

/-- The closed reading of a relative interpretation. -/
def forgetHypotheses (f : JudgmentMap a b)
    (rules : ∀ i, OpenProof H (f.inference (G.rule i))) : TheoryMap G H :=
  asTheoryMap f (fun i => open_iff.mp (rules i))

#print axioms open_iff
#print axioms comp_proof

end Mettapedia.GSLT.Compilation.Correctness.IndCompilation
