module

public import Mettapedia.GSLT.Compilation.Correctness.IndWeights

/-!
# Two copies of one proof, two alternative sources

A qualitative answer does not count its sources: one derivation of a step or two derivations
of steps both make `dia top` true. The weighted observations count them. Their edges are
derivations, and a threshold test reads a finite *set* of edges (`WeightedSpan.Reaches`).

* **With unit weights, reaching at least `n` is having `n` distinct edges** into the predicate
  (`reaches_atLeast_iff`). A selection that lists one edge twice is one edge (`copies`); two
  different edges are two (`sources`).
* **On the scoped compiler's ind-objects** the edges are the fired occurrences of the stage
  representative, with their site, instance and endpoints. With unit weights, the realized
  threshold predicate at a class holds exactly when the representative has that many distinct
  occurrences into the predicate (`predicate_atLeast_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Counting

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.WeightedAdequacy (WeightedSpan Formula atLeastTest naturalLE_iff_le)
open Mettapedia.CategoryTheory (IndDiagram)
open ScopedMaps.Forward (Language atStage)

section Span

variable {X : Type*} (W : WeightedSpan X ℕ)

/-- **With unit weights, reaching at least `n` is having `n` distinct edges** into the
predicate. -/
theorem reaches_atLeast_iff (unit : ∀ e, W.weight e = 1) (ℓ : W.Label) (x : X) (U : X → Prop)
    (n : ℕ) :
    W.Reaches atLeastTest ℓ x U n ↔ ∃ F : Finset W.span.Edge, W.Into ℓ x U F ∧ n ≤ F.card := by
  unfold WeightedSpan.Reaches
  refine exists_congr fun F => and_congr Iff.rfl ?_
  rw [atLeastTest, naturalLE_iff_le]
  simp [unit]

open Classical in
/-- **Two copies of one proof are one source.** -/
theorem copies (e : W.span.Edge) : ({e, e} : Finset W.span.Edge).card = 1 := by
  simp

open Classical in
/-- **Two different proofs are two sources.** -/
theorem sources {e e' : W.span.Edge} (different : e ≠ e') :
    ({e, e'} : Finset W.span.Edge).card = 2 :=
  Finset.card_pair different

end Span

/-- **Thresholds on realized classes count distinct occurrences.** With unit weights at every
site, the realized predicate "at least `n` edges of label `ℓ` into `φ`" holds at the class of a
stage representative exactly when the representative has `n` distinct occurrences into `φ`. -/
theorem predicate_atLeast_iff {X : IndDiagram Language} {Atom Label : Type}
    (d : IndWeights.Valuation X Atom Label ℕ (atLeastTest (K := ℕ)))
    (unit : ∀ i site event, (d.atSite i).weight site event = 1)
    (ℓ : Label) (n : ℕ) (φ : Formula Atom Label ℕ) (i : X.I) (x : Pattern) :
    (d.predicate (.test ℓ n φ)).val (atStage X i x) ↔
      ∃ F : Finset (d.atSite i).written.span.Edge,
        (d.atSite i).written.Into ℓ x ((d.atSite i).written.sat atLeastTest φ) F ∧
          n ≤ F.card := by
  rw [d.predicate_at]
  exact reaches_atLeast_iff (d.atSite i).written (fun e => unit i e.val.site e.val.event) ℓ x _ n

#print axioms reaches_atLeast_iff
#print axioms copies
#print axioms sources
#print axioms predicate_atLeast_iff

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Counting
