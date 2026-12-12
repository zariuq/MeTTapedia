module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.StoredDialectComparison

/-! # Exact dependencies of a stored term's observed value class
The PeTTa cell observer here reads integer-valued cells. Changing a
different cell cannot invalidate a class. A key that only indexes the
kind of an opaque atom may survive even when its equality result does not.
None of this requires an index or cache when doing an ordinary read. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonReadFootprint
open Mettapedia.Logic.LP PartialTermComparison
variable {σ : LPSignature.{0,0,0,0}} {K : Type}

def OnLeaves (p : σ.constants → Prop) : Term σ → Prop
  | .var _ => True
  | .const c => p c
  | .app _ args => ∀ i, OnLeaves p (args i)

theorem same_image (k h : σ.constants → Option K) (t : Term σ) :
    image k t = image h t ↔ OnLeaves (fun c => k c = h c) t := by
  induction t with
  | var => simp [image,OnLeaves]
  | const c => exact ⟨fun eq => Term.const.inj (σ := imageSig σ K) eq,
      fun eq => congrArg (Term.const (σ := imageSig σ K)) eq⟩
  | app f a ih =>
    constructor
    · intro eq i; exact (ih i).mp (congrFun (eq_of_heq (Term.app.inj eq).2) i)
    · intro eq; exact congrArg (Term.app (σ := imageSig σ K) f) (funext fun i => (ih i).mpr (eq i))

theorem same_domain (k h : σ.constants → Option K) (t : Term σ)
    (same : OnLeaves (fun c => k c = h c) t) : Good k t ↔ Good h t := by
  induction t with
  | var => rfl
  | const c => change k c = h c at same; simp [Good,same]
  | app f a ih => exact forall_congr' fun i => ih i (same i)

theorem stable {k h : σ.constants → Option K} (a b : Term σ)
    (pa : OnLeaves (fun c => k c = h c) a) (pb : OnLeaves (fun c => k c = h c) b) :
    Rel k a b ↔ Rel h a b := by
  rw [comparison_exact,comparison_exact,same_domain k h a pa,
    (same_image k h a).mpr pa,(same_image k h b).mpr pb]

open StoredDialectComparison
def cellsRead : T → Finset Nat
  | .var _ => ∅
  | .const (.intCell n) => {n}
  | .const _ => ∅
  | .app _ args => Finset.univ.biUnion fun i => cellsRead (args i)

theorem petta_keys (s t : Cells) (a : T) :
    image (σ := sig) (classify .pettaStored s) a = image (classify .pettaStored t) a ↔
      ∀ n ∈ cellsRead a, s n = t n := by
  rw [same_image]
  induction a with
  | var => simp [OnLeaves,cellsRead]
  | const c => cases c <;> simp [OnLeaves,cellsRead,classify]
  | app f args ih =>
    change (∀ i, OnLeaves _ (args i)) ↔ _
    simp only [ih,cellsRead,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun all n ⟨i,m⟩ => all i n m,fun all i n m => all n ⟨i,m⟩⟩

theorem petta_reuse (s t : Cells) (a b : T)
    (unchanged : ∀ n ∈ cellsRead a ∪ cellsRead b, s n = t n) :
    test .pettaStored s a b = test .pettaStored t a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,ComparableFiringFrame.matches_exact]
  apply stable
  · exact (same_image ..).mp ((petta_keys s t a).mpr (fun n m => unchanged n (Finset.mem_union_left _ m)))
  · exact (same_image ..).mp ((petta_keys s t b).mpr (fun n m => unchanged n (Finset.mem_union_right _ m)))

theorem he_ignores_cell_contents (s t : Cells) (a b : T) : test .heExact s a b = test .heExact t a b := by
  have eq : classify .heExact s = classify .heExact t := by funext l; cases l <;> rfl
  unfold test; rw [eq]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonReadFootprint
