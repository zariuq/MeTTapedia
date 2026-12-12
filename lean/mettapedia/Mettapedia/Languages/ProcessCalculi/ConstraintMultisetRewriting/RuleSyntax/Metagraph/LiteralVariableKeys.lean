module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralComparisonAlignment

/-! # Indexing a literal live variable versus matching up to renaming
A literal observer can refine a bucket with the full logical variable
identity. A variant observer, even on a single variable, cannot do that.
Neither operation may reject aliases on the basis of their display spelling. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralVariableKeys
open Mettapedia.Logic.LP PartialTermComparison
variable {σ : LPSignature.{0,0,0,0}} {K H : Type}

def refineKey (vkey : σ.vars → H) (other : Term σ → H) : Term σ → H
  | .var v => vkey v
  | t => other t

theorem literal_congr {classOf : σ.constants → Option K} (vkey : σ.vars → H) (other : Term σ → H)
    (coarse : ∀ a b, Rel classOf a b → other a = other b) {a b : Term σ} (hit : Rel classOf a b) :
    refineKey vkey other a = refineKey vkey other b := by
  cases hit with
  | var => rfl
  | const h j => exact coarse _ _ (.const h j)
  | app all => exact coarse _ _ (.app all)

variable [DecidableEq σ.vars] [DecidableEq σ.functionSymbols] [DecidableEq K] [DecidableEq H]

theorem same_selections {I : Type} (classOf : σ.constants → Option K) (vkey : σ.vars → H)
    (other : Term σ → H) (coarse : ∀ a b, Rel classOf a b → other a = other b)
    (label : I → Term σ) (xs : List I) (q : Term σ) :
    let k := fun t => some (refineKey vkey other t)
    OccurrenceComparison.indexed (ComparableFiringFrame.accepts classOf) k k q label xs =
      OccurrenceComparison.scan (ComparableFiringFrame.accepts classOf) q label xs := by
  apply OccurrenceComparison.exact_at_handles
  intro a b i j yes left right
  exact ((Option.some.inj left).symm.trans (literal_congr vkey other coarse
    ((ComparableFiringFrame.matches_exact (σ := σ) classOf a b).mp yes))).trans (Option.some.inj right)

open Mettapedia.Languages.MeTTa.HE.AtomComparison (equivalent)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UnifyAtoms (encode)

theorem one_variable_variant (x y : String) :
    equivalent (· == ·) (.var x) (.var y) = true := by
  rw [Mettapedia.Languages.MeTTa.HE.AtomComparison.equivalent_exact]
  refine ⟨[(x,y)],?_,?_⟩
  · rw [encode,encode]; exact .names rfl .empty
  · intro a b left c d right
    obtain eq₁ := List.mem_singleton.mp left
    obtain eq₂ := List.mem_singleton.mp right
    cases eq₁; cases eq₂; simp

/-- This necessity applies only to candidates with supplied keys. Declining
a key and scanning is always possible. -/
theorem variant_keys_cannot_separate (k : Atom → Option H)
    (valid : ∀ q xs, OccurrenceComparison.indexed (equivalent (· == ·)) k k q id xs =
      OccurrenceComparison.scan (equivalent (· == ·)) q id xs)
    (x y : String) {a b : H} (hx : k (.var x) = some a) (hy : k (.var y) = some b) : a = b :=
  (OccurrenceComparison.index_exact _ k k).mp valid _ _ _ _ (one_variable_variant x y) hx hy

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiteralVariableKeys
