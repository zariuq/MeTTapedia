module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls
public import Mettapedia.GSLT.Compilation.Correctness.IntrinsicSorts

/-!
# Indexed formation by proof-returning calls

The compiler uses each declaration site once. Its ordered positions
are just the premise indices of the declared inference. Projecting
answers to inhabitation agrees with the direct contextual Transform
step. Keeping the answer keeps the intrinsic term even when distinct
terms have the same erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedCalls

open Mettapedia.OSLF.Binding (Signature MetaArity Term)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.JudgmentDerivation.Signature (erase)
open IntrinsicSorts (judgments typingJudgment RawReading)
open JudgmentCalls

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
variable (G : Presentation arity) (B : Frame S)

def layout : Layout (judgments G B) where
  Site := G.Site
  site r := r.site
  count r := (G.rule r.site).premises.length
  port _ := Equiv.refl _

def answered (J : Judgment arity B) := ∃ t, returns (layout G B) J t

theorem answered_iff (J : Judgment arity B) :
    answered G B J ↔ G.Holds J :=
  (answers_iff (layout G B) J).trans (IntrinsicSorts.holds_iff_provable G J).symm

theorem direct {Request Value : Type} [DecidableEq Value]
    (label : Request → Value → Judgment arity B) (onto : ∀ j, ∃ q v, label q v = j)
    (q : Request) (v : Value) :
    answered G B (label q v) ↔ (G.firings label).calls.leastModel q v :=
  (answered_iff G B _).trans (G.transform_iff_holds label onto q v).symm

theorem directed {I : Type} [Nonempty I] (stage : I → Set G.Site)
    (ordered : Directed (· ⊆ ·) stage) (covers : ∀ site, ∃ i, site ∈ stage i)
    (J : Judgment arity B) :
    answered G B J ↔ ∃ i, answered (G.restrict (stage i)) B J := by
  rw [answered_iff,G.holds_iff_directed stage ordered covers]
  exact exists_congr fun _ => (answered_iff _ _ _).symm

variable {G B}

/-- Neither erasure injectivity nor uniqueness of inferred indices is required. -/
theorem formation (R : RawReading G) (J : Judgment arity B)
    (x : Term (signature S B.arity) J.context (R.sort J.head)) :
    answered R.extrinsic B (typingJudgment R.sort J x) ↔
      ∃ d : Derivation (judgments G B) J, returns (layout G B) J (emit (layout G B) d) ∧
        erase (R.raw B) d = some ⟨J.context, R.sort J.head, x⟩ := by
  rw [answered_iff,R.extrinsic_holds_iff_erase]
  exact exists_congr fun d => ⟨fun h => ⟨(returns_iff _ _ _).mpr
    ⟨d,rfl,fun _ e => emit_injective _ e⟩,h⟩,And.right⟩

namespace Examples

open IntrinsicSorts.Controls

theorem ambiguous :
    let L := layout combinators closed
    let J := tmJ (arrT oT oT)
    let a := skk oT
    let b := skk (arrT oT oT)
    returns L J (emit L a) ∧ returns L J (emit L b) ∧ emit L a ≠ emit L b ∧
      erase (curry.raw closed) a = erase (curry.raw closed) b := by
  intro L J a b
  refine ⟨(returns_iff _ _ _).mpr ⟨a,rfl,fun _ h => emit_injective L h⟩,
    (returns_iff _ _ _).mpr ⟨b,rfl,fun _ h => emit_injective L h⟩,
    fun h => skk_ne (emit_injective L h),skk_two_terms.2⟩

theorem wrong_index : ¬ answered curry.extrinsic closed (typingJudgment rawSort (tmJ oT) kR) :=
  fun hit => k_not_base ((answered_iff _ _ _).mp hit)

end Examples

#print axioms direct
#print axioms directed
#print axioms formation
#print axioms Examples.ambiguous
#print axioms Examples.wrong_index

end Mettapedia.GSLT.Compilation.Correctness.IndexedCalls
