module

public import Mettapedia.GSLT.Compilation.Correctness.IndTheoryMaps
public import Mettapedia.GSLT.Compilation.Correctness.HypothesisSubstitution

/-!
# Changing the parameter frame of compiled judgments

A contextual assignment transforms every rule instance by composing
assignments. This gives an action on compiled presentations, commuting
with typed theory maps. A retraction of the assignment reflects the old
answers. General substitutions may introduce answers.

The same construction specializes the term and its index together for a
raw reading of intrinsic sorts. For a hypothetical judgment it specializes
the sequent, then permits any supplied proofs stable under further context
extension. Weakening does not require the hypotheses to be closed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualBaseChange

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature Ctx MetaArity Term)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment generator signature
  instantiate instantiateArgs_comp instantiateArgs_identity)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open Mettapedia.TypeTheory.JudgmentDerivation.Signature (erase)
open IntrinsicSorts (RawReading typingJudgment typingJudgment_instantiate judgments)
open HypotheticalJudgments (JudgmentAt Sequent HypotheticalPresentation)
open IndCompilation (Stage byInstances primitive onRules DerivedRule)

variable {S T : Signature} {Head Head' : Type} {arity : Head → List (MetaArity S)}
  {arity' : Head' → List (MetaArity T)} {B C D : Frame S}
  (G : Presentation arity)

theorem identity (j : Judgment arity B) : j.instantiate (generator B.arity) = j :=
  congrArg (Judgment.mk (arity := arity) (F := B) j.head j.context)
    (instantiateArgs_identity j.arguments)

theorem composite (σ : Assignment B.arity C.arity) (τ : Assignment C.arity D.arity)
    (j : Judgment arity B) :
    (j.instantiate σ).instantiate τ = j.instantiate (Assignment.compose τ σ) :=
  congrArg (Judgment.mk (arity := arity) (F := D) j.head j.context)
    (instantiateArgs_comp σ τ j.arguments)

/-- The target proof of a reindexed primitive inference consists of the
same rule at the composite assignment, with all citations specialized. -/
def reindex (σ : Assignment B.arity C.arity) :
    Stage.ofPresentation G B ⟶ Stage.ofPresentation G C :=
  byInstances (fun j => j.instantiate σ) (by
    intro i τ Γ h
    rw [composite]
    refine primitive G i C (Assignment.compose σ τ) Γ ?_
    intro p m
    rw [← composite]
    exact h p m)

theorem reindex_id (B : Frame S) :
    reindex G (B := B) (C := B) (generator B.arity) = 𝟙 _ := by
  apply InferenceTheory.Translation.ext
  funext x
  exact Prod.ext (identity x.1) rfl

theorem reindex_comp (σ : Assignment B.arity C.arity) (τ : Assignment C.arity D.arity) :
    reindex G (B := B) (C := C) σ ≫ reindex G (C := D) τ =
      reindex G (B := B) (C := D) (Assignment.compose τ σ) := by
  apply InferenceTheory.Translation.ext
  funext x
  exact Prod.ext (composite (B := B) (C := C) (D := D) σ τ x.1) rfl

/-- Interpretation by typed templates commutes with changing the
parameter frame. In particular this covers noninjective symbol maps. -/
theorem natural {H : Presentation arity'} (φ : TheoryMaps.JudgmentMap arity arity')
    (rules : ∀ i, DerivedRule H (φ.inference (G.rule i))) (σ : Assignment B.arity C.arity) :
    reindex G (B := B) (C := C) σ ≫ onRules φ C rules =
      onRules φ B rules ≫ reindex H (B := φ.frame B) (C := φ.frame C) (φ.assignment σ) := by
  apply InferenceTheory.Translation.ext
  funext x
  exact Prod.ext (φ.judgment_instantiate (A := B) (B := C) σ x.1) rfl

abbrev Answer (j : Judgment arity B) :=
  (G.firings (fun x (_ : Unit) => x)).calls.leastModel j ()

theorem answer_iff (j : Judgment arity B) : Answer G j ↔ G.Holds j :=
  G.transform_iff_holds _ (fun x => ⟨x, (), rfl⟩) j ()

theorem specialize (σ : Assignment B.arity C.arity) {j : Judgment arity B} (yes : Answer G j) :
    Answer G (B := C) (j.instantiate σ) := by
  have before := (Stage.ofPresentation G B).program_iff (j, ())
  have carried := (IndCompilation.compile.map (reindex G (B := B) (C := C) σ)).holds
    (before.mpr ((answer_iff G j).mp yes))
  exact (answer_iff G _).mpr (((Stage.ofPresentation G C).program_iff _).mp carried)

/-- An assignment with a left inverse preserves and reflects every
answer. A fresh unused parameter with a well-typed replacement is an
example. -/
theorem retract_iff (σ : Assignment B.arity C.arity) (τ : Assignment C.arity B.arity)
    (back : Assignment.compose τ σ = generator B.arity) (j : Judgment arity B) :
    Answer G (B := C) (j.instantiate σ) ↔ Answer G j := by
  refine ⟨fun h => ?_, specialize G σ⟩
  have h' := specialize G (B := C) (C := B) τ h
  rw [composite, back, identity] at h'
  exact h'

section Indexed

variable {G} (R : RawReading G)

/-- Specialize an actual indexed answer with one assignment acting both
on its index and on its term. -/
theorem typing (σ : Assignment B.arity C.arity) (J : Judgment arity B)
    (t : Term (signature S B.arity) J.context (R.sort J.head))
    (h : Answer R.extrinsic (typingJudgment R.sort J t)) :
    Answer R.extrinsic (B := C)
      (typingJudgment R.sort (J.instantiate σ) (instantiate σ t)) := by
  have p := specialize R.extrinsic (B := B) (C := C) σ h
  rw [typingJudgment_instantiate] at p
  exact p

/-- Erasure and the transport of typing answers give a specialized
intrinsic inhabitant. No injectivity of erasure is required. -/
theorem erased (σ : Assignment B.arity C.arity) (J : Judgment arity B)
    (t : Term (signature S B.arity) J.context (R.sort J.head))
    (d : Derivation (judgments G B) J)
    (h : erase (R.raw B) d = some ⟨J.context, R.sort J.head, t⟩) :
    ∃ d' : Derivation (judgments G C) (J.instantiate σ),
      erase (R.raw C) d' = some ⟨J.context, R.sort J.head, instantiate σ t⟩ := by
  have typed := (R.extrinsic_holds_iff_erase J t).mpr ⟨d, h⟩
  have carried := typing R (C := C) σ J t ((answer_iff _ _).mpr typed)
  exact (R.extrinsic_holds_iff_erase (J.instantiate σ) (instantiate σ t)).mp
    ((answer_iff _ _).mp carried)

end Indexed

section Hypothetical

variable (P : HypotheticalPresentation arity)

abbrev Replies (s : Sequent arity B) := Answer P.sequents s.encode

theorem replies_iff (s : Sequent arity B) : Replies P s ↔ P.Derives s :=
  (answer_iff _ _).trans (P.holds_iff_derives s)

theorem weakening {s : Sequent arity B} (p : Replies P s)
    {hs : List (JudgmentAt arity B s.context)}
    (keep : ∀ h ∈ s.hypotheses, h ∈ hs) :
    Replies P (B := B) ⟨s.context, hs, s.conclusion⟩ :=
  (replies_iff _ _).mpr (P.derives_of_included_hypotheses ((replies_iff _ _).mp p) keep)

/-- The supplied proofs may be used under new binders, which is why the
support premise ranges over renamings of the object context. -/
theorem apply_open {s : Sequent arity B} (p : Replies P s)
    (σ : Assignment B.arity C.arity) (hs : List (JudgmentAt arity C s.context))
    (supports : P.Supports hs (s.instantiate σ).hypotheses) :
    Replies P (B := C) ⟨s.context, hs, s.conclusion.instantiate σ⟩ :=
  (replies_iff _ _).mpr (P.apply_open_derivation ((replies_iff _ _).mp p) σ hs supports)

end Hypothetical

end Mettapedia.GSLT.Compilation.Correctness.ContextualBaseChange
